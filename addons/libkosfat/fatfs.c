/* KallistiOS ##version##

   fatfs.c
   Copyright (C) 2012, 2013, 2019 Lawrence Sebald
*/

#include <malloc.h>
#include <stdio.h>
#include <errno.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include <inttypes.h>

#include "fatfs.h"
#include "bpb.h"
#include "fatinternal.h"

/* This is basically the same as bgrad_cache from fs_iso9660 */
static void make_mru(fat_fs_t *fs, fat_cache_t **cache, int block) {
    int i;
    fat_cache_t *tmp;

    /* Don't try it with the end block */
    if(block < 0 || block >= fs->cache_size - 1)
        return;

    /* Make a copy and scoot everything down */
    tmp = cache[block];

    for(i = block; i < fs->cache_size - 1; ++i) {
        cache[i] = cache[i + 1];
    }

    cache[fs->cache_size - 1] = tmp;
}

/* XXXX: This needs locking! */
uint8_t *fat_cluster_read(fat_fs_t *fs, uint32_t cl, int *err) {
    int i;
    uint8_t *rv;
    fat_cache_t **cache = fs->bcache;

    /* Look through the cache from the most recently used to the least recently
       used entry. */
    for(i = fs->cache_size - 1; i >= 0; --i) {
        if(cache[i]->block == cl && cache[i]->flags) {
            rv = cache[i]->data;
            make_mru(fs, cache, i);
            goto out;
        }
    }

    /* If we didn't get anything, did we end up with an invalid entry or do we
       need to boot someone out? */
    if(i < 0) {
        i = 0;

        /* Make sure that if the block is dirty, we write it back out. */
        if(cache[0]->flags & FAT_CACHE_FLAG_DIRTY) {
            if(fat_cluster_write_nc(fs, cache[0]->block, cache[0]->data)) {
                /* XXXX: Uh oh... */
                *err = EIO;
                return NULL;
            }
        }
    }

    /* Try to read the block in question. */
    if(fat_cluster_read_nc(fs, cl, cache[i]->data)) {
        *err = EIO;
        cache[i]->flags = 0;            /* Mark it as invalid... */
        return NULL;
    }

    cache[i]->block = cl;
    cache[i]->flags = FAT_CACHE_FLAG_VALID;
    rv = cache[i]->data;
    make_mru(fs, cache, i);

out:
    return rv;
}

uint8_t *fat_cluster_clear(fat_fs_t *fs, uint32_t cl, int *err) {
    int i;
    uint8_t *rv;
    fat_cache_t **cache = fs->bcache;

    /* Only data clusters: anything else would sit in the cache as a dirty block
       that can never be written back. */
    if(cl < 2 || cl >= fs->sb.num_clusters + 2) {
        *err = EINVAL;
        return NULL;
    }

    /* Look through the cache from the most recently used to the least recently
       used entry. */
    for(i = fs->cache_size - 1; i >= 0; --i) {
        if(cache[i]->block == cl && cache[i]->flags) {
            rv = cache[i]->data;
            make_mru(fs, cache, i);
            goto out;
        }
    }

    /* If we didn't get anything, did we end up with an invalid entry or do we
       need to boot someone out? */
    if(i < 0) {
        i = 0;

        /* Make sure that if the block is dirty, we write it back out. */
        if(cache[0]->flags & FAT_CACHE_FLAG_DIRTY) {
            if(fat_cluster_write_nc(fs, cache[0]->block, cache[0]->data)) {
                /* XXXX: Uh oh... */
                *err = EIO;
                return NULL;
            }
        }
    }

    /* Don't bother reading the cluster from disk, since we're erasing it
       anyway... */
    cache[i]->block = cl;
    cache[i]->flags = FAT_CACHE_FLAG_VALID | FAT_CACHE_FLAG_DIRTY;
    rv = cache[i]->data;
    make_mru(fs, cache, i);

out:
    /* Dirty in both cases: a cached copy is being erased too. */
    cache[fs->cache_size - 1]->flags |= FAT_CACHE_FLAG_DIRTY;

    if(fs->win_cluster == cl)
        fs->win_valid = 0;

    memset(rv, 0, fs->sb.bytes_per_sector * fs->sb.sectors_per_cluster);
    return rv;
}

/* Cached copy of a cluster, or NULL; does not read the card. */
static uint8_t *fat_cluster_cached(fat_fs_t *fs, uint32_t cl) {
    int i;
    fat_cache_t **cache = fs->bcache;

    for(i = fs->cache_size - 1; i >= 0; --i) {
        if(cache[i]->block == cl && cache[i]->flags) {
            make_mru(fs, cache, i);     /* (moves it to the end) */
            return cache[fs->cache_size - 1]->data;
        }
    }

    return NULL;
}

/* Copies len bytes at offset off of data cluster cl to dst without reading the
   whole cluster from the card: from the cluster cache when the cluster is
   there, otherwise through the read window (FAT_WINDOW_SIZE aligned bytes).
   For small reads at random places; whole clusters are better read with
   fat_cluster_read(). Without may_load, only what is already in memory is
   used. Returns 0 when copied, 1 when the caller has to read the whole
   cluster instead (nothing copied), or a negative error. */
int fat_cluster_read_part(fat_fs_t *fs, uint32_t cl, uint32_t off, uint32_t len,
                          uint8_t *dst, int may_load) {
    uint8_t *data;
    uint32_t w, n;

    if((data = fat_cluster_cached(fs, cl))) {
        memcpy(dst, data + off, len);
        return 0;
    }

    if(!fs->win || fs->sb.num_clusters + 2 <= cl || cl < 2)
        return 1;

    /* All of it in the window already? */
    w = off & ~(uint32_t)(FAT_WINDOW_SIZE - 1);
    if(!may_load && !(fs->win_valid && fs->win_cluster == cl &&
                      fs->win_off == w && off + len <= w + FAT_WINDOW_SIZE))
        return 1;

    while(len) {
        w = off & ~(uint32_t)(FAT_WINDOW_SIZE - 1);

        if(!fs->win_valid || fs->win_cluster != cl || fs->win_off != w) {
            fs->win_valid = 0;

            if(fs->dev->read_blocks(fs->dev, (cl - 2) * fs->sb.sectors_per_cluster +
                                    fs->sb.first_data_block +
                                    w / fs->sb.bytes_per_sector,
                                    FAT_WINDOW_SIZE / fs->sb.bytes_per_sector,
                                    fs->win))
                return -EIO;

            fs->win_cluster = cl;
            fs->win_off = w;
            fs->win_valid = 1;
        }

        n = w + FAT_WINDOW_SIZE - off;
        if(n > len)
            n = len;

        memcpy(dst, fs->win + (off - w), n);
        dst += n;
        off += n;
        len -= n;
    }

    return 0;
}

int fat_cluster_read_nc(fat_fs_t *fs, uint32_t cluster, uint8_t *rv) {
    int fs_per_block = (int)fs->sb.sectors_per_cluster;

    if(fs_per_block < 0)
        /* This should never happen, as the cluster size must be at least
           as large as the sector size of the block device itself. */
        return -EINVAL;

    /* Are we reading a raw block (for FAT12/FAT16 root directory reading) or
       are we reading a normal cluster? */
    if(cluster & 0x80000000 && fs->sb.fs_type != FAT_FS_FAT32) {
        if(fs->dev->read_blocks(fs->dev, cluster & 0x7FFFFFFF, 1, rv))
            return -EIO;
    }
    else {
        if(fs->sb.num_clusters + 2 <= cluster || cluster < 2)
            return -EINVAL;

        cluster -= 2;

        if(fs->dev->read_blocks(fs->dev, cluster * fs_per_block +
                                fs->sb.first_data_block, fs_per_block, rv))
            return -EIO;
    }

    return 0;
}

int fat_cluster_write_nc(fat_fs_t *fs, uint32_t cluster, const uint8_t *blk) {
    int fs_per_block = (int)fs->sb.sectors_per_cluster;

    if(fs_per_block < 0)
        /* This should never happen, as the cluster size must be at least
           as large as the sector size of the block device itself. */
        return -EINVAL;

    /* Are we writing a raw block (for FAT12/FAT16 root directory updating) or
       are we writing a normal cluster? */
    if(cluster & 0x80000000 && fs->sb.fs_type != FAT_FS_FAT32) {
        if(fs->dev->write_blocks(fs->dev, cluster & 0x7FFFFFFF, 1, blk))
            return -EIO;
    }
    else {
        if(fs->sb.num_clusters + 2 <= cluster || cluster < 2)
            return -EINVAL;

        cluster -= 2;

        if(fs->dev->write_blocks(fs->dev, cluster * fs_per_block +
                                 fs->sb.first_data_block, fs_per_block, blk))
            return -EIO;
    }

    return 0;
}

int fat_cluster_mark_dirty(fat_fs_t *fs, uint32_t cluster) {
    int i;
    fat_cache_t **cache = fs->bcache;

    /* The read window may hold an older copy of this cluster. */
    if(fs->win_cluster == cluster)
        fs->win_valid = 0;

    /* Look through the cache from the most recently used to the least recently
       used entry. */
    for(i = fs->cache_size - 1; i >= 0; --i) {
        if(cache[i]->block == cluster && cache[i]->flags) {
            cache[i]->flags |= FAT_CACHE_FLAG_DIRTY;
            make_mru(fs, cache, i);
            return 0;
        }
    }

    return -EINVAL;
}

int fat_cluster_cache_wb(fat_fs_t *fs) {
    int i, err, rv = 0;
    fat_cache_t **cache = fs->bcache;

    /* Don't even bother if we're mounted read-only. */
    if(!(fs->mnt_flags & FAT_MNT_FLAG_RW))
        return 0;

    /* Write every dirty block: one that fails must not keep the others (directory
       entries, file data) off the card while the FAT is written. */
    for(i = fs->cache_size - 1; i >= 0; --i) {
        if(cache[i]->flags & FAT_CACHE_FLAG_DIRTY) {
            if((err = fat_cluster_write_nc(fs, cache[i]->block,
                                           cache[i]->data))) {
                rv = err;

                /* A block that can never be written (bad number) is dropped. */
                if(err == -EINVAL)
                    cache[i]->flags = 0;

                continue;
            }

            cache[i]->flags &= ~FAT_CACHE_FLAG_DIRTY;
        }
    }

    return rv;
}

static inline uint32_t ilog2(uint32_t i) {
    i |= (i >> 1);
    i |= (i >> 2);
    i |= (i >> 4);
    i |= (i >> 8);
    i |= (i >> 16);

    return i - (i >> 1);
}

uint32_t fat_block_size(const fat_fs_t *fs)  {
    return fs->sb.bytes_per_sector;
}

uint32_t fat_log_block_size(const fat_fs_t *fs) {
    return ilog2(fs->sb.bytes_per_sector);
}

uint32_t fat_cluster_size(const fat_fs_t *fs) {
    return fs->sb.bytes_per_sector * fs->sb.sectors_per_cluster;
}

uint32_t fat_log_cluster_size(const fat_fs_t *fs) {
    return ilog2(fs->sb.bytes_per_sector * fs->sb.sectors_per_cluster);
}

uint32_t fat_blocks_per_cluster(const fat_fs_t *fs) {
    return fs->sb.sectors_per_cluster;
}

int fat_fs_type(const fat_fs_t *fs) {
    return (int)fs->sb.fs_type;
}

uint32_t fat_rootdir_length(const fat_fs_t *fs) {
    if(fs->sb.fs_type == FAT_FS_FAT32)
        return -1;
    return fs->sb.root_dir;
}

fat_fs_t *fat_fs_init(kos_blockdev_t *bd, uint32_t flags) {
    return fat_fs_init_ex(bd, flags, FAT_CACHE_BLOCKS, FAT_FCACHE_BLOCKS);
}

fat_fs_t *fat_fs_init_ex(kos_blockdev_t *bd, uint32_t flags, int cache_sz,
                         int fcache_sz) {
    fat_fs_t *rv;
    int j;
    int block_size, cluster_size;

    if(bd->init(bd)) {
        return NULL;
    }

    if(!(rv = (fat_fs_t *)malloc(sizeof(fat_fs_t)))) {
        bd->shutdown(bd);
        return NULL;
    }

    rv->dev = bd;
    rv->mnt_flags = flags & FAT_MNT_VALID_FLAGS_MASK;

    if(rv->mnt_flags != flags) {
        dbglog(DBG_WARNING, "fat_fs_init: unknown mount flags: %08" PRIx32
               "\n", flags);
        dbglog(DBG_WARNING, "             mounting read-only\n");
        rv->mnt_flags = 0;
    }

    /* Read in the boot block */
    if(fat_read_boot(&rv->sb, bd)) {
        free(rv);
        bd->shutdown(bd);
        return NULL;
    }

#ifdef FAT_DEBUG
    fat_print_superblock(&rv->sb);
#endif

    block_size = rv->sb.bytes_per_sector;
    cluster_size = rv->sb.bytes_per_sector * rv->sb.sectors_per_cluster;

    /* Make space for the block cache. */
    if(!(rv->bcache = (fat_cache_t **)malloc(sizeof(fat_cache_t *) *
                                             cache_sz))) {
        free(rv);
        bd->shutdown(bd);
        return NULL;
    }

    for(j = 0; j < cache_sz; ++j) {
        if(!(rv->bcache[j] = (fat_cache_t *)malloc(sizeof(fat_cache_t)))) {
            goto out_cache;
        }
    }

    for(j = 0; j < cache_sz; ++j) {
        if(!(rv->bcache[j]->data = (uint8_t *)memalign(32, cluster_size))) {
            goto out_bcache;
        }

        rv->bcache[j]->flags = 0;
    }

    rv->cache_size = cache_sz;

    /* Make space for the FAT block cache. */
    if(!(rv->fcache = (fat_cache_t **)malloc(sizeof(fat_cache_t *) *
                                             fcache_sz))) {
        goto out_bcache;
    }

    for(j = 0; j < fcache_sz; ++j) {
        if(!(rv->fcache[j] = (fat_cache_t *)malloc(sizeof(fat_cache_t)))) {
            goto out_fcache;
        }
    }

    for(j = 0; j < fcache_sz; ++j) {
        if(!(rv->fcache[j]->data = (uint8_t *)memalign(32, block_size))) {
            goto out_fcache2;
        }

        rv->fcache[j]->flags = 0;
    }

    rv->fcache_size = fcache_sz;

    rv->fsinfo_free = rv->sb.free_clusters;
    rv->fsinfo_last = rv->sb.last_alloc_cluster;

    /* No window (out of memory, or small clusters): every read loads whole
       clusters, as before. */
    rv->win_valid = 0;
    rv->win_cluster = 0;
    rv->win_off = 0;
    rv->win = NULL;

    if(cluster_size > FAT_WINDOW_SIZE && block_size <= FAT_WINDOW_SIZE)
        rv->win = (uint8_t *)memalign(32, FAT_WINDOW_SIZE);

    return rv;

out_fcache2:
    for(; j >= 0; --j) {
        free(rv->fcache[j]->data);
    }

    j = fcache_sz - 1;

out_fcache:
    for(; j >= 0; --j) {
        free(rv->fcache[j]);
    }

    free(rv->fcache);

out_bcache:
    for(; j >= 0; --j) {
        free(rv->bcache[j]->data);
    }

    j = cache_sz - 1;
out_cache:
    for(; j >= 0; --j) {
        free(rv->bcache[j]);
    }

    free(rv->bcache);
    free(rv);
    bd->shutdown(bd);
    return NULL;
}

int fat_fs_sync(fat_fs_t *fs) {
    int rv, frv = 0;

    /* Don't even bother if we're mounted read-only. */
    if(!(fs->mnt_flags & FAT_MNT_FLAG_RW))
        return 0;

    /* Do a write-back on the block cache, which should take care of all
       the writes for regular data blocks... */
    if((rv = fat_cluster_cache_wb(fs))) {
        dbglog(DBG_ERROR, "fat_fs_sync: Error writing back the block cache: "
               "%s.\n", strerror(-rv));
        errno = -rv;
        frv = -1;
    }

    /* Do a write-back on the FAT cache now... */
    if((rv = fat_fatblock_cache_wb(fs))) {
        dbglog(DBG_ERROR, "fat_fs_sync: Error writing back the FAT cache: "
               "%s.\n", strerror(-rv));
        errno = -rv;
        frv = -2;
    }

    /* Write the FSinfo sector out... */
    if((rv = fat_write_fsinfo(fs))) {
        dbglog(DBG_ERROR, "fat_fs_sync: Error writing FSinfo sector: %s\n",
               strerror(-rv));
        errno = -rv;
        frv = -3;
    }

    return frv;
}

void fat_fs_shutdown(fat_fs_t *fs) {
    int i;

    /* Sync the filesystem back to the block device, if needed. */
    fat_fs_sync(fs);

    for(i = 0; i < fs->cache_size; ++i) {
        free(fs->bcache[i]->data);
        free(fs->bcache[i]);
    }

    free(fs->bcache);
    free(fs->win);

    for(i = 0; i < fs->fcache_size; ++i) {
        free(fs->fcache[i]->data);
        free(fs->fcache[i]);
    }

    fs->dev->shutdown(fs->dev);
    free(fs);
}
