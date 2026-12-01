
#include <stdio.h>
#include <math.h>
#include <stdint.h>

static int is_sq(uint64_t v) {
    uint64_t r = (uint64_t)sqrt((double)v);
    while (r*r > v) r--;
    while ((r+1)*(r+1) <= v) r++;
    return r*r == v;
}

int main() {
    uint64_t n = 822335;
    int S = 906;
    int cnt4 = 0, hits = 0;
    for (int x = 0; x <= S; x++) {
        uint64_t r1 = n - (uint64_t)x*x;
        int Sy = (int)sqrt((double)r1);
        for (int y = 0; y <= Sy; y++) {
            uint64_t r2 = r1 - (uint64_t)y*y;
            if ((int64_t)r2 < 0) continue;
            int Sz = (int)sqrt((double)r2);
            for (int z = 0; z <= Sz; z++) {
                uint64_t r3 = r2 - (uint64_t)z*z;
                uint64_t w = (uint64_t)sqrt((double)r3);
                while (w*w > r3) w--;
                while ((w+1)*(w+1) <= r3) w++;
                if (w*w == r3) {
                    cnt4++;
                    uint64_t val = (uint64_t)x * (uint64_t)y * (18ULL*x*x + 38ULL*y*y + 18ULL*z*z);
                    if (is_sq(val)) {
                        hits++;
                        printf("HIT: %d %d %d %llu\n", x, y, z, (unsigned long long)w);
                    }
                }
            }
        }
    }
    printf("Total ordered 4-sq reps of %llu: %d, hits: %d\n", (unsigned long long)n, cnt4, hits);
    return 0;
}
