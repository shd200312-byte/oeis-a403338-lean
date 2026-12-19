"""Optional independent numerical check. Usage: python compare.py b403338.txt"""
from math import gcd
from pathlib import Path
import sys
from flint import fmpz_poly

N = 10000
def E(r, c):
    a = [1] + [0]*N
    for k in range(1, N+1):
        w = c*k**r
        for n in range(k,N+1,k):
            a[n] += w
    return fmpz_poly(a)

x, y, z = E(1,-24), E(3,240), E(5,-504)
P = (10395*x**6 - 103950*x**4*y + 221760*x**3*z - 196020*x**2*y**2
     + 80256*x*y*z - 2712*y**3 - 9728*z**2)
ref = dict(tuple(map(int,line.split())) for line in Path(sys.argv[1]).read_text().splitlines()
           if line.strip() and not line.startswith('#'))
g = 0
for n in range(N+1):
    if P[n] != ref[n]:
        raise ValueError(n)
    if n:
        g = gcd(g, int(P[n]))
print(f'All {N+1} coefficients agree. Finite positive-index gcd = {g}.')
