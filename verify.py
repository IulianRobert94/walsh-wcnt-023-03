"""Independent plain-Python check of both new examples for WCNT 023:03.
For each term: strip primes < 10^5 (none may occur exactly once); the rest must be a perfect square."""
from math import gcd, isqrt

EXAMPLES = {
    "68 digits": (5859119363774498842333039841124280112084324740265580242827031324143,
                  4700052406498060888611411212847941744060557545711653896607201901982),
    "84 digits": (28568109454565209262041865624469352814221592836516709335447577137004409361459082753,
                  200049039207360869729234357580093018646574801238735847331967113399168653586321158374),
}
LIM = 10**5
sieve = bytearray([1]) * LIM; sieve[0] = sieve[1] = 0
for i in range(2, isqrt(LIM) + 1):
    if sieve[i]: sieve[i*i::i] = bytearray(len(sieve[i*i::i]))
PRIMES = [i for i in range(LIM) if sieve[i]]

def powerful_certificate(t):
    n, A, B = t, 1, 1
    for p in PRIMES:
        if n % p: continue
        e = 0
        while n % p == 0: n //= p; e += 1
        assert e >= 2, f"prime {p} occurs exactly once"
        if e % 2: B *= p; A *= p ** ((e - 3) // 2)
        else: A *= p ** (e // 2)
    r = isqrt(n); assert r * r == n, "cofactor is not a square"
    A *= r; assert A * A * B ** 3 == t
    return A, B

for name, (N, d) in EXAMPLES.items():
    T = [N + k * d for k in range(4)]
    assert d > 0 and gcd(N, d) == 1
    assert all(gcd(T[i], T[j]) == 1 for i in range(4) for j in range(i + 1, 4))
    sig = [powerful_certificate(t)[1] for t in T]
    print(f"{name}: max {max(len(str(t)) for t in T)} digits, signature {sig}, pairwise coprime, all powerful")
print("OK")
