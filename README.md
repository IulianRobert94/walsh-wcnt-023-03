# A 68-digit four-term arithmetic progression of coprime powerful numbers

**Iulian Robert Andrei**, Independent researcher, Bucharest, Romania · 1 December 2026

## Question

Gary Walsh asked at the West Coast Number Theory meeting (December 2023, problem 023:03): *Is there a quadruple of coprime powerful numbers in arithmetic progression having fewer than 110 digits?* A positive integer is powerful if every prime divisor occurs at least squared. The smallest example known so far had 111 digits and signature [1, 3, 5, 7] (M. A. Bennett and P. G. Walsh, *Computing four-term arithmetic progressions of powerful numbers*, Integers 24A (2024), #A3). [Problem list](https://westcoastnumbertheory.org/wp-content/uploads/2024/12/problem-session-2023.pdf) · [Bennett–Walsh](https://math.colgate.edu/~integers/a3Proc23/a3Proc23.pdf)

## Answer: yes, with 68 digits

```
N    = 5859119363774498842333039841124280112084324740265580242827031324143
N+d  = 10559171770272559730944451053972221856144882285977234139434233226125
N+2d = 15259224176770620619555862266820163600205439831688888036041435128107
N+3d = 19959276583268681508167273479668105344265997377400541932648637030089
d    = 4700052406498060888611411212847941744060557545711653896607201901982
```

| Term | A² · B³ |
|---|---|
| N | 6517161458860078773222617519² · 5167³ |
| N+d | 290643035633370162210145249229303² · 5³ |
| N+2d | 751768881366809747114557985511929² · 3³ |
| N+3d | 4467580618552806989532614844018467² · 1³ |

The four terms are pairwise coprime. Each has the form A²B³ and is therefore powerful. The signature is [5167, 5, 3, 1].

A second new example has 84 digits and signature [17, 23, 29, 35]. Its numbers are in `PowerfulAP.lean` and `verify.py`.

## Verification

- `PowerfulAP.lean` proves `Erdos937.IsCoprimePowerfulAP4 N d` for both examples. The predicate requires d > 0, four powerful terms and pairwise coprimality. It is copied verbatim from google-deepmind/formal-conjectures, together with `Nat.Full` and `Nat.Powerful` (Apache License 2.0). `lean.log` shows that only the axioms `propext`, `Classical.choice` and `Quot.sound` are used. Build with `lake build`; Lean v4.33.1 and Mathlib `0df444a`.
- `verify.py` is a plain Python 3 check with no dependencies. It tests the progression, coprimality and the A²B³ factorizations by trial division and an integer square root.

## How the examples were found

1. Up to scaling, four terms T₁, …, T₄ in arithmetic progression correspond to a rational point (U, Y) on E_D : Y² = U(U+D)(U+4D), with (T₁, T₂, T₃, T₄) ∝ (−2(U+D), −U, 2D, U+4D). Here D is the squarefree part of T₁T₂T₃T₄. Positive progressions come from the bounded real component.
2. Coprime powerful progressions have odd terms. This forces D ≡ 1 (mod 8).
3. In the primitive progression attached to a point, every prime outside a finite set S occurs to even exponent in all terms. Here S consists of 2, 3, the primes of D and the primes in the 2-descent images of a basis. So powerfulness only needs checking at the primes of S.
4. For each D, a Mordell–Weil basis comes from PARI/GP's `ellrank`, saturated at primes ≤ 50. Then `qfminim` on the height matrix lists every point of canonical height at most a fixed bound, in all 2-torsion cosets.

The 68-digit example comes from D = 77505 = 3 · 5 · 5167 (rank 2). The 84-digit example comes from D = 396865 = 5 · 7 · 17 · 23 · 29 (rank 4). The same program recovers the 111-digit Bennett–Walsh example at D = 105. Search code is in `search/`: `ap4.gp`, and `run_range.gp` for a range of D. Within D ≤ 400 000, D ≡ 1 (mod 8), and canonical height ≤ 262, these three are the only progressions found.

## Credit

Iulian Robert Andrei. Claude (Anthropic) assisted with the search, the programs and the Lean proof. Earlier work on related questions of Walsh used OpenAI Codex.
