import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.NormNum

/-!
# WCNT 023:03 — four-term arithmetic progressions of pairwise coprime powerful numbers

Gary Walsh asked (West Coast Number Theory, December 2023, problem 023:03) whether there is
a four-term arithmetic progression of coprime powerful numbers with fewer than 110 digits.
The smallest previously known example had 111 digits (Bennett–Walsh, *Integers* 24A (2024), #A3).

This file checks two examples with 68 and 84 digits.

The definitions `Nat.Full`, `Nat.Powerful` and `Erdos937.IsCoprimePowerfulAP4` are copied verbatim
from google-deepmind/formal-conjectures (Apache License 2.0):
`FormalConjecturesForMathlib/Data/Nat/Full.lean` and `FormalConjectures/ErdosProblems/937.lean`.
-/

namespace Nat

/--
A natural number $n$ is said to be $k$-full (or $k$-powerful) if for every prime factor $p$ of $n$,
the $k$-th power $p^k$ also divides $n$.
-/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

/--
A [Powerful number](https://en.wikipedia.org/wiki/Powerful_number) is a natural number $n$ where
for every prime divisor $p$, $p^2$ divides $n$.
Powerful numbers are also known as "squareful", "square-full", or "$2$-full".
-/
abbrev Powerful : ℕ → Prop := (2).Full

end Nat

namespace Erdos937
open Nat

/-- The four numbers $a, a+d, a+2d, a+3d$ form a four-term arithmetic progression ($d > 0$) of
pairwise coprime powerful numbers. -/
def IsCoprimePowerfulAP4 (a d : ℕ) : Prop :=
  0 < d ∧
  a.Powerful ∧ (a + d).Powerful ∧ (a + 2 * d).Powerful ∧ (a + 3 * d).Powerful ∧
  a.Coprime (a + d) ∧ a.Coprime (a + 2 * d) ∧ a.Coprime (a + 3 * d) ∧
  (a + d).Coprime (a + 2 * d) ∧ (a + d).Coprime (a + 3 * d) ∧ (a + 2 * d).Coprime (a + 3 * d)

end Erdos937

/-- Every number of the form `a^2 * b^3` is powerful. -/
theorem powerful_sq_mul_cube (a b : ℕ) : (a ^ 2 * b ^ 3).Powerful := by
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ a ^ 2 * b ^ 3 := Nat.dvd_of_mem_primeFactors hp
  rcases (Nat.Prime.dvd_mul hpp).1 hdvd with h | h
  · have ha : p ∣ a := hpp.dvd_of_dvd_pow h
    exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd ha 2) _
  · have hb : p ∣ b := hpp.dvd_of_dvd_pow h
    have h2 : p ^ 2 ∣ b ^ 3 := (pow_dvd_pow_of_dvd hb 2).trans (pow_dvd_pow b (by norm_num))
    exact Dvd.dvd.mul_left h2 _

/-- 68 digits; terms `A^2 B^3` with `B = 5167, 5, 3, 1`. -/
theorem wcnt_023_03_sixty_eight_digits : Erdos937.IsCoprimePowerfulAP4 5859119363774498842333039841124280112084324740265580242827031324143 4700052406498060888611411212847941744060557545711653896607201901982 := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · rw [show (5859119363774498842333039841124280112084324740265580242827031324143 : ℕ) = 6517161458860078773222617519 ^ 2 * 5167 ^ 3 by norm_num]
    exact powerful_sq_mul_cube _ _
  · rw [show (5859119363774498842333039841124280112084324740265580242827031324143 + 4700052406498060888611411212847941744060557545711653896607201901982 : ℕ) = 290643035633370162210145249229303 ^ 2 * 5 ^ 3 by norm_num]
    exact powerful_sq_mul_cube _ _
  · rw [show (5859119363774498842333039841124280112084324740265580242827031324143 + 2 * 4700052406498060888611411212847941744060557545711653896607201901982 : ℕ) = 751768881366809747114557985511929 ^ 2 * 3 ^ 3 by norm_num]
    exact powerful_sq_mul_cube _ _
  · rw [show (5859119363774498842333039841124280112084324740265580242827031324143 + 3 * 4700052406498060888611411212847941744060557545711653896607201901982 : ℕ) = 4467580618552806989532614844018467 ^ 2 * 1 ^ 3 by norm_num]
    exact powerful_sq_mul_cube _ _

/-- 84 digits; terms `A^2 B^3` with `B = 17, 23, 29, 35`. -/
theorem wcnt_023_03_eighty_four_digits : Erdos937.IsCoprimePowerfulAP4 28568109454565209262041865624469352814221592836516709335447577137004409361459082753 200049039207360869729234357580093018646574801238735847331967113399168653586321158374 := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · rw [show (28568109454565209262041865624469352814221592836516709335447577137004409361459082753 : ℕ) = 2411389516540498385127708138762658932791 ^ 2 * 17 ^ 3 by norm_num]
    exact powerful_sq_mul_cube _ _
  · rw [show (28568109454565209262041865624469352814221592836516709335447577137004409361459082753 + 200049039207360869729234357580093018646574801238735847331967113399168653586321158374 : ℕ) = 4334735952995484645960590568996548822609 ^ 2 * 23 ^ 3 by norm_num]
    exact powerful_sq_mul_cube _ _
  · rw [show (28568109454565209262041865624469352814221592836516709335447577137004409361459082753 + 2 * 200049039207360869729234357580093018646574801238735847331967113399168653586321158374 : ℕ) = 4192399085172512774262059585607986770003 ^ 2 * 29 ^ 3 by norm_num]
    exact powerful_sq_mul_cube _ _
  · rw [show (28568109454565209262041865624469352814221592836516709335447577137004409361459082753 + 3 * 200049039207360869729234357580093018646574801238735847331967113399168653586321158374 : ℕ) = 3829348769933042312100202219751644361779 ^ 2 * 35 ^ 3 by norm_num]
    exact powerful_sq_mul_cube _ _

#print axioms wcnt_023_03_sixty_eight_digits
#print axioms wcnt_023_03_eighty_four_digits
