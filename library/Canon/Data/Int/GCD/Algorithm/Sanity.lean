import Canon.Data.Int.GCD.Algorithm
import Mathlib.Data.Nat.Digits.Lemmas

namespace IntGCDAlgorithmSanity

/-- Agreement for `nt-con-division-algorithm`: for `b ≠ 0`, core's `Int.ediv`, `Int.emod` return
integers `q`, `r` with `0 ≤ r < |b|` and `a = bq + r`, which is what the source's algorithm
computes.
See more: Stein, *Elementary Number Theory*, Algorithm 1.1.12.
Catalogue: nt-con-division-algorithm. -/
theorem ediv_emod_division_algorithm (a b : ℤ) (hb : b ≠ 0) :
    0 ≤ Int.emod a b ∧ Int.emod a b < |b| ∧ a = b * Int.ediv a b + Int.emod a b :=
  ⟨Int.emod_nonneg a hb, Int.emod_lt_abs a hb, (Int.mul_ediv_add_emod a b).symm⟩

/-- Characterisation of `nt-con-division-algorithm` in its sign cases: the remainder is
non-negative whatever the signs, `−7 = 2 · (−4) + 1` and `7 = (−2) · (−3) + 1`. Truncating
division gives `(−3, −1)` in the first case and floor division `(−4, −1)` in the second.
See more: Stein, *Elementary Number Theory*, Algorithm 1.1.12.
Catalogue: nt-con-division-algorithm. -/
theorem ediv_emod_neg_dividend_neg_divisor :
    ((-7 : ℤ) / 2, (-7 : ℤ) % 2) = (-4, 1) ∧ ((7 : ℤ) / (-2), (7 : ℤ) % (-2)) = (-3, 1) ∧
      (Int.tdiv (-7) 2, Int.tmod (-7) 2) = (-3, -1) ∧
      (Int.fdiv 7 (-2), Int.fmod 7 (-2)) = (-4, -1) := by
  decide

/-- Characterisation of `nt-con-division-algorithm` on an instance with negative divisor: the
pair `((−7) / (−2), (−7) % (−2)) = (4, 1)` is the only `(q, r)` with `−7 = (−2) q + r` and
`0 ≤ r < |−2|`.
See more: Stein, *Elementary Number Theory*, Algorithm 1.1.12.
Catalogue: nt-con-division-algorithm. -/
theorem ediv_emod_unique_neg_neg (q r : ℤ) :
    (-7 = -2 * q + r ∧ 0 ≤ r ∧ r < |(-2 : ℤ)|) ↔ (q, r) = ((-7 : ℤ) / (-2), (-7 : ℤ) % (-2)) := by
  have h : ((-7 : ℤ) / (-2), (-7 : ℤ) % (-2)) = (4, 1) := by decide
  have habs : |(-2 : ℤ)| = 2 := by decide
  rw [h, habs, Prod.mk.injEq]
  omega

/-- Agreement for `nt-con-euclidean-algorithm-2`: `Int.gcd a b` is the `gcd(a, b)` the source's
algorithm computes, a common divisor of `a` and `b` that every common divisor divides, and the
largest common divisor when `a ≠ 0` or `b ≠ 0` (the source's definition); it lies in `ℕ`, so it
is non-negative.
See more: Stein, *Elementary Number Theory*, Algorithm 1.1.13.
Catalogue: nt-con-euclidean-algorithm-2. -/
theorem gcd_euclidean_algorithm (a b : ℤ) :
    (Int.gcd a b : ℤ) ∣ a ∧ (Int.gcd a b : ℤ) ∣ b ∧
      (∀ d : ℤ, d ∣ a → d ∣ b → d ∣ (Int.gcd a b : ℤ)) ∧
      ∀ d : ℤ, (a ≠ 0 ∨ b ≠ 0) → d ∣ a → d ∣ b → d ≤ Int.gcd a b :=
  ⟨Int.gcd_dvd_left a b, Int.gcd_dvd_right a b, fun _ ha hb => Int.dvd_coe_gcd ha hb,
    fun _ h ha hb => Int.le_of_dvd (Int.natCast_pos.mpr (Int.gcd_pos_iff.mpr h))
      (Int.dvd_coe_gcd ha hb)⟩

/-- Test for `nt-con-euclidean-algorithm-2` (the source's worked example): the algorithm on
`(2261, 1275)` outputs `17`, and on `(−2261, −1275)` also `17` (step (1) replaces the inputs by
their absolute values, so the output is non-negative).
See more: Stein, *Elementary Number Theory*, Algorithm 1.1.13.
Catalogue: nt-con-euclidean-algorithm-2. -/
theorem gcd_2261_1275 : Int.gcd 2261 1275 = 17 ∧ Int.gcd (-2261) (-1275) = 17 := by
  decide

/-- Degenerate cases of `nt-con-euclidean-algorithm-2`, decided by the source's step (1): with
`b = 0` the output is `|a|` (here `gcd(−5, 0) = 5`), and `gcd(0, 0) = 0`.
See more: Stein, *Elementary Number Theory*, Algorithm 1.1.13.
Catalogue: nt-con-euclidean-algorithm-2. -/
theorem gcd_neg_five_zero_and_zero_zero : Int.gcd (-5) 0 = 5 ∧ Int.gcd 0 0 = 0 := by
  decide

/-- Agreement for `nt-con-extended-euclidean-algorithm`: Mathlib's coefficients `x`, `y` satisfy
the source's output equation `ax + by = g` with `g = gcd(a, b)`, by `Nat.xgcd` on natural
numbers and by `Int.gcdA`, `Int.gcdB` on integers of any sign.
See more: Stein, *Elementary Number Theory*, Algorithm 2.3.7.
Catalogue: nt-con-extended-euclidean-algorithm. -/
theorem xgcd_extended_euclidean_algorithm :
    (∀ a b : ℕ, (a : ℤ) * (Nat.xgcd a b).1 + b * (Nat.xgcd a b).2 = Nat.gcd a b) ∧
      ∀ a b : ℤ, a * Int.gcdA a b + b * Int.gcdB a b = Int.gcd a b :=
  ⟨fun a b => (Nat.gcd_eq_gcd_ab a b).symm, fun a b => (Int.gcd_eq_gcd_ab a b).symm⟩

/-- Test for `nt-con-extended-euclidean-algorithm` (the source's back-substitution example):
on `(130, 61)` the algorithm outputs `g = 1`, `x = 23`, `y = −49`, and `130 x + 61 y = g`.
See more: Stein, *Elementary Number Theory*, Algorithm 2.3.7; Example 2.3.4, pp. 32–33.
Catalogue: nt-con-extended-euclidean-algorithm. -/
theorem xgcd_130_61 :
    Nat.gcd 130 61 = 1 ∧ Nat.xgcd 130 61 = (23, -49) ∧
      (130 : ℤ) * Nat.gcdA 130 61 + 61 * Nat.gcdB 130 61 = Nat.gcd 130 61 := by
  refine ⟨by decide, ?_, ?_⟩
  · simp only [Nat.xgcd, Nat.ofNat_pos, Nat.xgcdAux_rec, Nat.reduceMod, Nat.cast_ofNat,
      Int.reduceDiv, mul_one, sub_self, mul_zero, sub_zero, zero_sub, Int.reduceNeg, mul_neg,
      Int.reduceMul, sub_neg_eq_add, Int.reduceAdd, one_mul, Int.reduceSub, zero_lt_one,
      Nat.cast_one, Int.ediv_one, Nat.xgcd_zero_left]
  · simp only [Nat.gcdA, Nat.xgcd, Nat.ofNat_pos, Nat.xgcdAux_rec, Nat.reduceMod, Nat.cast_ofNat,
      Int.reduceDiv, mul_one, sub_self, mul_zero, sub_zero, zero_sub, Int.reduceNeg, mul_neg,
      Int.reduceMul, sub_neg_eq_add, Int.reduceAdd, one_mul, Int.reduceSub, zero_lt_one,
      Nat.cast_one, Int.ediv_one, Nat.xgcd_zero_left, Nat.gcdB, Nat.reduceGcd]

/-- On `(7, 5)` 
source's range `a > b`) the output is `x = −2`, `y = 3`, i.e. `1 = 3·5 − 2·7`, the identity the
source's Example 2.3.3 finds for `a = 5`, `b = 7`.
See more: Stein, *Elementary Number Theory*, Algorithm 2.3.7; Example 2.3.3, p. 32.
Catalogue: nt-con-extended-euclidean-algorithm. -/
theorem xgcd_7_5 : Nat.xgcd 7 5 = (-2, 3) := by
  simp only [Nat.xgcd, Nat.ofNat_pos, Nat.xgcdAux_rec, Nat.reduceMod, Nat.cast_ofNat,
    Int.reduceDiv, mul_one, sub_self, mul_zero, sub_zero, zero_sub, Int.reduceNeg, mul_neg,
    sub_neg_eq_add, Int.reduceAdd, zero_lt_one, Nat.cast_one, Int.ediv_one, Int.reduceMul,
    Int.reduceSub, Nat.xgcd_zero_left]

/-- Degenerate case of `nt-con-extended-euclidean-algorithm`, decided by the source's step (2):
with `b = 0` the algorithm stops at once with `g = a`, `x = 1`, `y = 0` (here `a = 5`).
See more: Stein, *Elementary Number Theory*, Algorithm 2.3.7.
Catalogue: nt-con-extended-euclidean-algorithm. -/
theorem xgcd_five_zero : Nat.gcd 5 0 = 5 ∧ Nat.xgcd 5 0 = (1, 0) := by
  refine ⟨by decide, ?_⟩
  simp only [Nat.xgcd, Nat.ofNat_pos, Nat.xgcdAux_rec, Nat.zero_mod, Nat.cast_zero,
    Nat.cast_ofNat, Int.zero_ediv, mul_one, sub_self, mul_zero, sub_zero, Nat.xgcd_zero_left]

/-- Agreement for `nt-con-binary-expansion-algorithm`: the entry of `Nat.digits 2 m` at index `i`
is the source's `ε_i`, least significant first: each is `0` or `1`, and `m = Σ ε_i 2^i`.
See more: Stein, *Elementary Number Theory*, Algorithm 2.3.11.
Catalogue: nt-con-binary-expansion-algorithm. -/
theorem digits_binary_expansion (m : ℕ) :
    (∀ ε ∈ Nat.digits 2 m, ε = 0 ∨ ε = 1) ∧
      ((Nat.digits 2 m).mapIdx fun i ε => ε * 2 ^ i).sum = m := by
  refine ⟨fun ε hε => ?_, ?_⟩
  · have := Nat.digits_lt_base (by decide) hε
    omega
  · rw [← Nat.ofDigits_eq_sum_mapIdx, Nat.ofDigits_digits]

/-- Characterisation of `nt-con-binary-expansion-algorithm` on an instance: `91 = 1011011₂`,
and the algorithm lists the digits least significant first, `ε_0 = 1, ε_1 = 1, ε_2 = 0, …`.
See more: Stein, *Elementary Number Theory*, Algorithm 2.3.11.
Catalogue: nt-con-binary-expansion-algorithm. -/
theorem digits_two_91 : Nat.digits 2 91 = [1, 1, 0, 1, 1, 0, 1] := by
  decide

/-- Degenerate cases of `nt-con-binary-expansion-algorithm`: for `m = 0` the loop never runs and
there are no digits; the loop produces no leading zeros, so `8` has exactly four digits.
See more: Stein, *Elementary Number Theory*, Algorithm 2.3.11.
Catalogue: nt-con-binary-expansion-algorithm. -/
theorem digits_two_zero_and_eight :
    Nat.digits 2 0 = [] ∧ Nat.digits 2 8 = [0, 0, 0, 1] := by
  decide

end IntGCDAlgorithmSanity

