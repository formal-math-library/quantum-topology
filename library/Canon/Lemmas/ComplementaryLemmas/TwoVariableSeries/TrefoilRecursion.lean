/-
The recursion of the two-variable series of the trefoil.
-/
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Int.Cast.Basic
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# The recursion of the trefoil

Let `ε_k` be `-1` for `k` congruent to `1` or `11` modulo `12`, `1` for `5` or `7`, and `0` for the
other residues.  The series `F(x)` with the coefficient `½ ε_k q^{1 + (k² - 1) / 24}` at `x^{k/2}`
and its negative at `x^{-k/2}`, for `k ≥ 1`, satisfies the `q`-difference equation of the coloured
Jones polynomials of the right-handed trefoil, here multiplied by `q^{9/2}`:
`(q^{11/2} x⁵ - q^{9/2} x³) F(q² x) - (q⁵ x⁵ + 1 - q² x³ - q x²) F(q x)
+ (q^{1/2} - q^{7/2} x²) F(x) = 0`.

## Main results

* `ComplementaryLemmas.TwoVariableSeries.trefoil_recursion`: the equation.
-/

namespace ComplementaryLemmas.TwoVariableSeries

/-- Half a period apart the coefficients of the series cancel, except about `0`. -/
theorem sign_mul_add_sign_mul {ε : ℤ → ℚ}
    (hε : ∀ k, ε k = if k % 12 = 1 ∨ k % 12 = 11 then -1 else
      if k % 12 = 5 ∨ k % 12 = 7 then 1 else 0) (k : ℤ) :
    (k.sign * ε k : ℚ) + (k - 6).sign * ε (k - 6) =
      if k = 1 then -2 else if k = 5 then 2 else 0 := by
  have per : ε k + ε (k - 6) = 0 := by
    rw [hε, hε]
    split_ifs <;> first | omega | norm_num
  rcases lt_or_ge k 7 with hk | hk
  · rcases lt_or_ge k 0 with h0 | h0
    · rw [Int.sign_eq_neg_one_of_neg h0, Int.sign_eq_neg_one_of_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
      push_cast
      linear_combination -per
    · have h5 : Int.sign 5 = 1 := rfl
      interval_cases k <;> norm_num [hε, h5]
  · rw [Int.sign_eq_one_of_pos (by omega), Int.sign_eq_one_of_pos (by omega), if_neg (by omega),
      if_neg (by omega)]
    push_cast
    linear_combination per

/-- **The recursion of the trefoil**, at the coefficient of `x^{k/2}`: a factor `x^i` takes the
coefficient at `x^{(k - 2 i)/2}`, and `F(q^j x)` multiplies that one by `q^{j (k - 2 i)/2}`. -/
theorem trefoil_recursion {ε : ℤ → ℚ}
    (hε : ∀ k, ε k = if k % 12 = 1 ∨ k % 12 = 11 then -1 else
      if k % 12 = 5 ∨ k % 12 = 7 then 1 else 0)
    {φ : ℤ → HahnSeries ℚ ℚ}
    (hφ : ∀ k, φ k = HahnSeries.single (1 + ((k : ℚ) ^ 2 - 1) / 24) (k.sign * ε k / 2)) (k : ℤ) :
    HahnSeries.single (11 / 2 + ((k : ℚ) - 10)) 1 * φ (k - 10) -
        HahnSeries.single (9 / 2 + ((k : ℚ) - 6)) 1 * φ (k - 6) -
        (HahnSeries.single (5 + ((k : ℚ) - 10) / 2) 1 * φ (k - 10) +
          HahnSeries.single ((k : ℚ) / 2) 1 * φ k -
          HahnSeries.single (2 + ((k : ℚ) - 6) / 2) 1 * φ (k - 6) -
          HahnSeries.single (1 + ((k : ℚ) - 4) / 2) 1 * φ (k - 4)) +
        (HahnSeries.single (1 / 2 : ℚ) 1 * φ k - HahnSeries.single (7 / 2 : ℚ) 1 * φ (k - 4)) =
      0 := by
  set s : ℤ → ℚ := fun k => k.sign * ε k with hs
  have hm (a e : ℚ) (l : ℤ) (he : 24 * e = 24 * a + 23 + (l : ℚ) ^ 2) :
      HahnSeries.single a (1 : ℚ) * φ l = HahnSeries.single e (s l / 2) := by
    rw [hφ, HahnSeries.single_mul_single, one_mul]
    exact congrArg (HahnSeries.single · _) (by linear_combination -he / 24)
  have h1 : s k + s (k - 6) = if k = 1 then -2 else if k = 5 then 2 else 0 :=
    sign_mul_add_sign_mul hε k
  have h2 : s (k - 4) + s (k - 10) = if k = 5 then -2 else if k = 9 then 2 else 0 := by
    have h := sign_mul_add_sign_mul hε (k - 4)
    rw [show k - 4 - 6 = k - 10 by ring] at h
    refine h.trans ?_
    split_ifs <;> first | rfl | omega
  set A : ℚ := ((k : ℚ) ^ 2 + 4 * k + 15) / 24 with hA
  set B : ℚ := ((k : ℚ) ^ 2 + 12 * k + 23) / 24 with hB
  set D : ℚ := ((k : ℚ) ^ 2 + 35) / 24 with hD
  set E : ℚ := ((k : ℚ) ^ 2 - 8 * k + 123) / 24 with hE
  have h3 : HahnSeries.single A ((s (k - 4) + s (k - 10)) / 2) -
      HahnSeries.single B ((s k + s (k - 6)) / 2) + HahnSeries.single D ((s k + s (k - 6)) / 2) -
        HahnSeries.single E ((s (k - 4) + s (k - 10)) / 2) = 0 := by
    rw [h1, h2]
    by_cases a : k = 1
    · subst a
      norm_num [hA, hB, hD, hE]
    by_cases b : k = 5
    · subst b
      norm_num [hA, hB, hD, hE]
      abel
    by_cases c : k = 9
    · subst c
      norm_num [hA, hB, hD, hE]
    · simp [a, b, c]
  rw [add_div, add_div, HahnSeries.single_add, HahnSeries.single_add, HahnSeries.single_add,
    HahnSeries.single_add] at h3
  rw [hm _ A (k - 10) (by rw [hA]; push_cast; ring), hm _ B (k - 6) (by rw [hB]; push_cast; ring),
    hm _ E (k - 10) (by rw [hE]; push_cast; ring), hm _ B k (by rw [hB]; ring),
    hm _ D (k - 6) (by rw [hD]; push_cast; ring), hm _ A (k - 4) (by rw [hA]; push_cast; ring),
    hm _ D k (by rw [hD]; ring), hm _ E (k - 4) (by rw [hE]; push_cast; ring)]
  linear_combination h3

end ComplementaryLemmas.TwoVariableSeries
