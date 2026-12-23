import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Power series at nilpotent elements

* `nilValue K x f`: the value of `f` at an element `x` with `x ^ (K + 1) = 0`.
* `sub_mul_sum_nilValue`: the inverse of `(z + x) ⊗ 1 - 1 ⊗ y` for nilpotent `x` and `y`.
-/

open Finset PowerSeries

noncomputable section

namespace ComplementaryLemmas.TwoMatrix

variable {B : Type*} [Ring B] [Algebra ℂ B]

/-- The value of a power series at an element whose power `K + 1` vanishes. -/
def nilValue (K : ℕ) (x : B) (f : PowerSeries ℂ) : B :=
  ∑ k ∈ range (K + 1), coeff k f • x ^ k

/-- The value of a polynomial. -/
theorem aeval_eq_nilValue {K : ℕ} {x : B} (hx : x ^ (K + 1) = 0) (p : Polynomial ℂ) :
    Polynomial.aeval x p = nilValue K x (p : PowerSeries ℂ) := by
  rw [Polynomial.aeval_eq_sum_range' (n := p.natDegree + 1 + (K + 1)) (by omega), nilValue]
  simp only [Polynomial.coeff_coe]
  symm
  refine Finset.sum_subset (range_subset_range.2 (Nat.le_add_left _ _)) fun k _ hk => ?_
  have h : x ^ k = 0 := by
    rw [show k = K + 1 + (k - (K + 1)) by simp at hk; omega, pow_add, hx, zero_mul]
  rw [h, smul_zero]

/-- The value of a product. -/
theorem nilValue_mul {K : ℕ} {x : B} (hx : x ^ (K + 1) = 0) (f g : PowerSeries ℂ) :
    nilValue K x (f * g) = nilValue K x f * nilValue K x g := by
  have h1 (f : PowerSeries ℂ) : nilValue K x f = Polynomial.aeval x (trunc (K + 1) f) := by
    rw [aeval_eq_nilValue hx]
    exact Finset.sum_congr rfl fun k hk => by
      rw [Polynomial.coeff_coe, coeff_trunc, if_pos (mem_range.1 hk)]
  rw [h1 f, h1 g, ← map_mul, aeval_eq_nilValue hx]
  exact Finset.sum_congr rfl fun k hk => by
    rw [coeff_mul_eq_coeff_trunc_mul_trunc f g (mem_range.1 hk), ← Polynomial.coe_mul,
      Polynomial.coeff_coe]

/-- The value of a constant plus the variable. -/
theorem nilValue_C_add_X {K : ℕ} {x : B} (hx : x ^ (K + 1) = 0) (z : ℂ) :
    nilValue K x (C z + X) = algebraMap ℂ B z + x := by
  rw [← Polynomial.coe_C, ← Polynomial.coe_X, ← Polynomial.coe_add, ← aeval_eq_nilValue hx]
  simp

/-- The value at one. -/
theorem nilValue_one {K : ℕ} {x : B} (hx : x ^ (K + 1) = 0) : nilValue K x 1 = 1 := by
  rw [← Polynomial.coe_one, ← aeval_eq_nilValue hx, map_one]

/-- The first terms of the value of a power series. -/
theorem nilValue_eq {K : ℕ} {x : B} (hx : x ^ (K + 1) = 0) (f : PowerSeries ℂ) :
    nilValue K x f = coeff 0 f • 1 + coeff 1 f • x +
      ∑ k ∈ range (K + 1), if 2 ≤ k then coeff k f • x ^ k else 0 := by
  cases K with
  | zero =>
    rw [zero_add, pow_one] at hx
    simp [nilValue, hx]
  | succ K =>
    rw [nilValue, sum_range_succ', sum_range_succ', sum_range_succ', sum_range_succ']
    simp
    abel

/-- The inverse of `(z + x) ⊗ 1 - 1 ⊗ y` for nilpotent `x` and `y` is the sum of
`(z + x) ^ (-k - 1) ⊗ y ^ k`. Here `⊗` is any multiplicative operation. -/
theorem sub_mul_sum_nilValue {B' C' : Type*} [Ring B'] [Ring C'] (β : B → B' → C')
    (hmul : ∀ a a' b b', β a b * β a' b' = β (a * a') (b * b')) (hone : β 1 1 = 1)
    (hzero : ∀ a, β a 0 = 0) {K : ℕ} {x : B} {y : B'} (hx : x ^ (K + 1) = 0)
    (hy : y ^ (K + 1) = 0) {z : ℂ} (hz : z ≠ 0) :
    (β (algebraMap ℂ B z + x) 1 - β 1 y) *
      ∑ k ∈ range (K + 1), β (nilValue K x ((C z + X)⁻¹ ^ (k + 1))) (y ^ k) = 1 := by
  have hu : (C z + X) * (C z + X)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simpa using hz)
  have h1 (k : ℕ) : (algebraMap ℂ B z + x) * nilValue K x ((C z + X)⁻¹ ^ (k + 1)) =
      nilValue K x ((C z + X)⁻¹ ^ k) := by
    rw [← nilValue_C_add_X hx, ← nilValue_mul hx, pow_succ', ← mul_assoc, hu, one_mul]
  rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
  simp only [hmul, h1, one_mul, ← pow_succ']
  rw [Finset.sum_range_succ', Finset.sum_range_succ _ K, hy, hzero, add_zero, pow_zero, pow_zero,
    nilValue_one hx, hone, add_sub_cancel_left]

end ComplementaryLemmas.TwoMatrix
