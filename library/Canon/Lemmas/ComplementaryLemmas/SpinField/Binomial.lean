import Canon.Lemmas.ComplementaryLemmas.SpinField.Operator
import Mathlib.RingTheory.PowerSeries.Binomial

/-!
# The powers of `1 - t`

The binomial series `(1 - t) ^ r` as Laurent series, with the recursion of their coefficients.
-/

noncomputable section

namespace ComplementaryLemmas.SpinField

open HahnSeries PowerSeries

variable (F : Type*) [Field F] [CharZero F]

/-- The binomial series `(1 - t) ^ r`. -/
def oneSub (r : ℚ) : HahnSeries ℤ F :=
  ofPowerSeries ℤ F (rescale (-1) (binomialSeries F r))

variable {F}

/-- The recursion of the binomial coefficients in the lower argument. -/
theorem choose_succ (r : ℚ) (n : ℕ) :
    ((n : ℚ) + 1) * Ring.choose r (n + 1) = (r - n) * Ring.choose r n := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right]
  simp [Polynomial.smeval_mul, Nat.factorial_succ, Polynomial.smeval_natCast]
  field_simp

/-- Exponents add up. -/
theorem oneSub_add (r s : ℚ) : oneSub F (r + s) = oneSub F r * oneSub F s := by
  simp [oneSub, binomialSeries_add]

/-- `(1 - t) ^ 1 = 1 - t` -/
theorem oneSub_one : oneSub F 1 = 1 - single 1 1 := by
  have h := binomialSeries_nat (R := ℚ) (A := F) 1
  rw [Nat.cast_one] at h
  rw [oneSub, h]
  simp [sub_eq_add_neg]

/-- The coefficients of `(1 - t) ^ r`. -/
theorem coeff_oneSub_natCast (r : ℚ) (n : ℕ) :
    (oneSub F r).coeff n = (-1) ^ n * (Ring.choose r n : ℚ) := by
  rw [oneSub, ofPowerSeries_apply_coeff, coeff_rescale, binomialSeries_coeff, Rat.smul_one_eq_cast]

/-- There are no negative powers in `(1 - t) ^ r`. -/
theorem coeff_oneSub_of_neg (r : ℚ) {j : ℤ} (hj : j < 0) : (oneSub F r).coeff j = 0 := by
  rw [oneSub, ofPowerSeries_apply, embDomain_of_notMem_range]
  rintro ⟨n, rfl⟩
  exact absurd hj (by simp)

/-- The recursion of the coefficients of `(1 - t) ^ r`. -/
theorem coeff_oneSub (r : ℚ) (j : ℤ) :
    (j : F) * (oneSub F r).coeff j = (j - 1 - r) * (oneSub F r).coeff (j - 1) := by
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · rw [coeff_oneSub_of_neg r hj, coeff_oneSub_of_neg r (by omega), mul_zero, mul_zero]
  · rw [coeff_oneSub_of_neg r (show (0 : ℤ) - 1 < 0 by norm_num), Int.cast_zero, zero_mul,
      mul_zero]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n + 1 := ⟨(j - 1).toNat, by omega⟩
    have h := congrArg (fun x : ℚ => (x : F)) (choose_succ r n)
    push_cast at h
    rw [add_sub_cancel_right, coeff_oneSub_natCast, ← Nat.cast_succ, coeff_oneSub_natCast]
    push_cast
    rw [pow_succ]
    linear_combination -(-1) ^ n * h

end ComplementaryLemmas.SpinField
