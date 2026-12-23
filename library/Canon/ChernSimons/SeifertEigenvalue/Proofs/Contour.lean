/-
The summand of the surgery sum and the eigenvalue integrand on their contours.
-/
import Canon.ChernSimons.SeifertEigenvalue
import Canon.Lemmas.ChernSimons.RotatedContour
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The two contours

With `ω = exp (πi s / 4)`, `s` the sign of `H = ± 1`, the eigenvalue integrand on `ω ℝ` is a
Gaussian times ratios of hyperbolic sines, continuous and absolutely integrable.  The summand of
the surgery sum on `ω⁻¹ ℝ` is, after scaling by `l / 2π`, that integrand up to the sign of the
pairs.

## Main results

* `ChernSimons.seifertEigenvalueIntegrand_contour`
* `ChernSimons.normalisedSummand_contour`
* `ChernSimons.integral_normalisedSummand_contour`
-/

noncomputable section

open Finset MeasureTheory
open scoped Real

namespace ChernSimons

variable {n N K : ℕ}

/-- The summand with `2 sin` in place of each `-2i sin` and each `sin`. -/
def normalisedSummand (k : ℕ) (p : Fin n → ℕ) (H : ℤ) (x : Fin N → ℂ) : ℂ :=
  Complex.exp (-(π * Complex.I * (H : ℂ) * ∑ i, x i ^ 2) /
      (((k + N : ℕ) : ℂ) * ((∏ m, p m : ℕ) : ℂ))) *
    ∏ i, ∏ j ∈ Ioi i,
      (∏ m, 2 * Complex.sin (π * (x i - x j) / (((k + N : ℕ) : ℂ) * (p m : ℂ)))) /
        (2 * Complex.sin (π * (x i - x j) / ((k + N : ℕ) : ℂ))) ^ ((n : ℤ) - 2)

/-- The summand of the page is a constant times the normalised one. -/
theorem seifertSurgerySummand_eq (hn : n = K + 2) (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (x : Fin N → ℂ) :
    seifertSurgerySummand k p q x =
      (-(-2 * Complex.I) ^ K) ^ (∑ i : Fin N, (Ioi i).card) *
        normalisedSummand k p (seifertH p q) x := by
  rw [seifertSurgerySummand, normalisedSummand, mul_left_comm, ← prod_pow_eq_pow_sum,
    ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  subst hn
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [show ((K + 2 : ℕ) : ℤ) - 2 = (K : ℤ) by omega, zpow_natCast, zpow_natCast, mul_pow, mul_pow,
    pow_add (-2 : ℂ), pow_add Complex.I, pow_add (2 : ℂ), Complex.I_sq]
  have h2 : (2 : ℂ) ^ K ≠ 0 := pow_ne_zero _ two_ne_zero
  simp only [div_eq_mul_inv, mul_inv]
  field_simp

/-- The sign, the powers of `2πi` and the factors `i / 2` cancel the constant of the summand. -/
theorem sumFactor_mul (hn : n = K + 2) (N : ℕ) {l : ℂ} :
    (-1) ^ (N * (N - 1) / 2) * (2 * (π : ℂ) * Complex.I / l) ^ N *
        (Complex.I / 2) ^ (((n : ℤ) - 2) * ((N * (N - 1) / 2 : ℕ) : ℤ)) *
        (-(-2 * Complex.I) ^ K) ^ (∑ i : Fin N, (Ioi i).card) =
      (2 * (π : ℂ) * Complex.I / l) ^ N := by
  have hD : ∑ i : Fin N, (Ioi i).card = N * (N - 1) / 2 := by
    rw [← Finset.sum_range_id, ← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp Fin.revPerm]
    refine sum_congr rfl fun i _ => ?_
    simp only [Fin.revPerm_apply, Fin.card_Ioi, Fin.val_rev]
    omega
  rw [hD, show ((n : ℤ) - 2) * ((N * (N - 1) / 2 : ℕ) : ℤ) = ((K * (N * (N - 1) / 2) : ℕ) : ℤ) by
    rw [hn]; push_cast; ring, zpow_natCast, pow_mul,
    mul_comm ((-1 : ℂ) ^ _) ((2 * (π : ℂ) * Complex.I / l) ^ N), mul_assoc, mul_assoc, ← mul_pow,
    ← mul_pow]
  have h : (-1 : ℂ) * ((Complex.I / 2) ^ K * -(-2 * Complex.I) ^ K) = 1 := by
    rw [mul_neg, ← mul_pow, show Complex.I / 2 * (-2 * Complex.I) = (1 : ℂ) by
      linear_combination -Complex.I_sq, one_pow]
    ring
  rw [h, one_pow, mul_one]

/-- The direction of the contour in the eigenvalues. -/
def contourDirection (s : ℤ) : ℂ :=
  Complex.exp (π * Complex.I * (s : ℂ) / 4)

/-- The square of the direction. -/
theorem contourDirection_sq {s : ℤ} (hs : s = 1 ∨ s = -1) :
    contourDirection s ^ 2 = Complex.I * s := by
  rw [contourDirection, ← Complex.exp_nat_mul]
  rcases hs with rfl | rfl
  · rw [show ((2 : ℕ) : ℂ) * (π * Complex.I * ((1 : ℤ) : ℂ) / 4) = (π : ℂ) / 2 * Complex.I by
      push_cast; ring, Complex.exp_pi_div_two_mul_I]
    simp
  · rw [show ((2 : ℕ) : ℂ) * (π * Complex.I * ((-1 : ℤ) : ℂ) / 4) = -(π : ℂ) / 2 * Complex.I by
      push_cast; ring, Complex.exp_neg_pi_div_two_mul_I]
    simp

/-- The contour is not the imaginary axis. -/
theorem contourDirection_re_ne_zero {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (contourDirection s).re ≠ 0 := by
  rw [contourDirection, Complex.exp_re]
  refine mul_ne_zero (Real.exp_ne_zero _) ?_
  have h : (π * Complex.I * (s : ℂ) / 4).im = π / 4 * s := by simp; ring
  rw [h]
  rcases hs with rfl | rfl <;> simp [Real.cos_pi_div_four, Real.cos_neg]

/-- The dual direction. -/
theorem contourDirection_inv {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (contourDirection s)⁻¹ = -(Complex.I * s) * contourDirection s := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [show contourDirection s * (-(Complex.I * s) * contourDirection s) =
    -(Complex.I * s) * contourDirection s ^ 2 by ring, contourDirection_sq hs]
  rcases hs with rfl | rfl <;> simp

/-- The square of a point of the contour over the coupling is a nonnegative real. -/
theorem contour_sq_div {l P : ℕ} {H : ℤ} (hH : H = 1 ∨ H = -1) (hl : 0 < l) (hP : 0 < P) (u : ℂ) :
    (contourDirection H * u) ^ 2 / ((P : ℂ) * (2 * π * Complex.I / (l : ℂ)) / (H : ℂ)) =
      (((l : ℝ) / (2 * π * P) : ℝ) : ℂ) * u ^ 2 := by
  rw [mul_pow, contourDirection_sq hH]
  have : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne'
  have : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hP.ne'
  have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hH2 : (H : ℂ) * H = 1 := by rcases hH with rfl | rfl <;> norm_num
  have : (H : ℂ) ≠ 0 := fun h => by simp [h] at hH2
  push_cast
  field_simp
  linear_combination u ^ 2 * hH2

/-- **The eigenvalue integrand on its contour.** -/
theorem seifertEigenvalueIntegrand_contour (hn : n = K + 2) (p : Fin n → ℕ) {l P : ℕ} {H : ℤ}
    (hH : H = 1 ∨ H = -1) (hl : 0 < l) (hP : 0 < P) (u : Fin N → ℝ) :
    seifertEigenvalueIntegrand p ((P : ℂ) * (2 * π * Complex.I / (l : ℂ)) / (H : ℂ)) l 0
        (fun i => contourDirection H * (u i : ℂ)) =
      Complex.exp (-(((l : ℝ) / (4 * π * P) : ℝ) : ℂ) * ∑ i, (u i : ℂ) ^ 2) *
        ∏ i, ∏ j ∈ Ioi i,
          RotatedContour.sinhRatio p K (contourDirection H * ((u i - u j : ℝ) : ℂ)) := by
  rw [seifertEigenvalueIntegrand]
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, sum_const_zero, mul_zero, sub_zero]
  congr 1
  · congr 1
    rw [mul_comm (2 : ℂ), ← div_div, neg_div, sum_div,
      sum_congr rfl fun i _ => contour_sq_div hH hl hP (u i : ℂ), ← mul_sum]
    push_cast
    ring
  · refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    rw [RotatedContour.sinhRatio, show (n : ℤ) - 2 = (K : ℤ) by omega, zpow_natCast]
    push_cast
    simp only [mul_sub]

/-- The integrand is continuous on its contour. -/
theorem continuous_seifertEigenvalueIntegrand_contour (hn : n = K + 2) (p : Fin n → ℕ) {l P : ℕ}
    {H : ℤ} (hH : H = 1 ∨ H = -1) (hl : 0 < l) (hP : 0 < P) :
    Continuous fun u : Fin N → ℝ =>
      seifertEigenvalueIntegrand p ((P : ℂ) * (2 * π * Complex.I / (l : ℂ)) / (H : ℂ)) l 0
        fun i => contourDirection H * (u i : ℂ) := by
  simp only [seifertEigenvalueIntegrand_contour hn p hH hl hP]
  exact (by fun_prop : Continuous fun u : Fin N → ℝ =>
      Complex.exp (-(((l : ℝ) / (4 * π * P) : ℝ) : ℂ) * ∑ i, (u i : ℂ) ^ 2)).mul
    (continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
      (RotatedContour.continuous_sinhRatio (contourDirection_re_ne_zero hH) p
        (k := K) (by simp [hn])).comp (by fun_prop))

/-- The integrand is absolutely integrable on its contour. -/
theorem integrable_seifertEigenvalueIntegrand_contour (hn : n = K + 2) (p : Fin n → ℕ) {l P : ℕ}
    {H : ℤ} (hH : H = 1 ∨ H = -1) (hl : 0 < l) (hP : 0 < P) :
    Integrable fun u : Fin N → ℝ =>
      seifertEigenvalueIntegrand p ((P : ℂ) * (2 * π * Complex.I / (l : ℂ)) / (H : ℂ)) l 0
        fun i => contourDirection H * (u i : ℂ) := by
  simp only [seifertEigenvalueIntegrand_contour hn p hH hl hP]
  exact RotatedContour.integrable_gaussian_mul_prod_sinhRatio (contourDirection_re_ne_zero hH) p
    (by simp [hn]) (by positivity)

/-- **The summand on the dual contour**, scaled by `l / 2π`, is the integrand up to the sign of
the pairs. -/
theorem normalisedSummand_contour (hn : n = K + 2) (k : ℕ) (p : Fin n → ℕ) {H : ℤ}
    (hH : H = 1 ∨ H = -1) (hl : 0 < k + N) (hP : 0 < ∏ m, p m) (u : Fin N → ℝ) :
    normalisedSummand k p H (fun i => (contourDirection H)⁻¹ *
        ((((k + N : ℕ) : ℝ) / (2 * π) * u i : ℝ) : ℂ)) =
      (-1) ^ (∑ i : Fin N, (Ioi i).card) *
        seifertEigenvalueIntegrand p
          (((∏ m, p m : ℕ) : ℂ) * (2 * π * Complex.I / ((k + N : ℕ) : ℂ)) / (H : ℂ)) (k + N) 0
          fun i => contourDirection H * (u i : ℂ) := by
  set l : ℂ := ((k + N : ℕ) : ℂ) with hl_def
  set ω := contourDirection H with hω
  have hl0 : l ≠ 0 := Nat.cast_ne_zero.2 hl.ne'
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hP0 : ((∏ m, p m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hP.ne'
  have hH2 : (H : ℂ) * H = 1 := by rcases hH with rfl | rfl <;> norm_num
  have hH0 : (H : ℂ) ≠ 0 := fun h => by simp [h] at hH2
  have hinv : ω⁻¹ = -(Complex.I * H) * ω := contourDirection_inv hH
  have hsq : ω ^ 2 = Complex.I * H := contourDirection_sq hH
  rw [normalisedSummand, seifertEigenvalueIntegrand, mul_left_comm]
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, sum_const_zero, mul_zero, sub_zero]
  congr 1
  · congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_ofNat, hinv, mul_pow, neg_sq, hsq, Complex.I_sq, ← mul_sum]
    field_simp
    linear_combination (((k + N : ℕ) : ℂ) * (∑ i, (u i : ℂ) ^ 2) * (H : ℂ) ^ 2) * Complex.I_sq -
      (((k + N : ℕ) : ℂ) * ∑ i, (u i : ℂ) ^ 2) * hH2
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  have hc : (Complex.I * H) ^ 2 = -1 := by
    rw [mul_pow, Complex.I_sq, sq, hH2, mul_one]
  have key : ∀ e : ℂ, 2 * Complex.sin ((π : ℂ) * (ω⁻¹ * ((((k + N : ℕ) : ℝ) / (2 * π) * u i : ℝ)) -
      ω⁻¹ * ((((k + N : ℕ) : ℝ) / (2 * π) * u j : ℝ))) / (l * e)) =
        -(Complex.I * H) * (2 * Complex.sinh ((ω * (u i : ℂ) - ω * (u j : ℂ)) / (2 * e))) := by
    intro e
    rw [show (π : ℂ) * (ω⁻¹ * ((((k + N : ℕ) : ℝ) / (2 * π) * u i : ℝ)) -
        ω⁻¹ * ((((k + N : ℕ) : ℝ) / (2 * π) * u j : ℝ))) / (l * e) =
      ((π : ℂ) / π) * (l / l) * (-((H : ℂ) * (((ω * (u i : ℂ) - ω * (u j : ℂ)) / (2 * e))) *
        Complex.I)) by
        rw [hinv]
        push_cast [hl_def]
        simp only [div_eq_mul_inv, mul_inv]
        ring, div_self hπ, div_self hl0, one_mul, one_mul, Complex.sin_neg, Complex.sin_mul_I]
    rcases hH with rfl | rfl
    · simp only [Int.cast_one, one_mul]; ring
    · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, Complex.sinh_neg]; ring
  have h1 := key 1
  rw [mul_one, mul_one] at h1
  rw [← hl_def]
  simp only [key, h1]
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have hpow : (-(Complex.I * H)) ^ n = (-(Complex.I * H)) ^ K * -1 := by
    rw [hn, pow_add, neg_sq, hc]
  rw [show (n : ℤ) - 2 = (K : ℤ) by omega, zpow_natCast, zpow_natCast, mul_pow, hpow]
  have : (-(Complex.I * H)) ^ K ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero hH0))
  rw [mul_assoc ((-(Complex.I * H)) ^ K), mul_div_mul_left _ _ this, mul_div_assoc]

/-- The summand is absolutely integrable on the dual contour. -/
theorem integrable_normalisedSummand_contour (hn : n = K + 2) (k : ℕ) (p : Fin n → ℕ) {H : ℤ}
    (hH : H = 1 ∨ H = -1) (hl : 0 < k + N) (hP : 0 < ∏ m, p m) :
    Integrable fun u : Fin N → ℝ =>
      normalisedSummand k p H fun i => (contourDirection H)⁻¹ * (u i : ℂ) := by
  have hc : ((k + N : ℕ) : ℝ) / (2 * π) ≠ 0 := by
    have : (0 : ℝ) < (k + N : ℕ) := Nat.cast_pos.2 hl
    positivity
  refine (integrable_comp_smul_iff volume _ hc).1 ?_
  simp only [Pi.smul_apply, smul_eq_mul, normalisedSummand_contour hn k p hH hl hP]
  exact (integrable_seifertEigenvalueIntegrand_contour hn p hH hl hP).const_mul _

/-- **The integral of the summand over the dual contour.** -/
theorem integral_normalisedSummand_contour (hn : n = K + 2) (k : ℕ) (p : Fin n → ℕ) {H : ℤ}
    (hH : H = 1 ∨ H = -1) (hl : 0 < k + N) (hP : 0 < ∏ m, p m) :
    (∫ u : Fin N → ℝ, normalisedSummand k p H fun i => (contourDirection H)⁻¹ * (u i : ℂ)) =
      (((k + N : ℕ) : ℂ) / (2 * π)) ^ N * ((-1) ^ (∑ i : Fin N, (Ioi i).card) *
        ∫ u : Fin N → ℝ, seifertEigenvalueIntegrand p
          (((∏ m, p m : ℕ) : ℂ) * (2 * π * Complex.I / ((k + N : ℕ) : ℂ)) / (H : ℂ)) (k + N) 0
          fun i => contourDirection H * (u i : ℂ)) := by
  have hc : (0 : ℝ) < ((k + N : ℕ) : ℝ) / (2 * π) := by
    have : (0 : ℝ) < (k + N : ℕ) := Nat.cast_pos.2 hl
    positivity
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Fin N → ℝ))
    (fun u => normalisedSummand k p H fun i => (contourDirection H)⁻¹ * (u i : ℂ))
    (((k + N : ℕ) : ℝ) / (2 * π)) (hR := hc.le)
  simp only [Pi.smul_apply, smul_eq_mul, normalisedSummand_contour hn k p hH hl hP,
    integral_const_mul, Module.finrank_fin_fun, Complex.real_smul] at h
  rw [h, ← mul_assoc]
  push_cast
  rw [mul_inv_cancel₀, one_mul]
  refine pow_ne_zero _ ?_
  exact div_ne_zero (by exact_mod_cast hl.ne') (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))

end ChernSimons

end
