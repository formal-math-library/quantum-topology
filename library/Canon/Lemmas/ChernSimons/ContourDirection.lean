/-
The contribution of the trivial connection does not depend on the direction of the contour.
-/
import Canon.Lemmas.AndersenKashaev.Parameter
import Canon.Lemmas.ChernSimons.RotatedContour
import Canon.Lemmas.ChernSimons.RotatedContourIntegral
import Canon.Lemmas.FurtherTheory.SeifertEigenvalues

/-!
# The direction of the contour

The integral of the eigenvalue integrand over a power of a line is holomorphic in the direction of
the line, as long as the Gaussian decays and the line is not the imaginary axis.  Since it does not
change when the direction is stretched, it is constant where the directions stay in a convex set.
So the contribution of the trivial connection has one value for all lines in the quadrant of the
line of the source.

## Main results

* `ChernSimons.rotatedContourIntegral_eigenvalueIntegrand_eq`
* `ChernSimons.seifertTrivialContribution_eq_of_direction`
-/

open Complex Finset MeasureTheory
open scoped Real

namespace ChernSimons

variable {n N K : ℕ}

/-- The eigenvalue integrand on a line through the origin. -/
theorem seifertEigenvalueIntegrand_line (hn : n = K + 2) (p : Fin n → ℕ) (g η : ℂ) (l : ℕ)
    (u : Fin N → ℝ) :
    seifertEigenvalueIntegrand p g l 0 (fun i => η * (u i : ℂ)) =
      cexp (-(η ^ 2 / (2 * g)) * ((∑ i, u i ^ 2 : ℝ) : ℂ)) *
        ∏ i, ∏ j ∈ Ioi i, RotatedContour.sinhRatio p K (η * ((u i - u j : ℝ) : ℂ)) := by
  rw [seifertEigenvalueIntegrand]
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, sum_const_zero, mul_zero, sub_zero]
  congr 1
  · congr 1
    push_cast
    rw [neg_mul, neg_div, div_mul_eq_mul_div, mul_sum]
    simp only [mul_pow]
  · refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    rw [RotatedContour.sinhRatio, show (n : ℤ) - 2 = (K : ℤ) by omega, zpow_natCast]
    push_cast
    simp only [mul_sub]

/-- The integral of the eigenvalue integrand is holomorphic in the direction of the line. -/
theorem differentiableAt_rotatedContourIntegral (hn : n = K + 2) (p : Fin n → ℕ) (g : ℂ) (l : ℕ)
    {η : ℂ} (hη : η.re ≠ 0) (hg : 0 < (η ^ 2 / (2 * g)).re) :
    DifferentiableAt ℂ (fun z => rotatedContourIntegral z
      (seifertEigenvalueIntegrand (N := N) p g l 0)) η := by
  have hcard : K + 2 = Fintype.card (Fin n) := by rw [Fintype.card_fin, hn]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((((continuous_norm.tendsto η).eventually_lt_const (lt_add_one ‖η‖)).and
      (((continuous_abs.comp continuous_re).tendsto η).eventually_const_lt
        (half_lt_self (abs_pos.2 hη)))).and
      (((by fun_prop : Continuous fun z : ℂ => (z ^ 2 / (2 * g)).re).tendsto η).eventually_const_lt
        (half_lt_self hg)))
  obtain ⟨C, c, hC⟩ := RotatedContour.norm_prod_sinhRatio_le_of_norm_le (N := N) p hcard
    (half_pos (abs_pos.2 hη)) (‖η‖ + 1)
  set b := (η ^ 2 / (2 * g)).re / 2 with hb
  have hb0 : 0 < b := half_pos hg
  refine (differentiableAt_id.pow N).mul
    (AndersenKashaev.differentiableAt_integral_of_dominated hr
      (bound := fun u => C * ∏ i, (Real.exp (-b * u i ^ 2) * Real.exp (c * |u i|)))
      (fun z hz => ?_) ?_ fun u z hz => ⟨?_, ?_⟩)
  · have hz0 : z.re ≠ 0 := abs_pos.1 ((half_pos (abs_pos.2 hη)).trans (hball z hz).1.2)
    simp only [seifertEigenvalueIntegrand_line hn]
    exact ((by fun_prop : Continuous fun u : Fin N → ℝ =>
      cexp (-(z ^ 2 / (2 * g)) * ((∑ i, u i ^ 2 : ℝ) : ℂ))).mul
      (continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
        (RotatedContour.continuous_sinhRatio hz0 p hcard).comp (by fun_prop))).aestronglyMeasurable
  · exact (Integrable.fintype_prod fun _ =>
      RotatedContour.integrable_gaussian_mul_exp_abs hb0 c).const_mul C
  · have hz0 : z.re ≠ 0 := abs_pos.1 ((half_pos (abs_pos.2 hη)).trans (hball z hz).1.2)
    simp only [seifertEigenvalueIntegrand_line hn]
    refine (by fun_prop : DifferentiableAt ℂ
      (fun w : ℂ => cexp (-(w ^ 2 / (2 * g)) * ((∑ i, u i ^ 2 : ℝ) : ℂ))) z).mul
      (DifferentiableAt.fun_finsetProd fun i _ => DifferentiableAt.fun_finsetProd fun j _ => ?_)
    rcases eq_or_ne (u i - u j) 0 with h | h
    · simp only [h, ofReal_zero, mul_zero]
      exact differentiableAt_const _
    · unfold RotatedContour.sinhRatio
      refine DifferentiableAt.div (DifferentiableAt.fun_finsetProd fun m _ => by fun_prop)
        (by fun_prop) (pow_ne_zero _ (mul_ne_zero two_ne_zero (RotatedContour.sinh_ne_zero hz0 h)))
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hball z hz
    rw [seifertEigenvalueIntegrand_line hn, norm_mul, norm_exp, re_mul_ofReal, neg_re,
      prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum, ← mul_sum, ← mul_sum]
    have h0 : 0 ≤ ∑ i, u i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    calc _ ≤ Real.exp (-b * ∑ i, u i ^ 2) * (C * Real.exp (c * ∑ i, |u i|)) := by
          refine mul_le_mul (Real.exp_le_exp.2 ?_) (hC z h1.le h2.le u) (norm_nonneg _)
            (Real.exp_nonneg _)
          exact mul_le_mul_of_nonneg_right (neg_le_neg h3.le) h0
      _ = _ := by ring

/-- **The integral of the eigenvalue integrand does not depend on the line**, as long as the
directions stay in an open convex set off the imaginary axis on which the Gaussian decays. -/
theorem rotatedContourIntegral_eigenvalueIntegrand_eq (hn : n = K + 2) (p : Fin n → ℕ) (g : ℂ)
    (l : ℕ) {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U)
    (h : ∀ η ∈ U, η.re ≠ 0 ∧ 0 < (η ^ 2 / (2 * g)).re) {η η' : ℂ} (hη : η ∈ U) (hη' : η' ∈ U) :
    rotatedContourIntegral η (seifertEigenvalueIntegrand (N := N) p g l 0) =
      rotatedContourIntegral η' (seifertEigenvalueIntegrand (N := N) p g l 0) := by
  have hd (z) (hz : z ∈ U) := differentiableAt_rotatedContourIntegral (N := N) hn p g l
    (h z hz).1 (h z hz).2
  refine hU.is_const_of_deriv_eq_zero hc.isPreconnected
    (fun z hz => (hd z hz).differentiableWithinAt) (fun z hz => ?_) hη hη'
  have h1 : HasDerivAt (fun t : ℝ => rotatedContourIntegral ((t : ℂ) * z)
      (seifertEigenvalueIntegrand (N := N) p g l 0)) (deriv (fun w => rotatedContourIntegral w
        (seifertEigenvalueIntegrand (N := N) p g l 0)) z * z) 1 := by
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z 1 := by
      simpa using (ofRealCLM.hasDerivAt (x := (1 : ℝ))).mul_const z
    refine HasDerivAt.comp_of_eq (h₂ := fun w => rotatedContourIntegral w
      (seifertEigenvalueIntegrand (N := N) p g l 0)) 1 (hd z hz).hasDerivAt h2 (by simp)
  have h3 := h1.unique ((hasDerivAt_const (1 : ℝ) (rotatedContourIntegral z
    (seifertEigenvalueIntegrand (N := N) p g l 0))).congr_of_eventuallyEq
      ((lt_mem_nhds one_pos).mono fun t ht => rotatedContourIntegral_real_mul ht z _))
  exact (mul_eq_zero.1 h3).resolve_right fun e => (h z hz).1 (by rw [e, zero_re])

/-- **The direction of the contour is harmless.**  The contribution of the trivial connection has
one value for all lines `ω ℝ` in the open quadrant that contains the line of the source. -/
theorem seifertTrivialContribution_eq_of_direction (hn : 2 ≤ n) (k : ℕ) (p : Fin n → ℕ)
    (q : Fin n → ℤ) (hl : 0 < k + N) (hp : ∀ m, p m ≠ 0) (hH : seifertH p q ≠ 0) {ω : ℂ}
    (hre : 0 < ω.re) (him : (seifertH p q : ℝ) * ω.im < 0) :
    seifertTrivialContribution N k p q ω = seifertTrivialContribution N k p q := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hP : (0 : ℝ) < (∏ m, p m : ℕ) :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (prod_ne_zero_iff.2 fun m _ => hp m))
  have hl' : (0 : ℝ) < (k + N : ℕ) := Nat.cast_pos.2 hl
  have hH' : (seifertH p q : ℝ) ≠ 0 := Int.cast_ne_zero.2 hH
  rw [FurtherTheory.seifertTrivialContribution_eq_eigenvalues k p q hl hp,
    FurtherTheory.seifertTrivialContribution_eq_eigenvalues k p q hl hp]
  congr 1
  refine rotatedContourIntegral_eigenvalueIntegrand_eq
    (U := {η : ℂ | 0 < (seifertH p q : ℝ) * η.re} ∩ {η : ℂ | 0 < η.im}) rfl p _ _ ?_ ?_
    (fun η hη => ⟨?_, ?_⟩) (by simpa using ⟨him, hre⟩) ?_
  · exact (isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_lt continuous_const continuous_im)
  · exact (convex_halfSpace_gt (f := fun η : ℂ => (seifertH p q : ℝ) * η.re)
      ⟨fun _ _ => by simp [mul_add], fun _ _ => by simp [mul_left_comm]⟩ 0).inter
      (convex_halfSpace_im_gt 0)
  · rintro h
    simp [h] at hη
  · have e : η ^ 2 / (2 * ((∏ m, p m : ℕ) * (2 * π * I / ((k + N : ℕ) : ℂ)) / (seifertH p q : ℂ))) =
        (((k + N : ℕ) / (4 * π * (∏ m, p m : ℕ)) * seifertH p q : ℝ) : ℂ) * (-I * η ^ 2) := by
      have h1 : ((∏ m, p m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
      have h2 : ((k + N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hl'.ne'
      have h3 : (seifertH p q : ℂ) ≠ 0 := by exact_mod_cast hH
      have h4 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      push_cast at h1 h2 ⊢
      field_simp
      linear_combination 4 * η ^ 2 * I_sq
    rw [e, re_ofReal_mul, neg_mul, neg_re, I_mul_re, neg_neg, sq, mul_im, mul_assoc]
    have h1 : 0 < (seifertH p q : ℝ) * η.re := hη.1
    have h2 : 0 < η.im := hη.2
    refine mul_pos (by positivity) ?_
    nlinarith [mul_pos h1 h2]
  · have e : cexp (-(π * I * ((seifertH p q).sign : ℂ)) / 4) =
        cexp ((-(π / 4 * (seifertH p q).sign) : ℝ) * I) := by
      congr 1
      push_cast
      ring
    rw [e]
    have h0 : 0 < √2 / 2 := by positivity
    suffices h : 0 < (seifertH p q : ℝ) * Real.sin (π / 4 * (seifertH p q).sign) ∧
        0 < Real.cos (π / 4 * (seifertH p q).sign) by
      constructor
      · change 0 < (seifertH p q : ℝ) * (I * _).re
        rw [I_mul_re, exp_ofReal_mul_I_im, Real.sin_neg, neg_neg]
        exact h.1
      · change 0 < (I * _).im
        rw [I_mul_im, exp_ofReal_mul_I_re, Real.cos_neg]
        exact h.2
    rcases hH.lt_or_gt with h | h
    · have : (seifertH p q : ℝ) < 0 := Int.cast_lt_zero.2 h
      rw [Int.sign_eq_neg_one_of_neg h]
      simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, Real.sin_neg, Real.cos_neg,
        Real.sin_pi_div_four, Real.cos_pi_div_four]
      exact ⟨by nlinarith, h0⟩
    · have : 0 < (seifertH p q : ℝ) := Int.cast_pos.2 h
      rw [Int.sign_eq_one_of_pos h]
      simp only [Int.cast_one, mul_one, Real.sin_pi_div_four, Real.cos_pi_div_four]
      exact ⟨by positivity, h0⟩

end ChernSimons
