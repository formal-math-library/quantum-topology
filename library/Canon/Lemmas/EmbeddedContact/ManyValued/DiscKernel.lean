/-
Kernels on small discs whose differences are divergences.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.Polar
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Kernels on discs

For functions with weak derivatives, averages over discs of different size about the same point
differ by an integral over the derivative. We give smooth kernels on the discs of radius `2⁻ⁿ` whose
differences are divergences of vector fields with compact support.

## Main results

* `EmbeddedContact.exists_kernel_seq`: these kernels.
-/

open Complex MeasureTheory Metric Real Set
open scoped ContDiff

namespace EmbeddedContact

/-- A kernel on the unit disc such that its difference to the same kernel on the half is the
divergence of a vector field. -/
theorem exists_kernel : ∃ (B : ℝ) (κ : ℂ → ℝ) (V : ℂ → ℂ), 0 ≤ B ∧ Continuous κ ∧ (∀ u, |κ u| ≤ B) ∧
    (∀ u, 1 ≤ ‖u‖ → κ u = 0) ∧ ∫ u, κ u = 1 ∧ ContDiff ℝ ∞ V ∧ (∀ u, ‖V u‖ ≤ B) ∧
      tsupport V ⊆ ball 0 1 ∧
        ∀ u, (fderiv ℝ V u 1).re + (fderiv ℝ V u I).im = κ u - 4 * κ (2 * u) := by
  set K : ℝ → ℝ := fun q => Real.smoothTransition (2 * q - 1 / 2) with hK
  have hKs : ContDiff ℝ ∞ K := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hK0 (q : ℝ) (hq : q ≤ 1 / 4) : K q = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hK1 (q : ℝ) (hq : 3 / 4 ≤ q) : K q = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hK' : Continuous (deriv K) := hKs.continuous_deriv (by simp)
  have hd0 (q : ℝ) (hq : 3 / 4 < q) : deriv K q = 0 := by
    have h1 : K =ᶠ[nhds q] fun _ => 1 := by
      filter_upwards [lt_mem_nhds hq] with u hu
      exact hK1 u hu.le
    rw [h1.deriv_eq, deriv_const]
  have hd1 (q : ℝ) (hq : q < 1 / 4) : deriv K q = 0 := by
    have h1 : K =ᶠ[nhds q] fun _ => 0 := by
      filter_upwards [gt_mem_nhds hq] with u hu
      exact hK0 u hu.le
    rw [h1.deriv_eq, deriv_const]
  obtain ⟨B₁, hB₁⟩ := hK'.bounded_above_of_compact_support
    (HasCompactSupport.intro (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 3 / 4)) fun q hq => by
      rw [mem_Icc, not_and_or, not_le, not_le] at hq
      exact hq.elim (hd1 q) (hd0 q))
  set f : ℝ → ℝ := fun q => (K q - K (4 * q)) / (2 * π * q) with hf
  have hfs : ContDiff ℝ ∞ f := by
    refine contDiff_iff_contDiffAt.2 fun q => ?_
    rcases eq_or_ne q 0 with rfl | hq
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num)] with u hu
      simp [hf, hK0 u (by linarith), hK0 (4 * u) (by linarith)]
    · exact (hKs.contDiffAt.sub (hKs.comp (contDiff_const.mul contDiff_id)).contDiffAt).div
        (contDiffAt_const.mul contDiffAt_id) (mul_ne_zero (by positivity) hq)
  have hqf (q : ℝ) : q * f q = (K q - K (4 * q)) / (2 * π) := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · simp only [hf]
      field_simp
  have hff (q : ℝ) : f q + q * deriv f q = (deriv K q - 4 * deriv K (4 * q)) / (2 * π) := by
    have h1 : HasDerivAt (fun q => q * f q) (1 * f q + q * deriv f q) q :=
      (hasDerivAt_id' q).mul (hfs.differentiable (by simp)).differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun q => (K q - K (4 * q)) / (2 * π))
        ((deriv K q - deriv K (4 * q) * (4 * 1)) / (2 * π)) q :=
      ((hKs.differentiable (by simp)).differentiableAt.hasDerivAt.sub
        (HasDerivAt.comp (h₂ := K) q (hKs.differentiable (by simp)).differentiableAt.hasDerivAt
          ((hasDerivAt_id' q).const_mul 4))).div_const _
    rw [funext hqf] at h1
    have h3 := h1.unique h2
    rw [one_mul] at h3
    rw [h3]
    ring
  set V : ℂ → ℂ := fun u => (f (‖u‖ ^ 2) : ℂ) * u with hV
  have hVs : ContDiff ℝ ∞ V := (ofRealCLM.contDiff.comp (hfs.comp (contDiff_id.norm_sq ℝ))).mul
    contDiff_id
  have hV0 : tsupport V ⊆ {u | ‖u‖ ^ 2 ≤ 3 / 4} := by
    refine closure_minimal (fun u hu => ?_) (isClosed_le (by fun_prop) continuous_const)
    by_contra h1
    rw [mem_ofPred_eq, not_le] at h1
    exact hu (by simp [hV, hf, hK1 _ h1.le, hK1 (4 * ‖u‖ ^ 2) (by linarith)])
  have hV1 : tsupport V ⊆ ball 0 1 := fun u hu => by
    have h1 := hV0 hu
    rw [mem_ofPred_eq] at h1
    rw [mem_ball_zero_iff]
    nlinarith [norm_nonneg u]
  obtain ⟨B₂, hB₂⟩ := hVs.continuous.bounded_above_of_compact_support
    ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_tsupport V)
      (hV1.trans ball_subset_closedBall))
  refine ⟨max (B₁ / π) B₂, fun u => deriv K (‖u‖ ^ 2) / π, V,
    le_max_of_le_right ((norm_nonneg _).trans (hB₂ 0)), by fun_prop, fun u => ?_, fun u hu => ?_,
    ?_, hVs, fun u => (hB₂ u).trans (le_max_right _ _), hV1, fun u => ?_⟩
  · rw [abs_div, abs_of_pos Real.pi_pos]
    exact (div_le_div_of_nonneg_right (hB₁ _) Real.pi_pos.le).trans (le_max_left _ _)
  · beta_reduce
    rw [hd0, zero_div]
    nlinarith
  · have h1 : Continuous fun u : ℂ => deriv K (‖u‖ ^ 2) / π := by fun_prop
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball 0 1) fun u hu => by
      rw [mem_ball_zero_iff, not_lt] at hu
      rw [hd0 _ (by nlinarith), zero_div], setIntegral_ball_eq
      ((h1.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
        ball_subset_closedBall)]
    have h2 (s : ℝ) : HasDerivAt (fun s => K (s ^ 2)) (deriv K (s ^ 2) * (2 * s)) s := by
      have h3 : HasDerivAt (fun s => K (s ^ 2)) _ s := HasDerivAt.comp (h₂ := K) s
        (hKs.differentiable (by simp)).differentiableAt.hasDerivAt (hasDerivAt_pow 2 s)
      exact h3.congr_deriv (by simp)
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun s _ => h2 s)
      (by apply Continuous.intervalIntegrable; fun_prop)
    rw [one_pow, hK1 1 (by norm_num), zero_pow two_ne_zero, hK0 0 (by norm_num), sub_zero,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h3
    refine Eq.trans (setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_) h3
    simp only [norm_circleMap_zero, sq_abs, intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring
  · have h1 : HasFDerivAt (fun u : ℂ => ‖u‖ ^ 2)
        (2 • (innerSL ℝ u).comp (ContinuousLinearMap.id ℝ ℂ)) u := (hasFDerivAt_id u).norm_sq
    have h2 : HasFDerivAt (fun u : ℂ => (f (‖u‖ ^ 2) : ℂ)) (ofRealCLM.comp (deriv f (‖u‖ ^ 2) •
        (2 • (innerSL ℝ u).comp (ContinuousLinearMap.id ℝ ℂ)))) u :=
      ofRealCLM.hasFDerivAt.comp u (HasDerivAt.comp_hasFDerivAt (h₂ := f) u
        (hfs.differentiable (by simp)).differentiableAt.hasDerivAt h1)
    have h3 : HasFDerivAt V _ u := h2.mul (hasFDerivAt_id u)
    beta_reduce
    rw [h3.fderiv]
    have h4 := hff (‖u‖ ^ 2)
    have h5 : ‖2 * u‖ ^ 2 = 4 * ‖u‖ ^ 2 := by
      rw [norm_mul]
      norm_num
      ring
    rw [h5]
    have h6 : ‖u‖ ^ 2 = u.re * u.re + u.im * u.im := by rw [Complex.sq_norm, normSq_apply]
    have h7 : deriv K (‖u‖ ^ 2) / π - 4 * (deriv K (4 * ‖u‖ ^ 2) / π) =
        2 * (f (‖u‖ ^ 2) + ‖u‖ ^ 2 * deriv f (‖u‖ ^ 2)) := by
      rw [h4]
      field_simp
    rw [h7]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      Complex.inner, ContinuousLinearMap.id_apply, smul_eq_mul, nsmul_eq_mul, ofRealCLM_apply]
    simp only [mul_re, add_re, add_im, mul_im, ofReal_re, ofReal_im, conj_re, conj_im, I_re,
      I_im, mul_one, mul_zero, sub_zero, zero_mul, add_zero, zero_add, one_mul, sub_neg_eq_add]
    push_cast
    linear_combination (-2 * deriv f (‖u‖ ^ 2)) * h6

/-- Kernels on small discs, with total mass one, whose differences are divergences of vector
fields. -/
theorem exists_kernel_seq : ∃ (B : ℝ) (κ : ℕ → ℂ → ℝ) (V : ℕ → ℂ → ℂ), 0 ≤ B ∧
    (∀ n, Continuous (κ n)) ∧ (∀ n u, |κ n u| ≤ B * 4 ^ n) ∧
      (∀ n u, (1 / 2) ^ n ≤ ‖u‖ → κ n u = 0) ∧ (∀ n, ∫ u, κ n u = 1) ∧
        (∀ n, ContDiff ℝ ∞ (V n)) ∧ (∀ n u, ‖V n u‖ ≤ B * 2 ^ n) ∧
          (∀ n, tsupport (V n) ⊆ ball 0 ((1 / 2) ^ n)) ∧
            ∀ n u, (fderiv ℝ (V n) u 1).re + (fderiv ℝ (V n) u I).im = κ n u - κ (n + 1) u := by
  obtain ⟨B, κ, V, hB, hκ, hκB, hκ0, hκ1, hV, hVB, hVs, hd⟩ := exists_kernel
  have h2 (n : ℕ) : (0 : ℝ) < 2 ^ n := by positivity
  have h3 (n : ℕ) (u : ℂ) : ‖(2 : ℂ) ^ n * u‖ = 2 ^ n * ‖u‖ := by simp
  have h4 (n : ℕ) (u : ℂ) : (1 / 2) ^ n ≤ ‖u‖ ↔ 1 ≤ ‖(2 : ℂ) ^ n * u‖ := by
    rw [h3, one_div, inv_pow, inv_le_iff_one_le_mul₀' (h2 n)]
  refine ⟨B, fun n u => 4 ^ n * κ (2 ^ n * u), fun n u => 2 ^ n * V (2 ^ n * u), hB,
    fun n => by fun_prop, fun n u => ?_, fun n u hu => ?_, fun n => ?_, fun n => ?_, fun n u => ?_,
    fun n => ?_, fun n u => ?_⟩
  · rw [abs_mul, abs_of_pos (by positivity), mul_comm]
    gcongr
    exact hκB _
  · simp [hκ0 _ ((h4 n u).1 hu)]
  · have h5 := Measure.integral_comp_smul volume κ (2 ^ n : ℝ)
    rw [Complex.finrank_real_complex, hκ1, smul_eq_mul, mul_one, abs_of_pos (by positivity)] at h5
    have h6 (u : ℂ) : (2 : ℂ) ^ n * u = (2 ^ n : ℝ) • u := by simp
    simp only [h6, integral_const_mul]
    rw [h5, ← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  · exact contDiff_const.mul (hV.comp (contDiff_const.mul contDiff_id))
  · rw [norm_mul, norm_pow, Complex.norm_ofNat, mul_comm]
    gcongr
    exact hVB _
  · have h5 : tsupport (fun u => (2 : ℂ) ^ n * V (2 ^ n * u)) ⊆
        (fun u => 2 ^ n * u) ⁻¹' tsupport V :=
      closure_minimal (fun u hu => subset_tsupport V fun h6 => hu (by simp [h6]))
        ((isClosed_tsupport V).preimage (by fun_prop))
    intro u hu
    have h6 := hVs (h5 hu)
    rw [mem_ball_zero_iff] at h6 ⊢
    exact lt_of_not_ge fun h7 => absurd ((h4 n u).1 h7) (not_le.2 h6)
  · have h5 (v : ℂ) : fderiv ℝ (fun u => (2 : ℂ) ^ n * V (2 ^ n * u)) u v =
        (4 ^ n : ℝ) • fderiv ℝ V (2 ^ n * u) v := by
      have h6 : HasFDerivAt (fun u : ℂ => (2 : ℂ) ^ n * u)
          ((2 : ℂ) ^ n • ContinuousLinearMap.id ℝ ℂ) u := (hasFDerivAt_id u).const_mul _
      have h7 : HasFDerivAt (fun u => (2 : ℂ) ^ n * V (2 ^ n * u)) _ u :=
        (HasFDerivAt.comp (g := V) u (hV.differentiable (by simp)).differentiableAt.hasFDerivAt
          h6).const_mul ((2 : ℂ) ^ n)
      rw [h7.fderiv]
      have h8 : (2 : ℂ) ^ n * v = (2 ^ n : ℝ) • v := by simp
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, h8, map_smul]
      rw [real_smul, real_smul, ← mul_assoc]
      push_cast
      rw [← mul_pow]
      norm_num
    have h6 : (2 : ℂ) ^ (n + 1) * u = 2 * (2 ^ n * u) := by ring
    beta_reduce
    rw [h5, h5, smul_re, smul_im, smul_eq_mul, smul_eq_mul, ← mul_add, hd, h6]
    ring

end EmbeddedContact
