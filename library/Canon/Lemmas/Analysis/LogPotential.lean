/-
The logarithmic potential of a bounded function.
-/
import Canon.Lemmas.Analysis.ParametricSetIntegral
import Canon.Lemmas.MeasurableRiemannMapping.UniformTransform
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Logarithmic potentials

The real part of a primitive of the Cauchy transform of a real function `μ` is the logarithmic
potential of `μ`. If the mass of `μ` is bounded, then the oscillation of this potential is at most a
multiple of the logarithm of the maximum of `μ`.

## Main result

* `MeasurableRiemann.exists_abs_sub_le_log`
-/

open Complex MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff

noncomputable section

namespace MeasurableRiemann

private theorem integrable_inv_mul_inv : Integrable fun s : ℂ => ‖s‖⁻¹ * (1 + ‖s‖ ^ 2)⁻¹ := by
  have h1 := (setIntegral_norm_inv_sub_le 1 0).1
  have h2 := integrable_rpow_neg_one_add_norm_sq (E := ℂ) (μ := volume) (r := 3)
    (by rw [finrank_real_complex]; norm_num)
  refine (((integrable_indicator_iff measurableSet_closedBall).2 h1).add (h2.const_mul 2)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun s => ?_)
  have h3 : 0 < 1 + ‖s‖ ^ 2 := by positivity
  have h4 : (1 + ‖s‖ ^ 2) ^ (-3 / 2 : ℝ) = (√(1 + ‖s‖ ^ 2))⁻¹ * (1 + ‖s‖ ^ 2)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h3.le, ← Real.rpow_neg_one, ← Real.rpow_add h3]
    norm_num
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, h4]
  by_cases hs : s ∈ closedBall (0 : ℂ) 1
  · rw [indicator_of_mem hs, sub_zero, norm_inv]
    have h5 : ‖s‖⁻¹ * (1 + ‖s‖ ^ 2)⁻¹ ≤ ‖s‖⁻¹ := mul_le_of_le_one_right (by positivity)
      (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖s‖]))
    have h6 : 0 ≤ 2 * ((√(1 + ‖s‖ ^ 2))⁻¹ * (1 + ‖s‖ ^ 2)⁻¹) := by positivity
    linarith
  · rw [indicator_of_notMem hs, zero_add, ← mul_assoc]
    rw [mem_closedBall_zero_iff, not_le] at hs
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩

/-- The error of a smooth approximation of `1 / s`. -/
private theorem abs_re_div_sub_le {M : ℝ} (hM : 0 < M) (s v : ℂ) :
    |(v / s).re - (conj s * v).re / (‖s‖ ^ 2 + M⁻¹ ^ 2)| ≤
      M * ‖v‖ * (‖M • s‖⁻¹ * (1 + ‖M • s‖ ^ 2)⁻¹) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  have h1 : (v / s).re = (conj s * v).re / ‖s‖ ^ 2 := by
    rw [show v / s = conj s * v * ((normSq s)⁻¹ : ℝ) by rw [div_eq_mul_inv, inv_def]; ring,
      re_mul_ofReal, normSq_eq_norm_sq, div_eq_mul_inv]
  have h2 : |(conj s * v).re| ≤ ‖s‖ * ‖v‖ :=
    (abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_conj])
  have h3 : 0 < ‖s‖ := norm_pos_iff.2 hs
  have h4 : (conj s * v).re / ‖s‖ ^ 2 - (conj s * v).re / (‖s‖ ^ 2 + M⁻¹ ^ 2) =
      (conj s * v).re * (‖s‖ ^ 2 * (1 + ‖M • s‖ ^ 2))⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg hM.le]
    field_simp
    ring
  rw [h1, h4, abs_mul, abs_of_pos (a := (_ : ℝ)⁻¹) (by positivity)]
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
  rw [norm_smul, Real.norm_of_nonneg hM.le]
  field_simp

/-- **The oscillation of a logarithmic potential.** -/
theorem exists_abs_sub_le_log {R : ℝ} (hR : 0 ≤ R) {s : Set ℂ} (hs : Convex ℝ s)
    (hsR : s ⊆ closedBall 0 R) : ∃ C, 0 ≤ C ∧ ∀ {μ h : ℂ → ℝ} {B M : ℝ}, Continuous μ →
      (∀ z ∉ closedBall 0 R, μ z = 0) → 1 ≤ M → (∀ z, |μ z| ≤ M) → ∫ z, |μ z| ≤ B →
      (∀ z ∈ s, DifferentiableAt ℝ h z ∧
        ∀ v, fderiv ℝ h z v = (cauchyTransform (fun z => μ z) z * v).re) →
      ∀ x ∈ s, ∀ y ∈ s, |h x - h y| ≤ C * (1 + B * (1 + Real.log M)) := by
  set k : ℂ → ℝ := fun s => ‖s‖⁻¹ * (1 + ‖s‖ ^ 2)⁻¹
  set C₀ := ∫ s, k s
  have hC₀ : 0 ≤ C₀ := integral_nonneg fun s => by positivity
  refine ⟨C₀ * (2 * R) + (2 + Real.log (4 * R ^ 2 + 1)), ?_,
    fun {μ h B M} hμ h0 hM hμM hB hh x hx y hy => ?_⟩
  · have := Real.log_nonneg (show 1 ≤ 4 * R ^ 2 + 1 by nlinarith)
    positivity
  have hM0 : 0 < M := one_pos.trans_le hM
  set K := closedBall (0 : ℂ) R
  set c := M⁻¹ ^ 2
  have hc : 0 < c := by positivity
  have hpos (s : ℂ) : 0 < ‖s‖ ^ 2 + c := by positivity
  set f : ℂ × ℂ → ℝ := fun p => Real.log (‖p.1 - p.2‖ ^ 2 + c)
  have hf : ContDiff ℝ 1 f := (((contDiff_fst.sub contDiff_snd).norm_sq ℝ).add contDiff_const).log
    fun p => (hpos _).ne'
  have hf' (z y v : ℂ) : fderiv ℝ f (z, y) (v, 0) = 2 * ((conj (z - y) * v).re /
      (‖z - y‖ ^ 2 + c)) := by
    have h1 : HasFDerivAt (fun p : ℂ × ℂ => p.1 - p.2)
        (ContinuousLinearMap.fst ℝ ℂ ℂ - ContinuousLinearMap.snd ℝ ℂ ℂ) (z, y) :=
      hasFDerivAt_fst.sub hasFDerivAt_snd
    have h2 := ((h1.norm_sq.add_const c).log (hpos _).ne').fderiv
    refine (DFunLike.congr_fun h2 (v, 0)).trans ?_
    simp [Complex.inner, div_eq_inv_mul]
    ring
  set L : ℂ → ℝ := fun z => ∫ y in K, μ y • f (z, y)
  have hL (z : ℂ) := ParametricSetIntegral.hasFDerivAt_setIntegral (μ := volume) (w := μ)
    isOpen_univ uniqueDiffOn_univ (isCompact_closedBall (0 : ℂ) R) (subset_univ _) hμ.continuousOn
    hf.contDiffOn (mem_univ z)
  have hL' (z v : ℂ) : fderiv ℝ L z v =
      ∫ y in K, μ y * (2 * ((conj (z - y) * v).re / (‖z - y‖ ^ 2 + c))) := by
    refine (ParametricSetIntegral.fderiv_setIntegral_apply (μ := volume) (w := μ) isOpen_univ
      uniqueDiffOn_univ (isCompact_closedBall (0 : ℂ) R) (subset_univ _) hμ.continuousOn
        hf.contDiffOn (mem_univ z) v).trans ?_
    simp only [univ_prod_univ, fderivWithin_univ, hf', smul_eq_mul]
    rfl
  have hi (z v : ℂ) : Integrable fun y => (μ y : ℂ) / (z - y) * v :=
    (integrable_div_sub (r := R) (continuous_ofReal.comp hμ)
      (fun y hy => by simp [h0 y hy]) z).mul_const v
  have hre (z v y : ℂ) : ((μ y : ℂ) / (z - y) * v).re = μ y * (v / (z - y)).re := by
    rw [← re_ofReal_mul]
    ring_nf
  have hT (z v : ℂ) : (cauchyTransform (fun z => μ z) z * v).re =
      Real.pi⁻¹ * ∫ y in K, μ y * (v / (z - y)).re := by
    rw [cauchyTransform_apply, mul_assoc, ← ofReal_inv, re_ofReal_mul, ← integral_mul_const,
      ← reCLM_apply, ← reCLM.integral_comp_comm (hi z v),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [h0 y hy, zero_mul]]
    simp only [reCLM_apply, hre]
  -- the error
  have h1 (z : ℂ) (hz : z ∈ s) :
      ‖fderiv ℝ (fun z => h z - (2 * Real.pi)⁻¹ * L z) z‖ ≤ C₀ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hC₀ fun v => ?_
    have e1 : fderiv ℝ (fun z => h z - (2 * Real.pi)⁻¹ * L z) z v = Real.pi⁻¹ *
        ∫ y in K, μ y * ((v / (z - y)).re - (conj (z - y) * v).re / (‖z - y‖ ^ 2 + c)) := by
      have e2 : IntegrableOn (fun y => μ y * (v / (z - y)).re) K := by
        simpa only [IntegrableOn, hre, reCLM_apply] using
          (reCLM.integrable_comp (hi z v)).integrableOn (s := K)
      have e3 : IntegrableOn (fun y => μ y * ((conj (z - y) * v).re / (‖z - y‖ ^ 2 + c))) K := by
        refine ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (Continuous.continuousOn
          (hμ.mul (Continuous.div ?_ ?_ fun y => (hpos _).ne')))
        · fun_prop
        · fun_prop
      rw [fderiv_fun_sub (hh z hz).1 ((hL z).differentiableAt.const_mul _), fderiv_const_mul
        (hL z).differentiableAt, sub_apply, smul_apply, (hh z hz).2, hT, hL', smul_eq_mul]
      simp only [mul_sub]
      rw [integral_sub e2 e3, mul_sub]
      simp only [mul_left_comm _ (2 : ℝ), integral_const_mul]
      have := Real.pi_ne_zero
      field_simp
    have e2 : Integrable fun y => M * (M * ‖v‖ * k (M • (z - y))) :=
      (((integrable_inv_mul_inv.comp_smul hM0.ne').comp_sub_left z).const_mul _).const_mul _
    have e3 : ∫ y, M * (M * ‖v‖ * k (M • (z - y))) = ‖v‖ * C₀ := by
      rw [integral_const_mul, integral_const_mul, integral_sub_left_eq_self (fun y => k (M • y)),
        Measure.integral_comp_smul, finrank_real_complex, abs_of_pos (by positivity), smul_eq_mul]
      field_simp
      rfl
    have e4 : ‖∫ y in K, μ y * ((v / (z - y)).re - (conj (z - y) * v).re / (‖z - y‖ ^ 2 + c))‖ ≤
        ‖v‖ * C₀ := by
      refine (norm_integral_le_of_norm_le e2.integrableOn (ae_of_all _ fun y => ?_)).trans
        ((setIntegral_le_integral e2 (ae_of_all _ fun y => ?_)).trans_eq e3)
      · rw [norm_mul]
        exact mul_le_mul (hμM y) (abs_re_div_sub_le hM0 _ _) (norm_nonneg _) hM0.le
      · simp only [k, Pi.zero_apply]
        positivity
    rw [e1, norm_mul, Real.norm_of_nonneg (by positivity), mul_comm C₀]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
      (by linarith [Real.two_le_pi]))).trans e4
  -- the potential
  have h2 (z : ℂ) (hz : z ∈ s) :
      |L z| ≤ B * (2 * Real.log M + Real.log (4 * R ^ 2 + 1)) := by
    have e1 : Integrable fun y => |μ y| := hμ.abs.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R) fun y hy => by
        rw [h0 y hy, abs_zero])
    have e2 : 0 ≤ 2 * Real.log M + Real.log (4 * R ^ 2 + 1) := by
      have e3 := Real.log_nonneg hM
      have e4 := Real.log_nonneg (show 1 ≤ 4 * R ^ 2 + 1 by nlinarith)
      positivity
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (g := fun y => |μ y| * (2 * Real.log M +
      Real.log (4 * R ^ 2 + 1))) (e1.mul_const _).integrableOn ?_).trans ?_
    · refine ae_restrict_of_forall_mem measurableSet_closedBall fun y hy => ?_
      rw [norm_smul]
      refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _)
      · have e3 := Real.log_le_log hc (show c ≤ ‖z - y‖ ^ 2 + c by simp)
        rw [Real.log_pow, Real.log_inv] at e3
        push_cast at e3
        have e4 := Real.log_nonneg (show 1 ≤ 4 * R ^ 2 + 1 by nlinarith)
        linarith
      · have e3 : ‖z - y‖ ≤ 2 * R := by
          linarith [norm_sub_le z y, mem_closedBall_zero_iff.1 (hsR hz),
            mem_closedBall_zero_iff.1 hy]
        have e4 : c ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hM)
        have e5 := Real.log_le_log (hpos (z - y)) (show ‖z - y‖ ^ 2 + c ≤ 4 * R ^ 2 + 1 by
          nlinarith [norm_nonneg (z - y)])
        linarith [Real.log_nonneg hM]
    · rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right ((setIntegral_le_integral e1 (ae_of_all _ fun y =>
        abs_nonneg _)).trans hB) e2
  have h3 : |h x - (2 * Real.pi)⁻¹ * L x - (h y - (2 * Real.pi)⁻¹ * L y)| ≤ C₀ * ‖x - y‖ :=
    hs.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z hz =>
      (hh z hz).1.sub ((hL z).differentiableAt.const_mul _)) h1 hy hx
  have h4 : C₀ * ‖x - y‖ ≤ C₀ * (2 * R) := mul_le_mul_of_nonneg_left (by
    linarith [norm_sub_le x y, mem_closedBall_zero_iff.1 (hsR hx),
      mem_closedBall_zero_iff.1 (hsR hy)]) hC₀
  have h5 : (2 * Real.pi)⁻¹ ≤ 1 / 2 := by
    rw [mul_inv, one_div]
    exact mul_le_of_le_one_right (by positivity)
      (inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi]))
  have h6 (z : ℂ) (hz : z ∈ s) : |(2 * Real.pi)⁻¹ * L z| ≤
      1 / 2 * (B * (2 * Real.log M + Real.log (4 * R ^ 2 + 1))) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul h5 (h2 z hz) (abs_nonneg _) (by norm_num)
  have h7 := abs_le.1 (h3.trans h4)
  have h8 := abs_le.1 (h6 x hx)
  have h9 := abs_le.1 (h6 y hy)
  have hB0 : 0 ≤ B := (integral_nonneg fun z => abs_nonneg _).trans hB
  have hl := Real.log_nonneg hM
  have hl' := Real.log_nonneg (show 1 ≤ 4 * R ^ 2 + 1 by nlinarith)
  have h10 : 0 ≤ C₀ * (2 * R) * (B * (1 + Real.log M)) := by positivity
  have h11 : 0 ≤ B * (Real.log (4 * R ^ 2 + 1) * Real.log M) := by positivity
  have h12 : (C₀ * (2 * R) + (2 + Real.log (4 * R ^ 2 + 1))) * (1 + B * (1 + Real.log M)) =
      C₀ * (2 * R) + B * (2 * Real.log M + Real.log (4 * R ^ 2 + 1)) +
        (C₀ * (2 * R) * (B * (1 + Real.log M)) + 2 + Real.log (4 * R ^ 2 + 1) + 2 * B +
          B * (Real.log (4 * R ^ 2 + 1) * Real.log M)) := by ring
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith

end MeasurableRiemann
