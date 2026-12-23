/-
The oscillation of functions with a bounded derivative by the conjugate variable.
-/
import Canon.Lemmas.Analysis.HolderDbar.Representation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The oscillation of functions with a bounded derivative by `z̄`

A function `u` on a disc of radius `R` with `|∂u/∂x + i ∂u/∂y| ≤ C` and `|u| ≤ M` changes by at most
a multiple of `C R + M |h| / R` from the centre to the point at `h`: it is the sum of the Cauchy
transform of its derivative, which is small, and a holomorphic function.

## Main result

* `HolderDbar.exists_norm_sub_le`
-/

open CauchyTransform Complex Filter MeasureTheory Metric Set

noncomputable section

namespace HolderDbar

/-- The bound on the disc of radius one. -/
theorem exists_norm_sub_le_unit : ∃ A : ℝ, 0 ≤ A ∧ ∀ (v : ℂ → ℂ) (C M : ℝ),
    ContDiffOn ℝ 1 v (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, ‖dbar v z‖ ≤ C ∧ ‖v z‖ ≤ M) →
    ∀ h : ℂ, ‖h‖ ≤ 1 / 4 → ‖v h - v 0‖ ≤ A * (C + M * ‖h‖) := by
  let χ : ContDiffBump (0 : ℂ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  have hχ : ContDiff ℝ 1 χ := χ.contDiff
  have hχd : Continuous fun z => fderiv ℝ χ z := hχ.continuous_fderiv one_ne_zero
  obtain ⟨B, hB⟩ := (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous hχd
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set k : ℂ → ℝ := (ball (0 : ℂ) 2).indicator fun ζ => ‖kernel ζ‖ with hk
  have hki : Integrable k := (integrable_indicator_iff measurableSet_ball).2
    ((locallyIntegrable_kernel.integrableOn_isCompact
      (isCompact_closedBall 0 2)).mono_set ball_subset_closedBall).norm
  have hk0 : ∀ z, 0 ≤ k z := fun z => indicator_nonneg (fun _ _ => norm_nonneg _) z
  set a : ℂ → ℝ := (ball (0 : ℂ) 1).indicator fun _ => 1 with ha
  have hai : Integrable a := (integrable_indicator_iff measurableSet_ball).2
    (integrableOn_const measure_ball_lt_top.ne)
  have ha0 : ∀ z, 0 ≤ a z := fun z => indicator_nonneg (fun _ _ => zero_le_one) z
  have hK : 0 ≤ ∫ ζ, k ζ := integral_nonneg hk0
  have hA : 0 ≤ ∫ ζ, a ζ := integral_nonneg ha0
  refine ⟨2 * (∫ ζ, k ζ) + 4 * B * ∫ ζ, a ζ, by positivity, fun v C M hv hb h hh => ?_⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hb 0 (mem_ball_self one_pos)).1
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hb 0 (mem_ball_self one_pos)).2
  -- the function is cut off
  set w : ℂ → ℂ := fun z => (χ z : ℂ) * v z with hw
  have hout : ∀ z ∉ ball (0 : ℂ) 1, w =ᶠ[nhds z] 0 := fun z hz => by
    have : z ∉ tsupport χ := by
      rw [χ.tsupport_eq]
      intro h
      exact hz (closedBall_subset_ball (by norm_num [χ]) h)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 this] with x hx
    simp [hw, hx]
  have hwc : ContDiff ℝ 1 w := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · exact (ofRealCLM.contDiff.comp hχ).contDiffAt.mul (hv.contDiffAt (isOpen_ball.mem_nhds hz))
    · exact contDiffAt_const.congr_of_eventuallyEq (hout z hz)
  have hws : HasCompactSupport w :=
    (χ.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero).mul_right
  have hone : ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → w z = v z := fun z hz => by
    rw [hw]
    simp only
    rw [χ.one_of_mem_closedBall (by simpa [χ] using hz.trans (by norm_num)), ofReal_one, one_mul]
  -- its derivative
  have hdw : ∀ ζ ∈ ball (0 : ℂ) 1, dbar w ζ = χ ζ * dbar v ζ +
      ((fderiv ℝ χ ζ 1 : ℝ) + I * (fderiv ℝ χ ζ I : ℝ)) * v ζ := fun ζ hζ => by
    have h1 : HasFDerivAt w _ ζ :=
      (ofRealCLM.hasFDerivAt.comp ζ (hχ.differentiable one_ne_zero ζ).hasFDerivAt).mul
      ((hv.contDiffAt (isOpen_ball.mem_nhds hζ)).differentiableAt one_ne_zero).hasFDerivAt
    rw [dbar, h1.fderiv]
    simp [dbar]
    ring
  have hdw0 : ∀ ζ ∉ ball (0 : ℂ) 1, dbar w ζ = 0 := fun ζ hζ => by
    rw [dbar, (hout ζ hζ).fderiv_eq]
    simp
  have hrep := fun z => transform_dbar hwc hws z
  have hint := fun z => integrable_kernel_dbar hwc hws z
  rw [← hone h hh, ← hone 0 (by simp), ← hrep h, ← hrep 0, transform, transform,
    ← integral_sub (hint h) (hint 0)]
  have hbound : ∀ ζ, ‖kernel (h - ζ) • dbar w ζ - kernel (0 - ζ) • dbar w ζ‖ ≤
      C * (k (h - ζ) + k (0 - ζ)) + 4 * B * M * ‖h‖ * a ζ := fun ζ => by
    by_cases hζ : ζ ∈ ball (0 : ℂ) 1
    · have hζ1 : ‖ζ‖ < 1 := by simpa using hζ
      have e1 : k (h - ζ) = ‖kernel (h - ζ)‖ := indicator_of_mem (by
        rw [mem_ball_zero_iff]
        linarith [norm_sub_le h ζ]) _
      have e2 : k (0 - ζ) = ‖kernel (0 - ζ)‖ := indicator_of_mem (by
        rw [mem_ball_zero_iff, zero_sub, norm_neg]
        linarith) _
      have e3 : a ζ = 1 := indicator_of_mem hζ _
      obtain ⟨hb1, hb2⟩ := hb ζ hζ
      set d : ℂ := (fderiv ℝ χ ζ 1 : ℝ) + I * (fderiv ℝ χ ζ I : ℝ) with hd
      have h1 : ‖(kernel (h - ζ) - kernel (0 - ζ)) * (χ ζ * dbar v ζ)‖ ≤
          C * (‖kernel (h - ζ)‖ + ‖kernel (0 - ζ)‖) := by
        rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg χ.nonneg, mul_comm C]
        refine mul_le_mul (norm_sub_le _ _) ?_ (mul_nonneg χ.nonneg (norm_nonneg _)) (by positivity)
        exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans hb1
      have h2 : ‖(kernel (h - ζ) - kernel (0 - ζ)) * (d * v ζ)‖ ≤ 4 * B * M * ‖h‖ := by
        by_cases hζ2 : ‖ζ‖ < 1 / 2
        · have : fderiv ℝ χ ζ = 0 := by
            have h0 : χ =ᶠ[nhds ζ] fun _ => 1 := χ.eventuallyEq_one_of_mem_ball (by
              simpa [χ] using hζ2)
            rw [h0.fderiv_eq, fderiv_const_apply]
          rw [hd, this]
          simp only [zero_apply, ofReal_zero, mul_zero, add_zero, zero_mul,
            norm_zero]
          positivity
        · have hd' : ‖d‖ ≤ 2 * B := by
            have h3 := (fderiv ℝ χ ζ).le_of_opNorm_le (hB ζ) 1
            have h4 := (fderiv ℝ χ ζ).le_of_opNorm_le (hB ζ) I
            rw [norm_one, mul_one] at h3
            rw [norm_I, mul_one] at h4
            calc ‖d‖ ≤ _ := norm_add_le _ _
              _ ≤ 2 * B := by
                rw [norm_mul, norm_I, one_mul, norm_real, norm_real]
                linarith
          have hζ0 : ζ ≠ 0 := fun e => hζ2 (by rw [e]; norm_num)
          have hhζ : 1 / 4 ≤ ‖h - ζ‖ := by
            have := norm_sub_norm_le ζ h
            rw [norm_sub_rev] at this
            linarith [not_lt.1 hζ2]
          have hhζ0 : h - ζ ≠ 0 := norm_pos_iff.1 (by linarith)
          have h3 : ‖kernel (h - ζ) - kernel (0 - ζ)‖ ≤ 2 * ‖h‖ := by
            have e : kernel (h - ζ) - kernel (0 - ζ) =
                ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (h / ((h - ζ) * ζ)) := by
              rw [kernel, kernel, mul_inv, mul_inv, zero_sub]
              field_simp
              ring
            rw [e, norm_mul, norm_div, norm_mul, norm_inv, norm_real,
              Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity),
              div_le_iff₀ (by positivity)]
            have h5 : 1 / 8 ≤ ‖h - ζ‖ * ‖ζ‖ := by
              nlinarith [not_lt.1 hζ2]
            have h6 := Real.two_le_pi
            have h7 := norm_nonneg h
            nlinarith [mul_le_mul h6 h5 (by norm_num) Real.pi_pos.le]
          rw [norm_mul, norm_mul]
          calc _ ≤ 2 * ‖h‖ * (2 * B * M) := by gcongr
            _ = _ := by ring
      rw [← sub_smul, smul_eq_mul, hdw ζ hζ, mul_add, e1, e2, e3, mul_one]
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    · rw [hdw0 ζ hζ, smul_zero, smul_zero, sub_zero, norm_zero]
      have := hk0 (h - ζ)
      have := hk0 (0 - ζ)
      have := ha0 ζ
      positivity
  have h1 : Integrable fun ζ => k (h - ζ) := hki.comp_sub_left h
  have h2 : Integrable fun ζ => k (0 - ζ) := hki.comp_sub_left 0
  have h3 : Integrable fun ζ => C * (k (h - ζ) + k (0 - ζ)) := (h1.add h2).const_mul C
  have h4 : Integrable fun ζ => 4 * B * M * ‖h‖ * a ζ := hai.const_mul _
  refine (norm_integral_le_of_norm_le (h3.add h4) (.of_forall hbound)).trans ?_
  rw [integral_add' h3 h4, integral_const_mul, integral_const_mul, integral_add h1 h2,
    integral_sub_left_eq_self k, integral_sub_left_eq_self k]
  have := norm_nonneg h
  nlinarith [mul_nonneg hK (mul_nonneg hM0 this), mul_nonneg (mul_nonneg hB0 hA) hC0]

/-- **The oscillation of a function with a bounded derivative by `z̄`** near the centre of a
disc. -/
theorem exists_norm_sub_le : ∃ A : ℝ, 0 ≤ A ∧ ∀ (u : ℂ → ℂ) (z₀ : ℂ) (R C M : ℝ), 0 < R →
    ContDiffOn ℝ 1 u (ball z₀ R) → (∀ z ∈ ball z₀ R, ‖dbar u z‖ ≤ C ∧ ‖u z‖ ≤ M) →
    ∀ h : ℂ, ‖h‖ ≤ R / 4 → ‖u (z₀ + h) - u z₀‖ ≤ A * (C * R + M * ‖h‖ / R) := by
  obtain ⟨A, hA, hunit⟩ := exists_norm_sub_le_unit
  refine ⟨A, hA, fun u z₀ R C M hR hu hb h hh => ?_⟩
  have hmem : ∀ z ∈ ball (0 : ℂ) 1, z₀ + R * z ∈ ball z₀ R := fun z hz => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hR.le]
    rw [mem_ball_zero_iff] at hz
    nlinarith
  have hd : ∀ z : ℂ,
      HasFDerivAt (fun z : ℂ => z₀ + R * z) ((R : ℂ) • ContinuousLinearMap.id ℝ ℂ) z :=
    fun z => ((hasFDerivAt_id z).const_mul (R : ℂ)).const_add z₀
  have h1 := hunit (fun z => u (z₀ + R * z)) (C * R) M
    (hu.comp (by fun_prop) hmem) (fun z hz => ⟨?_, (hb _ (hmem z hz)).2⟩) (h / R) ?_
  · have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
    simp only [mul_div_cancel₀ _ hR', mul_zero, add_zero, norm_div, norm_real,
      Real.norm_of_nonneg hR.le] at h1
    rwa [← mul_div_assoc] at h1
  · have h2 := ((hu.contDiffAt (isOpen_ball.mem_nhds (hmem z hz))).differentiableAt
      one_ne_zero).hasFDerivAt.comp z (hd z)
    have h3 : dbar (fun z => u (z₀ + R * z)) z = R * dbar u (z₀ + R * z) := by
      rw [Function.comp_def] at h2
      rw [dbar, h2.fderiv, dbar]
      have e1 : (R : ℂ) = R • (1 : ℂ) := by simp
      have e2 : (R : ℂ) * I = R • I := by simp
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, mul_one, e2]
      rw [e1, map_smul, map_smul]
      simp
      ring
    rw [h3, norm_mul, norm_real, Real.norm_of_nonneg hR.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb _ (hmem z hz)).1 hR.le
  · rw [norm_div, norm_real, Real.norm_of_nonneg hR.le, div_le_iff₀ hR]
    linarith

end HolderDbar
