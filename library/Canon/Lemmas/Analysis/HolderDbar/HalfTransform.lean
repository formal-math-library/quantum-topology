/-
The Cauchy transform of a Hölder continuous function, with real boundary values.
-/
import Canon.Lemmas.Analysis.HolderDbar.Curves

/-!
# The Cauchy transform on a half-plane

Let `H` be the plane or the closed upper half-plane.  The Cauchy transform `w` of the reflection of
a function `σ` of `H` solves `∂w/∂x + i ∂w/∂y = σ` on `H` and is real on the boundary of `H`.  If
`σ` is Hölder continuous of order one half, so are the derivatives of `w`, up to the boundary.

## Main results

* `HolderDbar.exists_taylor_transform_reflect`: the derivatives of `w`.
* `HolderDbar.norm_transform_reflect_le`: the size of `w`.
* `HolderDbar.star_transform_reflect`: `w` is real on the boundary.
* `HolderDbar.differentiableOn_tail`: `w` is holomorphic near infinity.
-/

open Bornology Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real

noncomputable section

namespace HolderDbar

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {H : Set ℂ} {σ : ℂ → F} {κ : ℝ}

omit [NormedSpace ℂ F] in
/-- The size of a Hölder continuous function that vanishes off the unit disc. -/
theorem norm_le_of_holder (hσ : ∀ ζ ζ', ‖σ ζ - σ ζ'‖ ≤ κ * √‖ζ - ζ'‖) (h0 : ∀ ζ, 1 ≤ ‖ζ‖ → σ ζ = 0)
    (ζ : ℂ) : ‖σ ζ‖ ≤ κ := by
  obtain ⟨u, hu, h1⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ 1 ≤ ‖ζ + u‖ := by
    rcases le_total 0 ζ.re with h | h
    · refine ⟨1, norm_one, le_trans ?_ (abs_re_le_norm _)⟩
      rw [add_re, one_re, abs_of_nonneg (by linarith)]
      linarith
    · refine ⟨-1, by simp, le_trans ?_ (abs_re_le_norm _)⟩
      rw [add_re, neg_re, one_re, abs_of_nonpos (by linarith)]
      linarith
  have h2 := hσ ζ (ζ + u)
  rwa [h0 _ h1, sub_zero, sub_add_cancel_left, norm_neg, hu, Real.sqrt_one, mul_one] at h2

omit [NormedSpace ℂ F] in
theorem continuous_of_holder (hσ : ∀ ζ ζ', ‖σ ζ - σ ζ'‖ ≤ κ * √‖ζ - ζ'‖) : Continuous σ := by
  refine continuous_iff_continuousAt.2 fun z => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => norm_nonneg _) (fun ζ => hσ ζ z) ?_
  exact Continuous.tendsto' (by fun_prop) _ _ (by simp)

variable [CompleteSpace F] [StarAddMonoid F] [NormedStarGroup F] [StarModule ℂ F]

variable (F) in
/-- **The derivatives of the Cauchy transform** at a point, with their error. -/
theorem exists_taylor_transform_reflect : ∃ C : ℝ, 0 < C ∧ ∀ {H : Set ℂ}, IsHalf H →
    ∀ {σ : ℂ → F} {κ : ℝ}, (∀ ζ ζ', ‖σ ζ - σ ζ'‖ ≤ κ * √‖ζ - ζ'‖) → (∀ ζ, 1 ≤ ‖ζ‖ → σ ζ = 0) →
    ∀ z₀ ∈ H, ∃ p : F, ‖p‖ ≤ C * κ ∧ ∀ z ∈ H,
      ‖transform (reflect H σ) z - transform (reflect H σ) z₀ -
        ((z - z₀).re • p + (z - z₀).im • (I • p - I • σ z₀))‖ ≤
          C * κ * (‖z - z₀‖ * √‖z - z₀‖) := by
  let η : ContDiffBump (0 : ℂ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  obtain ⟨K, hK⟩ := (η.contDiff.continuous_fderiv (n := 1) one_ne_zero
    ).bounded_above_of_compact_support (η.hasCompactSupport.fderiv ℝ)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hb0 := bound_nonneg (closedBall 0 2)
  have hc0 := constant_nonneg
  refine ⟨(4 + 8 * K) * (bound (closedBall 0 2) + constant) + 6, by positivity, ?_⟩
  intro H hH σ κ hσ h0 z₀ hz₀
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans (norm_le_of_holder hσ h0 0)
  have hσ0 (h : σ z₀ ≠ 0) : ‖z₀‖ < 1 := not_le.1 fun h1 => h (h0 z₀ h1)
  let w : ℂ → F := fun ζ => -((η (ζ - z₀) * ζ.im) • I • σ z₀)
  have hη0 {x : ℂ} (hx : 3 / 4 < ‖x‖) : η x = 0 ∧ fderiv ℝ η x = 0 := by
    have h1 : (η : ℂ → ℝ) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (eventually_gt_nhds hx)] with y hy
        using η.zero_of_le_dist (by
          rw [dist_zero_right]
          exact hy.le)
    exact ⟨h1.self_of_nhds, by rw [h1.fderiv_eq, fderiv_fun_const]; rfl⟩
  have hη1 {x : ℂ} (hx : ‖x‖ < 1 / 2) : η x = 1 ∧ fderiv ℝ η x = 0 := by
    have h1 : (η : ℂ → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy
        using η.one_of_mem_closedBall (ball_subset_closedBall hy)
    exact ⟨h1.self_of_nhds, by rw [h1.fderiv_eq, fderiv_fun_const]; rfl⟩
  have hwc : ContDiff ℝ 1 w := (((η.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    imCLM.contDiff).smul contDiff_const).neg
  have hws : HasCompactSupport w := by
    refine HasCompactSupport.intro (isCompact_closedBall z₀ 1) fun ζ hζ => ?_
    rw [mem_closedBall_iff_norm, not_le] at hζ
    simp only [w]
    rw [(hη0 (by linarith)).1, zero_mul, zero_smul, neg_zero]
  have hwr : ∀ z ∈ frontier H, star (w z) = w z := by
    intro z hz
    have h1 : z.im = 0 := by
      rcases hH with rfl | rfl
      · simp at hz
      · rw [frontier_setOfPred_le_im] at hz
        exact hz
    simp only [w]
    rw [h1, mul_zero, zero_smul, neg_zero, star_zero]
  have hd (ζ : ℂ) : dbar w ζ = η (ζ - z₀) • σ z₀ + ζ.im •
      (fderiv ℝ η (ζ - z₀) I • σ z₀ - fderiv ℝ η (ζ - z₀) 1 • I • σ z₀) := by
    have h1 : HasFDerivAt (fun ζ => η (ζ - z₀)) (fderiv ℝ η (ζ - z₀)) ζ := by
      have h2 := (η.contDiff.differentiable (n := 1) one_ne_zero (ζ - z₀)).hasFDerivAt.comp ζ
        ((hasFDerivAt_id ζ).sub_const z₀)
      simpa [Function.comp_def] using h2
    have h2 : HasFDerivAt w _ ζ := ((h1.mul imCLM.hasFDerivAt).smul_const (I • σ z₀)).neg
    have h3 (x : F) : I • I • x = -x := by rw [smul_smul, I_mul_I, neg_one_smul]
    rw [dbar, h2.fderiv]
    simp only [neg_apply, ContinuousLinearMap.smulRight_apply, add_apply, smul_apply, imCLM_apply,
      one_im, I_im, smul_eq_mul]
    rw [smul_neg, smul_comm I, h3]
    module
  have hdz {ζ : ℂ} (h : σ z₀ ≠ 0 → 3 / 4 < ‖ζ - z₀‖) : dbar w ζ = 0 := by
    rw [hd]
    by_cases h1 : σ z₀ = 0
    · simp [h1]
    · rw [(hη0 (h h1)).1, (hη0 (h h1)).2]
      simp
  have hdn : ∀ ζ ∈ H, ‖σ ζ - dbar w ζ‖ ≤ (4 + 8 * K) * κ * √‖ζ - z₀‖ := by
    intro ζ _
    by_cases h1 : ‖ζ - z₀‖ < 1 / 2
    · rw [hd, (hη1 h1).1, (hη1 h1).2, one_smul, _root_.zero_apply, zero_smul, _root_.zero_apply,
        zero_smul, sub_zero, smul_zero, add_zero]
      refine (hσ ζ z₀).trans ?_
      have h2 : 0 ≤ (3 + 8 * K) * κ * √‖ζ - z₀‖ := by positivity
      linarith
    · have h2 : 1 / 2 ≤ √‖ζ - z₀‖ := Real.le_sqrt_of_sq_le (by linarith)
      have h3 : ‖dbar w ζ‖ ≤ (1 + 4 * K) * κ := by
        by_cases h3 : σ z₀ ≠ 0 → 3 / 4 < ‖ζ - z₀‖
        · rw [hdz h3, norm_zero]
          positivity
        obtain ⟨h4, h5⟩ := Classical.not_imp.1 h3
        have h6 : |ζ.im| ≤ 2 := by
          linarith [abs_im_le_norm ζ, norm_le_norm_sub_add ζ z₀, hσ0 h4]
        have h7 : ‖σ z₀‖ ≤ κ := norm_le_of_holder hσ h0 z₀
        have h8 (x : ℂ) (hx : ‖x‖ = 1) : ‖fderiv ℝ η (ζ - z₀) x‖ ≤ K := by
          simpa [hx] using (fderiv ℝ η (ζ - z₀)).le_of_opNorm_le (hK _) x
        have h9 : ‖fderiv ℝ η (ζ - z₀) I • σ z₀ - fderiv ℝ η (ζ - z₀) 1 • I • σ z₀‖ ≤
            K * κ + K * κ := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul]
            exact mul_le_mul (h8 I norm_I) h7 (norm_nonneg _) hK0
          · rw [norm_smul, norm_smul, norm_I, one_mul]
            exact mul_le_mul (h8 1 norm_one) h7 (norm_nonneg _) hK0
        rw [hd]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg η.nonneg, Real.norm_eq_abs]
        have h10 := mul_le_mul (η.le_one (x := ζ - z₀)) h7 (norm_nonneg _) zero_le_one
        have h11 := mul_le_mul h6 h9 (norm_nonneg _) zero_le_two
        linarith
      have h4 := norm_sub_le (σ ζ) (dbar w ζ)
      have h5 := norm_le_of_holder hσ h0 ζ
      have h6 : (2 + 4 * K) * κ * 1 ≤ (2 + 4 * K) * κ * (2 * √‖ζ - z₀‖) := by
        gcongr
        linarith
      linarith
  have hd2 (ζ : ℂ) (hζ : 2 < ‖ζ‖) : σ ζ - dbar w ζ = 0 := by
    rw [h0 ζ (by linarith), hdz fun h => by linarith [norm_le_norm_sub_add ζ z₀, hσ0 h], sub_zero]
  have hσc : Continuous σ := continuous_of_holder hσ
  have hwd := continuous_dbar hwc
  obtain ⟨p, hp, hpT⟩ := exists_taylor (σ := reflect H fun ζ => σ ζ - dbar w ζ) (z₀ := z₀)
    (S := closedBall 0 2) (aestronglyMeasurable_reflect hH (hσc.sub hwd).aestronglyMeasurable)
    (hH.norm_reflect_le hz₀ (by positivity) hdn) (by positivity) isBounded_closedBall
    measurableSet_closedBall fun ζ hζ => by
      rw [mem_closedBall_zero_iff, not_le] at hζ
      by_cases h : ζ ∈ H
      · rw [reflect_of_mem h, hd2 ζ hζ]
      · rw [reflect_of_notMem h, hd2 _ (by rwa [norm_conj]), star_zero]
  have hsum : ∀ z ∈ H, transform (reflect H σ) z =
      transform (reflect H fun ζ => σ ζ - dbar w ζ) z + w z := by
    intro z hz
    obtain ⟨M, hM⟩ := hwd.bounded_above_of_compact_support (hasCompactSupport_dbar hws)
    obtain ⟨R, -, hR⟩ := (hasCompactSupport_dbar hws).exists_pos_le_norm
    rw [hH.transform_reflect_sub hσc (norm_le_of_holder hσ h0) h0 hwd hM hR,
      transform_reflect_dbar hH hwc hws hwr hz, sub_add_cancel]
  refine ⟨p, hp.trans ?_, fun z hz => ?_⟩
  · have h1 : 0 ≤ κ * ((4 + 8 * K) * constant + 6) := by positivity
    linarith
  · have h1 : transform (reflect H σ) z - transform (reflect H σ) z₀ -
        ((z - z₀).re • p + (z - z₀).im • (I • p - I • σ z₀)) =
        (transform (reflect H fun ζ => σ ζ - dbar w ζ) z -
          transform (reflect H fun ζ => σ ζ - dbar w ζ) z₀ - (z - z₀) • p) +
          ((1 - η (z - z₀)) * z.im) • I • σ z₀ := by
      have h2 : (z - z₀) • p = (z - z₀).re • p + (z - z₀).im • I • p := by
        conv_lhs => rw [← re_add_im (z - z₀)]
        rw [add_smul, mul_smul, coe_smul, coe_smul]
      have h3 : η (z₀ - z₀) = 1 := (hη1 (by simp)).1
      rw [hsum z hz, hsum z₀ hz₀, h2]
      simp only [w]
      rw [h3, sub_im]
      module
    have h2 : ‖((1 - η (z - z₀)) * z.im) • I • σ z₀‖ ≤ 6 * κ * (‖z - z₀‖ * √‖z - z₀‖) := by
      by_cases h3 : ‖z - z₀‖ < 1 / 2 ∨ σ z₀ = 0
      · have h4 : ((1 - η (z - z₀)) * z.im) • I • σ z₀ = 0 := by
          rcases h3 with h3 | h3
          · rw [(hη1 h3).1, sub_self, zero_mul, zero_smul]
          · rw [h3, smul_zero, smul_zero]
        rw [h4, norm_zero]
        positivity
      rw [not_or, not_lt] at h3
      have h4 : |1 - η (z - z₀)| ≤ 1 := abs_le.2
        ⟨by linarith [η.le_one (x := z - z₀)], by linarith [η.nonneg (x := z - z₀)]⟩
      have h5 : |z.im| ≤ 3 * ‖z - z₀‖ := by
        linarith [abs_im_le_norm z, norm_le_norm_sub_add z z₀, hσ0 h3.2]
      have h6 : 1 ≤ 2 * √‖z - z₀‖ := by
        have h7 : 1 / 2 ≤ √‖z - z₀‖ := Real.le_sqrt_of_sq_le (by linarith)
        linarith
      rw [norm_smul, norm_smul, norm_I, one_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |1 - η (z - z₀)| * |z.im| * ‖σ z₀‖ ≤ 1 * (3 * ‖z - z₀‖) * κ := by
            gcongr
            exact norm_le_of_holder hσ h0 z₀
        _ ≤ 1 * (3 * ‖z - z₀‖) * κ * (2 * √‖z - z₀‖) :=
            le_mul_of_one_le_right (by positivity) h6
        _ = 6 * κ * (‖z - z₀‖ * √‖z - z₀‖) := by ring
    rw [h1]
    refine (norm_add_le _ _).trans ((add_le_add (hpT z) h2).trans ?_)
    have h3 : 0 ≤ κ * ((4 + 8 * K) * bound (closedBall 0 2)) * (‖z - z₀‖ * √‖z - z₀‖) := by
      positivity
    linarith

/-- The size of the Cauchy transforms of functions on the unit disc. -/
def size : ℝ :=
  (∫ ζ in closedBall 0 1, ‖CauchyTransform.kernel ζ‖) + volume.real (closedBall (0 : ℂ) 1)

theorem size_nonneg : 0 ≤ size :=
  add_nonneg (integral_nonneg fun _ => norm_nonneg _) measureReal_nonneg

omit [CompleteSpace F] [StarModule ℂ F] in
/-- **The size of the Cauchy transform.** -/
theorem norm_transform_reflect_le {M : ℝ} (hM : ∀ ζ, ‖σ ζ‖ ≤ M) (h0 : ∀ ζ, 1 ≤ ‖ζ‖ → σ ζ = 0)
    (z : ℂ) : ‖transform (reflect H σ) z‖ ≤ M * size := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hr (ζ : ℂ) : ‖reflect H σ ζ‖ ≤ M ∧ (1 ≤ ‖ζ‖ → reflect H σ ζ = 0) := by
    by_cases h : ζ ∈ H
    · rw [reflect_of_mem h]
      exact ⟨hM ζ, h0 ζ⟩
    · rw [reflect_of_notMem h, norm_star]
      exact ⟨hM _, fun h1 => by rw [h0 _ (by rwa [norm_conj]), star_zero]⟩
  have h1 : IntegrableOn (fun ζ => ‖CauchyTransform.kernel ζ‖) (closedBall 0 1) :=
    (CauchyTransform.locallyIntegrable_kernel.integrableOn_isCompact
      (isCompact_closedBall _ _)).norm
  have h2 := Measure.measurePreserving_sub_left (volume : Measure ℂ) z
  have h3 : MeasurableEmbedding fun ζ : ℂ => z - ζ := (Homeomorph.subLeft z).measurableEmbedding
  have h4 : IntegrableOn (fun ζ => ‖CauchyTransform.kernel (z - ζ)‖)
      ((fun ζ => z - ζ) ⁻¹' closedBall 0 1) := (h2.integrableOn_comp_preimage h3).2 h1
  have h5 := h2.setIntegral_preimage_emb h3 (fun ζ => ‖CauchyTransform.kernel ζ‖) (closedBall 0 1)
  have hm : MeasurableSet ((fun ζ => z - ζ) ⁻¹' closedBall 0 1) :=
    measurableSet_closedBall.preimage (by fun_prop)
  have h6 : Integrable fun ζ => M * (((fun ζ => z - ζ) ⁻¹' closedBall 0 1).indicator
      (fun ζ => ‖CauchyTransform.kernel (z - ζ)‖) ζ +
        (closedBall 0 1).indicator (fun _ => (1 : ℝ)) ζ) :=
    ((h4.integrable_indicator hm).add ((integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const isBounded_closedBall.measure_lt_top.ne))).const_mul M
  refine (norm_integral_le_of_norm_le h6 (Eventually.of_forall fun ζ => ?_)).trans (le_of_eq ?_)
  · rw [norm_smul, mul_comm]
    by_cases h : 1 ≤ ‖ζ‖
    · rw [(hr ζ).2 h, norm_zero, zero_mul]
      exact mul_nonneg hM0 (add_nonneg (indicator_nonneg (fun _ _ => norm_nonneg _) _)
        (indicator_nonneg (fun _ _ => zero_le_one) _))
    rw [indicator_of_mem (s := closedBall (0 : ℂ) 1) (mem_closedBall_zero_iff.2 (not_le.1 h).le)]
    refine mul_le_mul (hr ζ).1 ?_ (norm_nonneg _) hM0
    by_cases h7 : ζ ∈ (fun ζ => z - ζ) ⁻¹' closedBall 0 1
    · rw [indicator_of_mem h7]
      linarith
    · rw [indicator_of_notMem h7, zero_add, CauchyTransform.norm_kernel]
      rw [mem_preimage, mem_closedBall_zero_iff, not_le] at h7
      exact mul_le_one₀ (inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])) (by positivity)
        (inv_le_one_of_one_le₀ h7.le)
  · rw [integral_const_mul, integral_add (h4.integrable_indicator hm)
      ((integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const isBounded_closedBall.measure_lt_top.ne)), integral_indicator hm,
      integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one, size]
    exact congrArg (fun x => M * (x + _)) h5

variable (F) in
/-- **The Hölder estimate of the Cauchy transform**, up to the boundary of `H`. -/
theorem exists_bounds_transform_reflect : ∃ C : ℝ, 1 ≤ C ∧ ∀ {H : Set ℂ}, IsHalf H →
    ∀ {σ : ℂ → F} {κ : ℝ}, (∀ ζ ζ', ‖σ ζ - σ ζ'‖ ≤ κ * √‖ζ - ζ'‖) → (∀ ζ, 1 ≤ ‖ζ‖ → σ ζ = 0) →
    ∀ {h p : ℂ → F}, h = transform (reflect H σ) → (p = fun z => fderivWithin ℝ h H z 1) →
    ∀ z ∈ H, ‖h z‖ ≤ C * κ ∧ ‖p z‖ ≤ C * κ ∧
      HasFDerivWithinAt h (reCLM.smulRight (p z) + imCLM.smulRight (I • p z - I • σ z)) H z ∧
      ∀ y ∈ H, ‖h y - h z - ((y - z).re • p z + (y - z).im • (I • p z - I • σ z))‖ ≤
          C * κ * (‖y - z‖ * √‖y - z‖) ∧
        ‖h y - h z‖ ≤ C * κ * ‖y - z‖ ∧ ‖p y - p z‖ ≤ C * κ * √‖y - z‖ := by
  obtain ⟨C, hC, hT⟩ := exists_taylor_transform_reflect F
  have hs := size_nonneg
  refine ⟨5 * C + 2 * size + 1, by linarith, ?_⟩
  intro H hH σ κ hσ h0 h p hh hp z hz
  have hκ : 0 ≤ κ := (norm_nonneg _).trans (norm_le_of_holder hσ h0 0)
  have key {z : ℂ} (hz : z ∈ H) : ‖p z‖ ≤ C * κ ∧
      HasFDerivWithinAt h (reCLM.smulRight (p z) + imCLM.smulRight (I • p z - I • σ z)) H z ∧
      ∀ y ∈ H, ‖h y - h z - ((y - z).re • p z + (y - z).im • (I • p z - I • σ z))‖ ≤
          C * κ * (‖y - z‖ * √‖y - z‖) := by
    obtain ⟨q, hq, hqT⟩ := hT hH hσ h0 z hz
    rw [← hh] at hqT
    have h1 := hasFDerivWithinAt_of_taylor one_pos fun y hy _ => hqT y hy
    have h2 : p z = q := by
      simp only [hp]
      rw [h1.fderivWithin (hH.uniqueDiffOn z hz)]
      simp
    rw [h2]
    exact ⟨hq, h1, hqT⟩
  have hCκ : C * κ ≤ (5 * C + 2 * size + 1) * κ := by
    have : 0 ≤ (4 * C + 2 * size + 1) * κ := by positivity
    linarith
  have hn (z : ℂ) : ‖h z‖ ≤ κ * size := by
    rw [hh]
    exact norm_transform_reflect_le (norm_le_of_holder hσ h0) h0 z
  obtain ⟨h1, h2, h3⟩ := key hz
  refine ⟨(hn z).trans ?_, h1.trans hCκ, h2, fun y hy => ⟨(h3 y hy).trans (by gcongr), ?_, ?_⟩⟩
  · have : 0 ≤ κ * (5 * C + size + 1) := by positivity
    linarith
  · rcases le_total ‖y - z‖ 1 with hd | hd
    · have h4 := norm_le_norm_add_norm_sub' (h y - h z)
        ((y - z).re • p z + (y - z).im • (I • p z - I • σ z))
      have h5 : ‖(y - z).re • p z + (y - z).im • (I • p z - I • σ z)‖ ≤
          ‖y - z‖ * (C * κ) + ‖y - z‖ * (C * κ + κ) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
        · exact mul_le_mul (abs_re_le_norm _) h1 (norm_nonneg _) (norm_nonneg _)
        · refine mul_le_mul (abs_im_le_norm _) ?_ (norm_nonneg _) (norm_nonneg _)
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, norm_smul, norm_I, one_mul, one_mul]
          exact add_le_add h1 (norm_le_of_holder hσ h0 z)
      have h6 : C * κ * (‖y - z‖ * √‖y - z‖) ≤ C * κ * (‖y - z‖ * 1) := by
        gcongr
        exact Real.sqrt_le_one.2 hd
      have h7 : 0 ≤ (2 * C + 2 * size) * κ * ‖y - z‖ := by positivity
      linarith [h3 y hy]
    · have h4 : 2 * (κ * size) * 1 ≤ 2 * (κ * size) * ‖y - z‖ := by gcongr
      have h5 : 0 ≤ (5 * C + 1) * κ * ‖y - z‖ := by positivity
      linarith [norm_sub_le (h y) (h z), hn y, hn z]
  · rcases eq_or_ne y z with rfl | hne
    · simp
    refine (hH.norm_sub_le_of_taylor hy hne (fun x hx _ => (key hy).2.2 x hx)
      fun x hx _ => h3 x hx).trans ?_
    have : 0 ≤ (2 * size + 1) * κ * √‖y - z‖ := by positivity
    linarith

omit [CompleteSpace F] in
/-- Integrals of reflected functions are real. -/
theorem star_integral_reflect (σ : ℂ → F) {k : ℂ → ℂ} (hk : ∀ ζ, k (conj ζ) = conj (k ζ)) :
    star (∫ ζ, k ζ • reflect {z | 0 ≤ z.im} σ ζ) = ∫ ζ, k ζ • reflect {z | 0 ≤ z.im} σ ζ := by
  have h1 : volume {ζ : ℂ | ζ.im = 0} = 0 := by
    refine (congrArg volume ?_).trans (Measure.addHaar_submodule volume
      (LinearMap.ker imCLM.toLinearMap) fun h => ?_)
    · ext ζ
      simp
    · have h2 : (I : ℂ) ∈ LinearMap.ker imCLM.toLinearMap := h ▸ Submodule.mem_top
      simp at h2
  have h2 := ((starL' ℝ : F ≃L[ℝ] F).integral_comp_comm
    (fun ζ => k ζ • reflect {z | 0 ≤ z.im} σ ζ) (μ := volume)).symm
  refine h2.trans ?_
  rw [← (LinearIsometryEquiv.measurePreserving conjLIE).integral_comp
    conjLIE.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with ζ hζ
  show star (k (conj ζ) • reflect {z | 0 ≤ z.im} σ (conj ζ)) = _
  rw [hk, star_smul, Complex.star_def, conj_conj]
  congr 1
  rcases lt_or_gt_of_ne hζ with h3 | h3
  · rw [reflect_of_mem (show conj ζ ∈ {z : ℂ | 0 ≤ z.im} by simpa using h3.le),
      reflect_of_notMem (show ζ ∉ {z : ℂ | 0 ≤ z.im} from not_le.2 h3)]
  · rw [reflect_of_notMem (show conj ζ ∉ {z : ℂ | 0 ≤ z.im} by simpa using h3),
      reflect_of_mem (show ζ ∈ {z : ℂ | 0 ≤ z.im} from h3.le), star_star, conj_conj]

omit [CompleteSpace F] in
/-- **The Cauchy transform is real on the boundary.** -/
theorem star_transform_reflect (hH : IsHalf H) (σ : ℂ → F) {z : ℂ} (hz : z ∈ frontier H) :
    star (transform (reflect H σ) z) = transform (reflect H σ) z := by
  rcases hH with rfl | rfl
  · simp at hz
  rw [frontier_setOfPred_le_im] at hz
  have h1 : conj z = z := conj_eq_iff_im.2 hz
  refine star_integral_reflect σ fun ζ => ?_
  rw [CauchyTransform.kernel, CauchyTransform.kernel, map_inv₀, map_mul, map_sub, h1, conj_ofReal]

omit [CompleteSpace F] [StarAddMonoid F] [NormedStarGroup F] [StarModule ℂ F] in
/-- The Cauchy transform near infinity, as a function of the inverse. -/
def tail (σ : ℂ → F) (w : ℂ) : F :=
  ∫ ζ, ((2 * π : ℝ) * (1 - w * ζ))⁻¹ • σ ζ

omit [CompleteSpace F] in
theorem star_tail_reflect (σ : ℂ → F) (x : ℝ) :
    star (tail (reflect {z | 0 ≤ z.im} σ) x) = tail (reflect {z | 0 ≤ z.im} σ) x := by
  refine star_integral_reflect σ fun ζ => ?_
  rw [map_inv₀, map_mul, map_sub, map_mul, map_one, conj_ofReal, conj_ofReal]

omit [CompleteSpace F] [StarAddMonoid F] [NormedStarGroup F] [StarModule ℂ F] in
theorem transform_eq_tail (σ : ℂ → F) {z : ℂ} (hz : z ≠ 0) : transform σ z = z⁻¹ • tail σ z⁻¹ := by
  rw [tail, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  simp only [smul_smul]
  congr 1
  rw [CauchyTransform.kernel, ← mul_inv]
  congr 1
  field_simp

omit [CompleteSpace F] [StarAddMonoid F] [NormedStarGroup F] [StarModule ℂ F] in
/-- **The Cauchy transform is holomorphic near infinity.** -/
theorem differentiableOn_tail (hσ : AEStronglyMeasurable σ) {M r : ℝ} (hM : ∀ ζ, ‖σ ζ‖ ≤ M)
    (hr : 0 < r) (h0 : ∀ ζ, r ≤ ‖ζ‖ → σ ζ = 0) : DifferentiableOn ℂ (tail σ) (ball 0 r⁻¹) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  intro w₀ hw₀
  obtain ⟨q, hwq, hqr⟩ := exists_between (mem_ball_zero_iff.1 hw₀)
  rw [← one_div, lt_div_iff₀ hr] at hqr
  have hq0 : 0 < q := (norm_nonneg _).trans_lt hwq
  have hδ : 0 < 1 - q * r := sub_pos.2 hqr
  have hb {w ζ : ℂ} (hw : w ∈ ball 0 q) (hζ : ‖ζ‖ < r) : 1 - q * r ≤ ‖1 - w * ζ‖ := by
    have h1 := norm_sub_norm_le 1 (w * ζ)
    rw [norm_one, norm_mul] at h1
    have h2 : ‖w‖ * ‖ζ‖ ≤ q * r := by
      gcongr
      exact (mem_ball_zero_iff.1 hw).le
    linarith
  have hπ : ‖((2 * π : ℝ) : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have hk {w ζ : ℂ} (hw : w ∈ ball 0 q) (hζ : ‖ζ‖ < r) (n : ℕ) :
      ‖((2 * π : ℝ) * (1 - w * ζ) ^ n)⁻¹‖ ≤ ((1 - q * r) ^ n)⁻¹ := by
    rw [mul_inv, norm_mul, norm_inv (_ ^ n), norm_pow, ← one_mul ((1 - q * r) ^ n)⁻¹]
    exact mul_le_mul hπ (inv_anti₀ (by positivity) (by gcongr; exact hb hw hζ)) (by positivity)
      zero_le_one
  have hi (C : ℝ) : Integrable ((ball (0 : ℂ) r).indicator fun _ => C) :=
    (integrable_indicator_iff measurableSet_ball).2
      (integrableOn_const isBounded_ball.measure_lt_top.ne)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := ball 0 q)
    (F := fun w ζ => ((2 * π : ℝ) * (1 - w * ζ))⁻¹ • σ ζ)
    (F' := fun w ζ => (ζ * ((2 * π : ℝ) * (1 - w * ζ) ^ 2)⁻¹) • σ ζ)
    (bound := (ball (0 : ℂ) r).indicator fun _ => r * ((1 - q * r) ^ 2)⁻¹ * M)
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hwq)) (Eventually.of_forall fun w =>
      (Measurable.aestronglyMeasurable (by fun_prop)).smul hσ)
    ((hi ((1 - q * r)⁻¹ * M)).mono' ((Measurable.aestronglyMeasurable (by fun_prop)).smul hσ)
      (Eventually.of_forall fun ζ => ?_)) ((Measurable.aestronglyMeasurable (by fun_prop)).smul hσ)
    (Eventually.of_forall fun ζ w hw => ?_) (hi _) (Eventually.of_forall fun ζ w hw => ?_)
    ).2.differentiableAt.differentiableWithinAt
  · by_cases hζ : ‖ζ‖ < r
    · rw [indicator_of_mem (mem_ball_zero_iff.2 hζ), norm_smul]
      have h1 := hk (mem_ball_zero_iff.2 hwq) hζ 1
      rw [pow_one, pow_one] at h1
      exact mul_le_mul h1 (hM ζ) (norm_nonneg _) (by positivity)
    · rw [indicator_of_notMem (by simpa using hζ), h0 ζ (not_lt.1 hζ), smul_zero, norm_zero]
  · by_cases hζ : ‖ζ‖ < r
    · rw [indicator_of_mem (mem_ball_zero_iff.2 hζ), norm_smul, norm_mul]
      exact mul_le_mul (mul_le_mul hζ.le (hk hw hζ 2) (norm_nonneg _) hr.le) (hM ζ) (norm_nonneg _)
        (by positivity)
    · rw [indicator_of_notMem (by simpa using hζ), h0 ζ (not_lt.1 hζ), smul_zero, norm_zero]
  · by_cases hζ : ‖ζ‖ < r
    · have h1 : 1 - w * ζ ≠ 0 := norm_pos_iff.1 (hδ.trans_le (hb hw hζ))
      have hπ' : ((2 * π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
      have h2 := ((((hasDerivAt_id w).mul_const ζ).const_sub 1).const_mul ((2 * π : ℝ) : ℂ)).inv
        (mul_ne_zero hπ' h1)
      refine (h2.smul_const (σ ζ)).congr_deriv ?_
      congr 1
      simp only [id]
      field_simp
    · simp only [h0 ζ (not_lt.1 hζ), smul_zero]
      exact hasDerivAt_const w 0

end HolderDbar
