/-
The Cauchy–Pompeiu formula for maps with real boundary values.
-/
import Canon.Lemmas.Analysis.HolderDbar.Transform
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The Cauchy–Pompeiu formula on a half-plane

A map `w` of the plane with compact support is the Cauchy transform of `∂w/∂x + i ∂w/∂y`.  If it is
real on the real line, its values on the closed upper half-plane `H` are determined by this
derivative on `H`: they are the Cauchy transform of the derivative on `H`, reflected at the line.

## Main definitions

* `HolderDbar.dbar`: the derivative `∂w/∂x + i ∂w/∂y`.
* `HolderDbar.IsHalf`: the set is the plane or the closed upper half-plane.
* `HolderDbar.reflect`: the reflection of a map of such a set.

## Main result

* `HolderDbar.transform_reflect_dbar`
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real

noncomputable section

namespace HolderDbar

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The derivative `∂w/∂x + i ∂w/∂y`. -/
def dbar (w : ℂ → F) (z : ℂ) : F :=
  fderiv ℝ w z 1 + I • fderiv ℝ w z I

variable {w : ℂ → F}

theorem continuous_dbar (hw : ContDiff ℝ 1 w) : Continuous (dbar w) := by
  have h := hw.continuous_fderiv one_ne_zero
  exact (h.clm_apply continuous_const).add ((h.clm_apply continuous_const).const_smul I)

theorem hasCompactSupport_dbar (hs : HasCompactSupport w) : HasCompactSupport (dbar w) :=
  (hs.fderiv ℝ).comp_left (g := fun T : ℂ →L[ℝ] F => T 1 + I • T I) (by simp)

theorem integrable_kernel_dbar (hw : ContDiff ℝ 1 w) (hs : HasCompactSupport w) (z : ℂ) :
    Integrable fun ζ => CauchyTransform.kernel (z - ζ) • dbar w ζ := by
  obtain ⟨M, hM⟩ := (continuous_dbar hw).bounded_above_of_compact_support
    (hasCompactSupport_dbar hs)
  obtain ⟨R, hR, hwR⟩ := (hasCompactSupport_dbar hs).exists_pos_le_norm
  exact integrable_kernel_smul (continuous_dbar hw).aestronglyMeasurable hM (c := 0)
    (by simpa using hwR) z

/-- **The Cauchy–Pompeiu formula.** -/
theorem transform_dbar [CompleteSpace F] (hw : ContDiff ℝ 1 w) (hs : HasCompactSupport w) (z : ℂ) :
    transform (dbar w) z = w z := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun ℓ => ?_
  have hd (ξ v : ℂ) : fderiv ℝ (fun ξ => ℓ (w (z + ξ))) ξ v = ℓ (fderiv ℝ w (z + ξ) v) := by
    have h1 : HasFDerivAt (fun ξ : ℂ => w (z + ξ)) (fderiv ℝ w (z + ξ)) ξ := by
      have h2 := (hw.differentiable one_ne_zero (z + ξ)).hasFDerivAt.comp ξ
        ((hasFDerivAt_id ξ).const_add z)
      simpa [Function.comp_def] using h2
    exact DFunLike.congr_fun ((ℓ.restrictScalars ℝ).hasFDerivAt.comp ξ h1).fderiv v
  have h1 := CauchyTransform.integral_dbar_mul_inv (φ := fun ξ => ℓ (w (z + ξ)))
    ((ℓ.restrictScalars ℝ).contDiff.comp (hw.comp (contDiff_const.add contDiff_id)))
    ((hs.comp_homeomorph (Homeomorph.addLeft z)).comp_left (map_zero ℓ))
  rw [add_zero] at h1
  have hπ : ((2 * π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have h2 : ℓ (w z) = -((2 * π : ℝ) : ℂ)⁻¹ *
      ∫ ξ, CauchyTransform.dbar (fun ξ => ℓ (w (z + ξ))) ξ * ξ⁻¹ := by
    rw [h1]
    field_simp
  rw [h2, ← integral_const_mul, transform,
    ← ℓ.integral_comp_comm (integrable_kernel_dbar hw hs z),
    ← integral_add_left_eq_self _ z]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [CauchyTransform.dbar, hd, dbar, map_smul, map_add, smul_eq_mul, CauchyTransform.kernel,
    mul_inv, sub_add_cancel_left, inv_neg]
  ring

/-- The part of the transform below the line of a map that vanishes on the line. -/
theorem integral_kernel_dbar_eq_zero [CompleteSpace F] (hw : ContDiff ℝ 1 w)
    (hs : HasCompactSupport w) (h0 : ∀ x : ℝ, w x = 0) {z : ℂ} (hz : 0 ≤ z.im) :
    ∫ ζ in {ζ : ℂ | ζ.im < 0}, CauchyTransform.kernel (z - ζ) • dbar w ζ = 0 := by
  have hK0 (t : ℝ) (ht : t ∉ Icc (0 : ℝ) 1) : deriv Real.smoothTransition t = 0 := by
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · refine (EventuallyEq.deriv_eq ?_).trans (deriv_const t (0 : ℝ))
      filter_upwards [eventually_lt_nhds ht] with s hs
        using Real.smoothTransition.zero_of_nonpos hs.le
    · refine (EventuallyEq.deriv_eq ?_).trans (deriv_const t (1 : ℝ))
      filter_upwards [eventually_gt_nhds ht] with s hs
        using Real.smoothTransition.one_of_one_le hs.le
  obtain ⟨K, hK⟩ := ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
    ).bounded_above_of_compact_support (HasCompactSupport.intro isCompact_Icc hK0)
  obtain ⟨L, hL⟩ := hw.lipschitzWith_of_hasCompactSupport hs one_ne_zero
  obtain ⟨M, hM⟩ := (continuous_dbar hw).bounded_above_of_compact_support
    (hasCompactSupport_dbar hs)
  obtain ⟨R, hR, hwR⟩ := hs.exists_pos_le_norm
  let t : ℕ → ℂ → ℝ := fun n ζ => -n * ζ.im - 1
  let v : ℕ → ℂ → F := fun n ζ => Real.smoothTransition (t n ζ) • w ζ
  have hvc (n : ℕ) : ContDiff ℝ 1 (v n) := (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul imCLM.contDiff).sub contDiff_const)).smul hw
  have hvs (n : ℕ) : HasCompactSupport (v n) := hs.smul_left
  have hd (n : ℕ) (ζ : ℂ) : dbar (v n) ζ = Real.smoothTransition (t n ζ) • dbar w ζ -
      (deriv Real.smoothTransition (t n ζ) * n) • I • w ζ := by
    have h1 : HasFDerivAt (fun ζ => Real.smoothTransition (t n ζ))
        (deriv Real.smoothTransition (t n ζ) • ((-n : ℝ) • imCLM)) ζ :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
        _).hasDerivAt.comp_hasFDerivAt ζ ((imCLM.hasFDerivAt.const_mul (-n : ℝ)).sub_const 1)
    have h2 : HasFDerivAt (v n) _ ζ := h1.fun_smul (hw.differentiable one_ne_zero ζ).hasFDerivAt
    rw [dbar, h2.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      imCLM_apply, one_im, I_im, dbar, smul_eq_mul, mul_zero, zero_smul, add_zero, mul_one,
      smul_add]
    rw [smul_comm I (Real.smoothTransition (t n ζ)),
      smul_comm I (deriv Real.smoothTransition _ * _), mul_neg, neg_smul]
    abel
  have h1 (n : ℕ) : ∫ ζ, CauchyTransform.kernel (z - ζ) • dbar (v n) ζ = 0 := by
    refine (transform_dbar (hvc n) (hvs n) z).trans ?_
    have h2 : t n z ≤ 0 := by
      have := mul_nonneg n.cast_nonneg hz (α := ℝ)
      simp only [t]
      linarith
    simp only [v]
    rw [Real.smoothTransition.zero_of_nonpos h2, zero_smul]
  have hm : MeasurableSet {ζ : ℂ | ζ.im < 0} := measurableSet_lt measurable_im measurable_const
  have hb (n : ℕ) (ζ : ℂ) : ‖dbar (v n) ζ‖ ≤ M + K * (2 * L) := by
    have hK' : 0 ≤ K := (norm_nonneg _).trans (hK 0)
    rw [hd]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans (hM ζ)
    · by_cases ht : t n ζ ∈ Icc (0 : ℝ) 1
      · have h3 : ‖w ζ‖ ≤ L * |ζ.im| := by
          have h4 := hL.dist_le_mul ζ ζ.re
          rwa [dist_eq_norm, dist_eq_norm, h0, sub_zero, show ζ - ζ.re = ζ.im * I from
            sub_eq_of_eq_add' (re_add_im ζ).symm, norm_mul, norm_I, mul_one, norm_real] at h4
        have h4 : n * |ζ.im| ≤ 2 := by
          have h5 : (n : ℝ) * |ζ.im| = |-n * ζ.im| := by
            rw [abs_mul, abs_neg, Nat.abs_cast]
          simp only [t, mem_Icc] at ht
          rw [h5]
          exact abs_le.2 ⟨by linarith, by linarith⟩
        rw [norm_smul, norm_mul, norm_smul, norm_I, one_mul, RCLike.norm_natCast, mul_assoc]
        refine mul_le_mul (hK _) ?_ (by positivity) hK'
        calc (n : ℝ) * ‖w ζ‖ ≤ n * (L * |ζ.im|) := by gcongr
          _ = n * |ζ.im| * L := by ring
          _ ≤ 2 * L := by gcongr
      · rw [hK0 _ ht, zero_mul, zero_smul, norm_zero]
        positivity
  have h2 : Tendsto (fun n => ∫ ζ, CauchyTransform.kernel (z - ζ) • dbar (v n) ζ) atTop
      (𝓝 (∫ ζ, {ζ : ℂ | ζ.im < 0}.indicator
        (fun ζ => CauchyTransform.kernel (z - ζ) • dbar w ζ) ζ)) := by
    have h3 : Integrable fun ζ => CauchyTransform.kernel (z - ζ) •
        (ball (0 : ℂ) (R + 1)).indicator (fun _ => ((M + K * (2 * L) : ℝ) : ℂ)) ζ :=
      integrable_kernel_smul (M := ‖((M + K * (2 * L) : ℝ) : ℂ)‖) (R := R + 1) (c := 0)
        (measurable_const.indicator measurableSet_ball).aestronglyMeasurable
        (fun ζ => norm_indicator_le_norm_self (fun _ => ((M + K * (2 * L) : ℝ) : ℂ)) ζ)
        (fun ζ hζ => indicator_of_notMem (by simpa using hζ) _) z
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) h3.norm (fun n => ?_) ?_
    · exact (integrable_kernel_dbar (hvc n) (hvs n) z).aestronglyMeasurable
    · refine Eventually.of_forall fun ζ => ?_
      rw [norm_smul, norm_smul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      by_cases hζ : ζ ∈ ball (0 : ℂ) (R + 1)
      · rw [indicator_of_mem hζ, norm_real]
        exact (hb n ζ).trans (le_abs_self _)
      · rw [mem_ball_zero_iff, not_lt] at hζ
        have h4 : w =ᶠ[𝓝 ζ] 0 := by
          filter_upwards [(continuous_norm.tendsto ζ).eventually
            (eventually_gt_nhds (by linarith : R < ‖ζ‖))] with x hx using hwR x hx.le
        rw [hd, dbar, h4.fderiv_eq, h4.self_of_nhds]
        simp
    · refine Eventually.of_forall fun ζ => ?_
      refine tendsto_const_nhds.congr' ?_
      by_cases hζ : ζ.im < 0
      · obtain ⟨N, hN⟩ := exists_nat_gt (2 / -ζ.im)
        filter_upwards [eventually_ge_atTop N] with n hn
        have h4 : 1 < t n ζ := by
          have h5 : 2 / -ζ.im < n := hN.trans_le (by exact_mod_cast hn)
          rw [div_lt_iff₀ (by linarith)] at h5
          simp only [t]
          linarith
        rw [indicator_of_mem (show ζ ∈ {ζ : ℂ | ζ.im < 0} from hζ), hd,
          Real.smoothTransition.one_of_one_le h4.le, hK0 _ fun h => h.2.not_gt h4]
        simp
      · refine Eventually.of_forall fun n => ?_
        have h4 : t n ζ < 0 := by
          have := mul_nonneg n.cast_nonneg (not_lt.1 hζ) (α := ℝ)
          simp only [t]
          linarith
        rw [indicator_of_notMem (show ζ ∉ {ζ : ℂ | ζ.im < 0} from hζ)]
        show 0 = CauchyTransform.kernel (z - ζ) • dbar (v n) ζ
        rw [hd, Real.smoothTransition.zero_of_nonpos h4.le, hK0 _ fun h => h.1.not_gt h4]
        simp
  rw [integral_indicator hm] at h2
  simp_rw [h1] at h2
  exact tendsto_nhds_unique h2 tendsto_const_nhds

/-- The set is the plane or the closed upper half-plane. -/
def IsHalf (H : Set ℂ) : Prop :=
  H = univ ∨ H = {z | 0 ≤ z.im}

variable [StarAddMonoid F]

open Classical in
/-- The reflection of a map of the set `H`. -/
def reflect (H : Set ℂ) (σ : ℂ → F) (ζ : ℂ) : F :=
  if ζ ∈ H then σ ζ else star (σ (conj ζ))

variable {H : Set ℂ}

omit [NormedSpace ℂ F] in
theorem reflect_of_mem {σ : ℂ → F} {ζ : ℂ} (h : ζ ∈ H) : reflect H σ ζ = σ ζ :=
  if_pos h

omit [NormedSpace ℂ F] in
theorem reflect_of_notMem {σ : ℂ → F} {ζ : ℂ} (h : ζ ∉ H) :
    reflect H σ ζ = star (σ (conj ζ)) :=
  if_neg h

/-- Points that are not in `H` have their mirror image in the interior of `H`. -/
theorem IsHalf.conj_mem (hH : IsHalf H) {ζ : ℂ} (h : ζ ∉ H) : conj ζ ∈ H := by
  rcases hH with rfl | rfl
  · exact mem_univ _
  · have h1 : ζ.im < 0 := not_le.1 h
    simpa using h1.le

/-- The mirror image of a point of `H` is farther from the other points of `H`. -/
theorem IsHalf.norm_conj_sub_le (hH : IsHalf H) {ζ z₀ : ℂ} (h : ζ ∉ H) (hz₀ : z₀ ∈ H) :
    ‖conj ζ - z₀‖ ≤ ‖ζ - z₀‖ := by
  rcases hH with rfl | rfl
  · exact absurd (mem_univ _) h
  · have h1 : ζ.im < 0 := not_le.1 h
    have h2 : 0 ≤ z₀.im := hz₀
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, conj_re, conj_im]
    nlinarith

variable [NormedStarGroup F]

omit [NormedSpace ℂ F] in
theorem aestronglyMeasurable_reflect (hH : IsHalf H) {σ : ℂ → F} (hσ : AEStronglyMeasurable σ) :
    AEStronglyMeasurable (reflect H σ) := by
  have hm : MeasurableSet H := by
    rcases hH with rfl | rfl
    · exact .univ
    · exact measurableSet_le measurable_const measurable_im
  have h1 : AEStronglyMeasurable fun ζ : ℂ => star (σ (conj ζ)) :=
    continuous_star.comp_aestronglyMeasurable
      (hσ.comp_measurePreserving (LinearIsometryEquiv.measurePreserving conjLIE))
  classical exact AEStronglyMeasurable.piecewise hm hσ.restrict h1.restrict

omit [NormedSpace ℂ F] in
/-- The reflection of a map with a zero at a point of `H`. -/
theorem IsHalf.norm_reflect_le (hH : IsHalf H) {σ : ℂ → F} {κ : ℝ} {z₀ : ℂ} (hz₀ : z₀ ∈ H)
    (hκ0 : 0 ≤ κ) (hκ : ∀ ζ ∈ H, ‖σ ζ‖ ≤ κ * √‖ζ - z₀‖) (ζ : ℂ) :
    ‖reflect H σ ζ‖ ≤ κ * √‖ζ - z₀‖ := by
  by_cases hζ : ζ ∈ H
  · rw [reflect_of_mem hζ]
    exact hκ ζ hζ
  · rw [reflect_of_notMem hζ, norm_star]
    refine (hκ _ (hH.conj_mem hζ)).trans ?_
    gcongr
    exact hH.norm_conj_sub_le hζ hz₀

/-- The integrand of the Cauchy transform of a reflected map. -/
theorem IsHalf.integrable_kernel_reflect (hH : IsHalf H) {σ : ℂ → F} {M R : ℝ} (hσ : Continuous σ)
    (hM : ∀ ζ, ‖σ ζ‖ ≤ M) (hR : ∀ ζ, R ≤ ‖ζ‖ → σ ζ = 0) (z : ℂ) :
    Integrable fun ζ => CauchyTransform.kernel (z - ζ) • reflect H σ ζ := by
  refine integrable_kernel_smul (M := M) (R := R) (c := 0)
    (aestronglyMeasurable_reflect hH hσ.aestronglyMeasurable) (fun ζ => ?_) (fun ζ hζ => ?_) z
  · by_cases h : ζ ∈ H
    · rw [reflect_of_mem h]
      exact hM ζ
    · rw [reflect_of_notMem h, norm_star]
      exact hM _
  · rw [sub_zero] at hζ
    by_cases h : ζ ∈ H
    · rw [reflect_of_mem h, hR ζ hζ]
    · rw [reflect_of_notMem h, hR _ (by rwa [norm_conj]), star_zero]

/-- The Cauchy transform of a difference of reflected maps. -/
theorem IsHalf.transform_reflect_sub (hH : IsHalf H) {σ τ : ℂ → F} {M N R S : ℝ} (hσ : Continuous σ)
    (hM : ∀ ζ, ‖σ ζ‖ ≤ M) (hR : ∀ ζ, R ≤ ‖ζ‖ → σ ζ = 0) (hτ : Continuous τ) (hN : ∀ ζ, ‖τ ζ‖ ≤ N)
    (hS : ∀ ζ, S ≤ ‖ζ‖ → τ ζ = 0) (z : ℂ) : transform (reflect H fun ζ => σ ζ - τ ζ) z =
      transform (reflect H σ) z - transform (reflect H τ) z := by
  rw [transform, transform, transform, ← integral_sub (hH.integrable_kernel_reflect hσ hM hR z)
    (hH.integrable_kernel_reflect hτ hN hS z)]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  by_cases h : ζ ∈ H
  · simp only [reflect_of_mem h, smul_sub]
  · simp only [reflect_of_notMem h, star_sub, smul_sub]

variable [StarModule ℂ F]

/-- The derivative of a reflected map. -/
theorem dbar_star_conj (hw : Differentiable ℝ w) (z : ℂ) :
    dbar (fun ζ => star (w (conj ζ))) z = star (dbar w (conj z)) := by
  have h1 : HasFDerivAt (fun ζ => star (w (conj ζ)))
      ((starL' ℝ : F ≃L[ℝ] F).toContinuousLinearMap.comp
        ((fderiv ℝ w (conj z)).comp (conjCLE : ℂ →L[ℝ] ℂ))) z :=
    (starL' ℝ : F ≃L[ℝ] F).toContinuousLinearMap.hasFDerivAt.comp z
      ((hw (conj z)).hasFDerivAt.comp z (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt)
  rw [dbar, h1.fderiv, dbar, star_add, star_smul]
  simp

/-- **The Cauchy–Pompeiu formula for maps with real boundary values.** -/
theorem transform_reflect_dbar [CompleteSpace F] (hH : IsHalf H) (hw : ContDiff ℝ 1 w)
    (hs : HasCompactSupport w) (hr : ∀ z ∈ frontier H, star (w z) = w z) {z : ℂ}
    (hz : z ∈ H) : transform (reflect H (dbar w)) z = w z := by
  rcases hH with rfl | rfl
  · have h : reflect univ (dbar w) = dbar w := funext fun ζ => reflect_of_mem (mem_univ ζ)
    rw [h, transform_dbar hw hs]
  have hr' (x : ℝ) : star (w x) = w x := hr x (by
    rw [frontier_setOfPred_le_im]
    exact ofReal_im x)
  let v : ℂ → F := fun ζ => star (w (conj ζ))
  have hv : ContDiff ℝ 1 v :=
    (starL' ℝ : F ≃L[ℝ] F).contDiff.comp (hw.comp (conjCLE : ℂ →L[ℝ] ℂ).contDiff)
  have hvs : HasCompactSupport v :=
    (hs.comp_homeomorph conjCLE.toHomeomorph).comp_left (star_zero F)
  have h1 := integral_kernel_dbar_eq_zero (hv.sub hw) (hvs.sub hs) (fun x => by simp [v, hr']) hz
  have h2 (ζ : ℂ) : dbar (fun ζ => v ζ - w ζ) ζ = star (dbar w (conj ζ)) - dbar w ζ := by
    rw [← dbar_star_conj (hw.differentiable one_ne_zero), dbar, dbar, dbar,
      fderiv_fun_sub (hv.differentiable one_ne_zero ζ) (hw.differentiable one_ne_zero ζ)]
    simp only [sub_apply, smul_sub]
    abel
  have hm : MeasurableSet {ζ : ℂ | ζ.im < 0} := measurableSet_lt measurable_im measurable_const
  rw [← integral_indicator hm] at h1
  rw [← transform_dbar hw hs z, ← add_zero (transform (dbar w) z), ← h1, transform, transform,
    ← integral_add (integrable_kernel_dbar hw hs z)
      ((integrable_kernel_dbar (hv.sub hw) (hvs.sub hs) z).indicator hm)]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  by_cases hζ : 0 ≤ ζ.im
  · have h4 : ζ ∉ {ζ : ℂ | ζ.im < 0} := not_lt.2 hζ
    simp only [indicator_of_notMem h4, add_zero]
    rw [reflect_of_mem hζ]
  · have h4 : ζ ∈ {ζ : ℂ | ζ.im < 0} := not_le.1 hζ
    simp only [indicator_of_mem h4, h2]
    rw [reflect_of_notMem hζ, ← smul_add, add_sub_cancel]

end HolderDbar
