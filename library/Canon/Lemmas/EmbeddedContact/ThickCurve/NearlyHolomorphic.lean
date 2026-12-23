/-
Nearly holomorphic functions are nearly constant in the mean.
-/
import Canon.Lemmas.MeasurableRiemannMapping.CauchyTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Nearly holomorphic functions

Let the integral of `|∂̄f|` over the disc of radius `T` be at most `a T ^ 3` for all `T` between `t`
and `R`. Then the mean of `|f - c|` over the disc of radius `2 t` is small against `t` for some `c`,
if `a R` and the mean of `|f|` over the disc of radius `R`, divided by `R`, are small: write `f` as
a Cauchy transform.

## Main results

* `EmbeddedContact.cauchyTransform_wirtingerBar`: functions with compact support are transforms.
* `EmbeddedContact.exists_setIntegral_norm_sub_le`: the bound.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real ContDiff Pointwise

noncomputable section

namespace EmbeddedContact

open MeasurableRiemann StableMappingClass.Moduli

/-- A function whose mass on discs grows like the cube of the radius, against the square of the
distance. -/
theorem setIntegral_div_sq_le {h : ℂ → ℝ} (h0 : ∀ x, 0 ≤ h x) {a R : ℝ} (hR : 1 ≤ R)
    (hi : IntegrableOn h (ball 0 R))
    (ha : ∀ T ∈ Icc 1 R, ∫ x in ball 0 T, h x ≤ a * T ^ 3) {T : ℝ} (hT : T ∈ Icc 1 R) :
    IntegrableOn (fun x => h x / ‖x‖ ^ 2) (ball 0 T \ ball 0 1) ∧
      ∫ x in ball 0 T \ ball 0 1, h x / ‖x‖ ^ 2 ≤ 8 * a * T := by
  have ha0 : 0 ≤ a := by
    have h1 := ha 1 (left_mem_Icc.2 hR)
    rw [one_pow, mul_one] at h1
    exact (setIntegral_nonneg measurableSet_ball fun x _ => h0 x).trans h1
  have hiT {T : ℝ} (hT : T ≤ R) : IntegrableOn h (ball 0 T) := hi.mono_set (ball_subset_ball hT)
  -- off a disc of radius `S` the denominator is at least `S ^ 2`
  have hS {S T : ℝ} (hS : 0 < S) (hT : T ∈ Icc 1 R) :
      IntegrableOn (fun x => h x / ‖x‖ ^ 2) (ball 0 T \ ball 0 S) ∧
        ∫ x in ball 0 T \ ball 0 S, h x / ‖x‖ ^ 2 ≤ (S ^ 2)⁻¹ * (a * T ^ 3) := by
    have hm : MeasurableSet (ball (0 : ℂ) T \ ball 0 S) :=
      measurableSet_ball.diff measurableSet_ball
    have h1 : IntegrableOn (fun x => (S ^ 2)⁻¹ * h x) (ball 0 T \ ball 0 S) :=
      ((hiT hT.2).mono_set sdiff_subset).const_mul _
    have h2 (x : ℂ) (hx : x ∈ ball 0 T \ ball 0 S) : h x / ‖x‖ ^ 2 ≤ (S ^ 2)⁻¹ * h x := by
      have h3 : S ≤ ‖x‖ := by simpa using hx.2
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (by gcongr)) (h0 x)
    have h3 : IntegrableOn (fun x => h x / ‖x‖ ^ 2) (ball 0 T \ ball 0 S) := by
      refine h1.mono' ?_ ((ae_restrict_iff' hm).2 (.of_forall fun x hx => ?_))
      · simp only [div_eq_mul_inv]
        exact ((hiT hT.2).mono_set sdiff_subset).aestronglyMeasurable.mul
          (measurable_norm.pow_const 2).inv.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by have := h0 x; positivity)]
        exact h2 x hx
    refine ⟨h3, (setIntegral_mono_on h3 h1 hm h2).trans ?_⟩
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (ha T hT)) (by positivity)
    exact setIntegral_mono_set (hiT hT.2) (.of_forall h0) (.of_forall fun x hx => hx.1)
  refine ⟨(hS one_pos hT).1, ?_⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt T one_lt_two
  induction n generalizing T with
  | zero => exact absurd hT.1 (by simpa using hn)
  | succ n ih =>
    rcases lt_or_ge T 2 with h2 | h2
    · refine (hS one_pos hT).2.trans ?_
      have h3 : T ^ 2 ≤ 4 := by nlinarith [hT.1]
      have h4 : 0 ≤ a * T := mul_nonneg ha0 (by linarith [hT.1])
      nlinarith
    · have hT2 : T / 2 ∈ Icc 1 R := ⟨by linarith, by linarith [hT.2]⟩
      have h3 := ih hT2 (by rw [pow_succ] at hn; linarith)
      have h4 := hS (S := T / 2) (by linarith) hT
      have h5 := sdiff_union_sdiff_cancel (ball_subset_ball (half_le_self (by linarith : 0 ≤ T)))
        (ball_subset_ball hT2.1 : ball (0 : ℂ) 1 ⊆ _)
      rw [← h5, setIntegral_union (disjoint_left.2 fun x hx hx' => hx.2 hx'.1)
        (measurableSet_ball.diff measurableSet_ball) h4.1 (hS one_pos hT2).1]
      have h6 : ((T / 2) ^ 2)⁻¹ * (a * T ^ 3) = 4 * a * T := by
        field_simp
        ring
      linarith [h4.2]

/-- A function with compact support is the Cauchy transform of its derivative. -/
theorem cauchyTransform_wirtingerBar {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (z : ℂ) : cauchyTransform (wirtingerBar φ) z = φ z := by
  have h1 := integral_wirtingerBar_div (φ := fun x => φ (x + z))
    (hφ.comp (contDiff_id.add contDiff_const)) (hc.comp_homeomorph (Homeomorph.addRight z))
  have h2 (x : ℂ) : wirtingerBar (fun x => φ (x + z)) x = wirtingerBar φ (x + z) := by
    simp only [wirtingerBar, fderiv_comp_add_right]
  simp only [h2, zero_add] at h1
  rw [cauchyTransform, ← integral_neg_eq_self]
  have h3 (x : ℂ) : wirtingerBar φ (z - -x) / -x = -(wirtingerBar φ (x + z) / x) := by
    rw [sub_neg_eq_add, add_comm z, div_neg]
  simp only [h3, integral_neg, h1]
  field_simp

/-- **Nearly holomorphic functions are nearly constant** near the origin, in the mean. -/
private theorem exists_setIntegral_norm_sub_le_of_one : ∃ C, 0 ≤ C ∧ ∀ {f : ℂ → ℂ} {a R : ℝ},
    8 ≤ R → ContDiffOn ℝ 1 f (ball 0 (2 * R)) →
    (∀ T ∈ Icc 1 R, ∫ w in ball 0 T, ‖wirtingerBar f w‖ ≤ a * T ^ 3) →
      ∃ c, ∫ w in ball 0 2, ‖f w - c‖ ≤ C * (a * R + (∫ w in ball 0 R, ‖f w‖) / R ^ 3) := by
  let β : ContDiffBump (0 : ℂ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  obtain ⟨M, hM⟩ := (β.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((β.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨π⁻¹ * kernelBound 2 * 8 + 16 * (8 + 4 * M), by
    have := kernelBound_nonneg 2
    positivity, fun {f a R} hR hf ha => ?_⟩
  have hR0 : 0 < R := by linarith
  let χ (w : ℂ) : ℂ := (β (R⁻¹ • w) : ℂ)
  let F (w : ℂ) : ℂ := χ w * f w
  have hχ : ContDiff ℝ 1 χ := Complex.ofRealCLM.contDiff.comp
    (β.contDiff.comp (contDiff_const_smul R⁻¹))
  have hnorm (w : ℂ) : ‖R⁻¹ • w‖ = ‖w‖ / R := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  have hχd (w : ℂ) : ‖wirtingerBar χ w‖ ≤ M / R := by
    have h1 : HasFDerivAt χ (Complex.ofRealCLM.comp ((fderiv ℝ β (R⁻¹ • w)).comp
        (R⁻¹ • ContinuousLinearMap.id ℝ ℂ))) w :=
      Complex.ofRealCLM.hasFDerivAt.comp w ((((β.contDiff (n := 1)).differentiable one_ne_zero
        _).hasFDerivAt).comp w ((hasFDerivAt_id w).const_smul R⁻¹))
    have h2 (v : ℂ) (hv : ‖v‖ = 1) : ‖fderiv ℝ χ w v‖ ≤ M / R := by
      rw [h1.fderiv]
      refine (Complex.norm_real _).le.trans (((fderiv ℝ β (R⁻¹ • w)).le_opNorm _).trans ?_)
      change ‖fderiv ℝ β (R⁻¹ • w)‖ * ‖R⁻¹ • v‖ ≤ _
      rw [hnorm, hv, mul_one_div]
      exact div_le_div_of_nonneg_right (hM _) hR0.le
    rw [wirtingerBar, norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul]
    linarith [h2 1 norm_one, h2 I norm_I]
  have hone {w : ℂ} (hw : w ∈ ball 0 (R / 2)) : F =ᶠ[𝓝 w] f := by
    filter_upwards [isOpen_ball.mem_nhds hw] with y hy
    have h1 : χ y = 1 := by
      simp only [χ]
      rw [β.one_of_mem_closedBall, ofReal_one]
      rw [mem_closedBall_zero_iff, hnorm, div_le_iff₀ hR0]
      change _ ≤ 1 / 2 * R
      linarith [mem_ball_zero_iff.1 hy]
    simp [F, h1]
  have hzero {w : ℂ} (hw : 3 / 4 * R ≤ ‖w‖) : F w = 0 := by
    have h1 : χ w = 0 := by
      simp only [χ]
      rw [β.zero_of_le_dist, ofReal_zero]
      rw [dist_zero_right, hnorm, le_div_iff₀ hR0]
      exact hw
    simp [F, h1]
  have hzero' {w : ℂ} (hw : 3 / 4 * R < ‖w‖) : F =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hw)] with y hy using
      hzero hy.le
  have hF : ContDiff ℝ 1 F := contDiff_iff_contDiffAt.2 fun w => by
    rcases lt_or_ge ‖w‖ (2 * R) with hw | hw
    · exact hχ.contDiffAt.mul (hf.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw)))
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero' (by linarith))
  have hFc : HasCompactSupport F := HasCompactSupport.intro (isCompact_closedBall 0 (3 / 4 * R))
    fun w hw => hzero (by simpa using (not_le.1 fun h => hw (mem_closedBall_zero_iff.2 h)).le)
  set g := wirtingerBar F with hgdef
  have hgc : Continuous g := continuousOn_univ.1
    (continuousOn_wirtinger isOpen_univ hF.contDiffOn).2
  have hg : Integrable g := hgc.integrable_of_hasCompactSupport
    (hFc.mono' fun w hw => by_contra fun h => hw (wirtinger_of_notMem_tsupport h).2)
  have hg0 {w : ℂ} (hw : 3 / 4 * R < ‖w‖) : g w = 0 := by
    rw [hgdef, (wirtinger_congr (hzero' hw)).2]
    simp [wirtingerBar]
  have hg1 {w : ℂ} (hw : w ∈ ball 0 (R / 2)) : g w = wirtingerBar f w :=
    (wirtinger_congr (hone hw)).2
  have hg2 {w : ℂ} (hw : w ∈ ball 0 R) : ‖g w‖ ≤ ‖wirtingerBar f w‖ + M / R * ‖f w‖ := by
    have h1 : DifferentiableAt ℝ f w := ((hf.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hw)))
    have h2 := (wirtinger_mul (hχ.differentiable one_ne_zero w) h1).2
    have h3 : ‖χ w‖ ≤ 1 := by
      simp only [χ, Complex.norm_real, Real.norm_of_nonneg β.nonneg]
      exact β.le_one
    rw [hgdef, show wirtingerBar F w = _ from h2, add_comm]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) h3
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hχd w) (norm_nonneg _)
  -- the part of the derivative near the origin
  set g₂ := (ball (0 : ℂ) 4)ᶜ.indicator g with hg₂def
  have hg₂ : Integrable g₂ := hg.indicator measurableSet_ball.compl
  have hnear : ∫ x, ‖g x - g₂ x‖ ≤ 64 * a := by
    have h1 (x : ℂ) : ‖g x - g₂ x‖ =
        (ball (0 : ℂ) 4).indicator (fun x => ‖wirtingerBar f x‖) x := by
      by_cases hx : x ∈ ball (0 : ℂ) 4
      · rw [hg₂def, indicator_of_notMem (by simpa using hx), indicator_of_mem hx, sub_zero,
          hg1 (ball_subset_ball (by linarith) hx)]
      · rw [hg₂def, indicator_of_mem hx, indicator_of_notMem hx, sub_self, norm_zero]
    simp only [h1]
    rw [integral_indicator measurableSet_ball]
    refine (ha 4 ⟨by norm_num, by linarith⟩).trans_eq (by ring)
  have hsub : closedBall (0 : ℂ) R ⊆ ball 0 (2 * R) := closedBall_subset_ball (by linarith)
  have hfi : IntegrableOn f (ball 0 R) :=
    ((hf.continuousOn.mono hsub).integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      ball_subset_closedBall
  have hbi : IntegrableOn (wirtingerBar f) (ball 0 R) :=
    (((continuousOn_wirtinger isOpen_ball hf).2.mono hsub).integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  -- the far part of the derivative against the square of the distance
  have hgi : Integrable fun x => ‖g₂ x‖ / ‖x‖ ^ 2 := by
    refine hg₂.norm.mono' ?_ (.of_forall fun x => ?_)
    · simp only [div_eq_mul_inv]
      exact hg₂.norm.aestronglyMeasurable.mul
        (measurable_norm.pow_const 2).inv.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      by_cases hx : x ∈ ball (0 : ℂ) 4
      · rw [hg₂def, indicator_of_notMem (by simpa using hx), norm_zero, zero_div]
      · have h1 : 4 ≤ ‖x‖ := by simpa using hx
        exact div_le_self (norm_nonneg _) (by nlinarith)
  have hsq : ∫ x, ‖g₂ x‖ / ‖x‖ ^ 2 ≤ 8 * a * R + 4 * M / R ^ 3 * ∫ x in ball 0 R, ‖f x‖ := by
    have h1 := setIntegral_div_sq_le (h := fun x => ‖wirtingerBar f x‖) (fun x => norm_nonneg _)
      (by linarith) hbi.norm ha (right_mem_Icc.2 (by linarith))
    have hm : MeasurableSet (ball (0 : ℂ) R \ ball 0 1) :=
      measurableSet_ball.diff measurableSet_ball
    have h2 (x : ℂ) : ‖g₂ x‖ / ‖x‖ ^ 2 ≤
        (ball 0 R \ ball 0 1).indicator (fun x => ‖wirtingerBar f x‖ / ‖x‖ ^ 2) x +
          (ball 0 R).indicator (fun x => 4 * M / R ^ 3 * ‖f x‖) x := by
      have h0 : 0 ≤ (ball (0 : ℂ) R \ ball 0 1).indicator
          (fun x => ‖wirtingerBar f x‖ / ‖x‖ ^ 2) x := indicator_nonneg (fun x _ => by positivity) x
      have h0' : 0 ≤ (ball (0 : ℂ) R).indicator (fun x => 4 * M / R ^ 3 * ‖f x‖) x :=
        indicator_nonneg (fun x _ => by positivity) x
      by_cases hx : x ∈ ball (0 : ℂ) 4
      · rw [hg₂def, indicator_of_notMem (by simpa using hx), norm_zero, zero_div]
        exact add_nonneg h0 h0'
      rw [hg₂def, indicator_of_mem hx]
      have hx4 : 4 ≤ ‖x‖ := by simpa using hx
      by_cases hxR : x ∈ ball (0 : ℂ) R
      swap
      · have h3 : R ≤ ‖x‖ := by simpa using hxR
        rw [hg0 (by linarith), norm_zero, zero_div]
        exact add_nonneg h0 h0'
      rw [indicator_of_mem (show x ∈ ball (0 : ℂ) R \ ball 0 1 from ⟨hxR, by simp; linarith⟩)]
      by_cases hx2 : x ∈ ball (0 : ℂ) (R / 2)
      · rw [hg1 hx2]
        exact le_add_of_nonneg_right h0'
      · have h3 : R / 2 ≤ ‖x‖ := by simpa using hx2
        rw [indicator_of_mem hxR, div_add' _ _ _ (by positivity)]
        refine div_le_div_of_nonneg_right ((hg2 hxR).trans (add_le_add_right ?_ _)) (by positivity)
        have h4 : (R / 2) ^ 2 ≤ ‖x‖ ^ 2 := by gcongr
        calc M / R * ‖f x‖ = 4 * M / R ^ 3 * ‖f x‖ * (R / 2) ^ 2 := by field_simp; ring
          _ ≤ _ := by gcongr
    have h3 : IntegrableOn (fun x => 4 * M / R ^ 3 * ‖f x‖) (ball 0 R) := hfi.norm.const_mul _
    refine (integral_mono hgi ((h1.1.integrable_indicator hm).add
      (h3.integrable_indicator measurableSet_ball)) h2).trans ?_
    rw [Pi.add_def, integral_add (h1.1.integrable_indicator hm)
      (h3.integrable_indicator measurableSet_ball), integral_indicator hm,
      integral_indicator measurableSet_ball, integral_const_mul]
    exact add_le_add_left h1.2 _
  have hfar {w : ℂ} (hw : w ∈ closedBall 0 2) :
      ‖cauchyTransform g₂ w - cauchyTransform g₂ 0‖ ≤
        π⁻¹ * (4 * (8 * a * R + 4 * M / R ^ 3 * ∫ x in ball 0 R, ‖f x‖)) := by
    have hw2 : ‖w‖ ≤ 2 := by simpa using hw
    have hi {w : ℂ} (hw : ‖w‖ ≤ 2) : Integrable fun x => g₂ x / (w - x) := by
      refine hg₂.mono ?_ (.of_forall fun x => ?_)
      · simp only [div_eq_mul_inv]
        exact hg₂.aestronglyMeasurable.mul (measurable_id.const_sub w).inv.aestronglyMeasurable
      · by_cases hx : x ∈ ball (0 : ℂ) 4
        · rw [hg₂def, indicator_of_notMem (by simpa using hx), zero_div]
        · rw [norm_div]
          refine div_le_self (norm_nonneg _) ?_
          have h1 : 4 ≤ ‖x‖ := by simpa using hx
          have h3 := norm_sub_norm_le x w
          rw [norm_sub_rev] at h3
          linarith
    rw [cauchyTransform_apply, cauchyTransform_apply, ← mul_sub, ← integral_sub (hi hw2)
      (hi (by simp)), norm_mul, norm_inv, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left hsq (by norm_num)))
      (by positivity)
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hgi.const_mul 4) (.of_forall fun x => ?_)
    by_cases hx : x ∈ ball (0 : ℂ) 4
    · simp [hg₂def, indicator_of_notMem (show x ∉ (ball (0 : ℂ) 4)ᶜ by simpa using hx)]
    · have h1 : 4 ≤ ‖x‖ := by simpa using hx
      have h3 := norm_sub_norm_le x w
      rw [norm_sub_rev] at h3
      have h4 : 0 < ‖w - x‖ := by linarith
      have h5 : g₂ x / (w - x) - g₂ x / (0 - x) = g₂ x * w / (x * (w - x)) := by
        have h6 : w - x ≠ 0 := norm_pos_iff.1 h4
        have h7 : x ≠ 0 := norm_pos_iff.1 (by linarith)
        rw [zero_sub, div_neg]
        field_simp
        ring
      rw [h5, norm_div, norm_mul, norm_mul, div_le_iff₀ (by positivity)]
      have h6 : 4 * (‖g₂ x‖ / ‖x‖ ^ 2) * (‖x‖ * ‖w - x‖) = ‖g₂ x‖ * (4 * ‖w - x‖ / ‖x‖) := by
        field_simp
      rw [h6]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [le_div_iff₀ (by linarith)]
      nlinarith
  refine ⟨cauchyTransform g₂ 0, ?_⟩
  set B := π⁻¹ * (4 * (8 * a * R + 4 * M / R ^ 3 * ∫ x in ball 0 R, ‖f x‖)) with hB
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hfar (w := 0) (by simp))
  have hcl : IntegrableOn (fun w => ‖cauchyTransform g w - cauchyTransform g₂ w‖)
      (closedBall 0 2) :=
    ((integrableOn_cauchyTransform hg 2).sub (integrableOn_cauchyTransform hg₂ 2)).norm
  have hB' : IntegrableOn (fun _ : ℂ => B) (closedBall 0 2) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have h1 (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) 2) : ‖f w - cauchyTransform g₂ 0‖ ≤
      ‖cauchyTransform g w - cauchyTransform g₂ w‖ + B := by
    have h2 : f w = cauchyTransform g w := by
      rw [hgdef, cauchyTransform_wirtingerBar hF hFc]
      exact (hone (closedBall_subset_ball (by linarith) hw)).self_of_nhds.symm
    rw [h2, ← sub_add_sub_cancel _ (cauchyTransform g₂ w)]
    exact (norm_add_le _ _).trans (add_le_add_right (hfar hw) _)
  have ha0 : 0 ≤ a := by
    have h1 := ha 1 (left_mem_Icc.2 (by linarith))
    rw [one_pow, mul_one] at h1
    exact (setIntegral_nonneg measurableSet_ball fun x _ => norm_nonneg _).trans h1
  calc ∫ w in ball 0 2, ‖f w - cauchyTransform g₂ 0‖
      ≤ ∫ w in ball 0 2, (‖cauchyTransform g w - cauchyTransform g₂ w‖ + B) :=
        setIntegral_mono_on ((hfi.mono_set (ball_subset_ball (by linarith))).sub
          (integrableOn_const measure_ball_lt_top.ne)).norm
          ((hcl.add hB').mono_set ball_subset_closedBall) measurableSet_ball
          fun w hw => h1 w (ball_subset_closedBall hw)
    _ ≤ ∫ w in closedBall 0 2, (‖cauchyTransform g w - cauchyTransform g₂ w‖ + B) :=
        setIntegral_mono_set (hcl.add hB') (.of_forall fun w => by positivity)
          (.of_forall ball_subset_closedBall)
    _ ≤ π⁻¹ * kernelBound 2 * (64 * a) + 4 * π * B := by
        have h2 : volume.real (closedBall (0 : ℂ) 2) = 4 * π := by
          rw [measureReal_def, Complex.volume_closedBall]
          norm_num
        rw [integral_add hcl hB', setIntegral_const, h2, smul_eq_mul]
        exact add_le_add_left ((setIntegral_norm_cauchyTransform_sub_le hg hg₂ 2).trans
          (mul_le_mul_of_nonneg_left hnear (mul_nonneg (by positivity) (kernelBound_nonneg 2)))) _
    _ ≤ _ := by
        have h2 : 4 * π * B = 16 * (8 * a * R + 4 * M / R ^ 3 * ∫ x in ball 0 R, ‖f x‖) := by
          rw [hB]
          field_simp
          ring
        have h3 : 0 ≤ (∫ x in ball 0 R, ‖f x‖) / R ^ 3 := by positivity
        have h4 : 0 ≤ π⁻¹ * kernelBound 2 := mul_nonneg (by positivity) (kernelBound_nonneg 2)
        have h5 : 4 * M / R ^ 3 * ∫ x in ball 0 R, ‖f x‖ =
            4 * M * ((∫ x in ball 0 R, ‖f x‖) / R ^ 3) := by ring
        rw [h2, h5]
        set X := (∫ x in ball 0 R, ‖f x‖) / R ^ 3
        have h6 : 0 ≤ π⁻¹ * kernelBound 2 * (a * (R - 8)) :=
          mul_nonneg h4 (mul_nonneg ha0 (by linarith))
        have h7 : 0 ≤ M * (a * R) := mul_nonneg hM0 (mul_nonneg ha0 hR0.le)
        nlinarith [mul_nonneg h4 h3, mul_nonneg hM0 h3]

/-- Integrals over discs of another radius. -/
theorem setIntegral_ball_comp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : ℂ → E)
    {t : ℝ} (ht : 0 < t) (T : ℝ) :
    ∫ w in ball 0 (t * T), h w = t ^ 2 • ∫ w in ball 0 T, h (t • w) := by
  have h1 : t • ball (0 : ℂ) T = ball 0 (t * T) := by
    rw [_root_.smul_ball ht.ne', smul_zero, Real.norm_of_nonneg ht.le]
  rw [Measure.setIntegral_comp_smul_of_pos _ _ _ ht, h1, Complex.finrank_real_complex,
    smul_inv_smul₀ (pow_ne_zero 2 ht.ne')]

/-- **Nearly holomorphic functions are nearly constant** near the origin, in the mean. -/
theorem exists_setIntegral_norm_sub_le : ∃ C, 0 ≤ C ∧ ∀ {f : ℂ → ℂ} {a t R : ℝ}, 0 < t →
    8 * t ≤ R → ContDiffOn ℝ 1 f (ball 0 (2 * R)) →
    (∀ T ∈ Icc t R, ∫ w in ball 0 T, ‖wirtingerBar f w‖ ≤ a * T ^ 3) →
      ∃ c, ∫ w in ball 0 (2 * t), ‖f w - c‖ ≤
        C * t ^ 3 * (a * R + (∫ w in ball 0 R, ‖f w‖) / R ^ 3) := by
  obtain ⟨C, hC, h⟩ := exists_setIntegral_norm_sub_le_of_one
  refine ⟨C, hC, fun {f a t R} ht hR hf ha => ?_⟩
  have hR0 : 0 < R := by linarith
  have hf' : ContDiffOn ℝ 1 (fun w => f (t • w)) (ball 0 (2 * (R / t))) := by
    refine hf.comp (contDiff_const_smul t).contDiffOn fun w hw => ?_
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    calc t * ‖w‖ < t * (2 * (R / t)) := by gcongr
      _ = 2 * R := by field_simp
  have hb (w : ℂ) : wirtingerBar (fun w => f (t • w)) w = t • wirtingerBar f (t • w) := by
    have h1 (v : ℂ) : fderiv ℝ (fun w => f (t • w)) w v = t • fderiv ℝ f (t • w) v := by
      rw [fderiv_comp_smul]
      rfl
    rw [wirtingerBar, h1, h1, wirtingerBar]
    simp only [Complex.real_smul]
    ring
  obtain ⟨c, hc⟩ := h (a := a * t ^ 2) ((le_div_iff₀ ht).2 hR) hf' fun T hT => by
    have h1 := ha (t * T) ⟨le_mul_of_one_le_right ht.le hT.1, by
      rw [mul_comm, ← le_div_iff₀ ht]; exact hT.2⟩
    rw [setIntegral_ball_comp_smul _ ht, smul_eq_mul] at h1
    simp only [hb, norm_smul, Real.norm_of_nonneg ht.le, integral_const_mul]
    refine le_of_mul_le_mul_left ?_ ht
    calc _ = _ := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  refine ⟨c, ?_⟩
  rw [mul_comm 2 t, setIntegral_ball_comp_smul _ ht, smul_eq_mul]
  have h2 : ∫ w in ball 0 (R / t), ‖f (t • w)‖ = (t ^ 2)⁻¹ * ∫ w in ball 0 R, ‖f w‖ := by
    have h3 := setIntegral_ball_comp_smul (fun w => ‖f w‖) ht (R / t)
    rw [mul_div_cancel₀ _ ht.ne'] at h3
    rw [h3, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero 2 ht.ne')]
  rw [h2] at hc
  calc _ ≤ t ^ 2 * (C * (a * t ^ 2 * (R / t) +
        (t ^ 2)⁻¹ * (∫ w in ball 0 R, ‖f w‖) / (R / t) ^ 3)) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by field_simp

end EmbeddedContact
