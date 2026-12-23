/-
The field of a stretched graph over an interval of heights at a point, evaluated on a horizontal
vector.
-/
import Canon.Lemmas.Analysis.GaussLinking.Stretch

/-!
# The field of a stretched graph on horizontal vectors

A curve of `ℂ × ℝ` is given as the graph of a complex function `w` over an interval of heights. When
all heights are multiplied by `S`, the integral of the Gauss integrand along the curve, for a fixed
point `x` at the height `u` and a fixed horizontal vector `a`, stays bounded; it tends to zero if
the vector is parallel to `x - w u`, or if `u` is not a height of the curve.

## Main results

* `GaussLinking.abs_integral_horizontal_le`: the bound.
* `GaussLinking.tendsto_integral_horizontal`: the limit.
-/

open MeasureTheory Set Filter Topology

namespace GaussLinking

variable {γ δ u c B S : ℝ} {w w' : ℝ → ℂ} {x a : ℂ}

theorem gaussIntegrand_horizontal (w w' : ℝ → ℂ) (x a : ℂ) (S u v : ℝ) :
    gaussIntegrand (a.re, a.im, 0) ((w' v).re, (w' v).im, S)
        ((x - w v).re, (x - w v).im, S * (u - v)) =
      S * (a * (starRingEnd ℂ) (x - w v)).im / √(Complex.normSq (x - w v) + (S * (u - v)) ^ 2) ^ 3 +
        stretchMixed (fun _ => x) w (fun _ => a) w' S (u, v) := by
  have h1 : dot3 ((x - w v).re, (x - w v).im, S * (u - v))
      ((x - w v).re, (x - w v).im, S * (u - v)) =
      Complex.normSq (x - w v) + (S * (u - v)) ^ 2 := by
    simp only [dot3, Complex.normSq_apply]
    ring
  rw [gaussIntegrand, h1, stretchMixed, ← add_div]
  congr 1
  simp only [det3, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

theorem norm_stretchMixed_const_le (hc : 0 < c) (hS : 1 ≤ S) {v : ℝ}
    (hv : c ^ 2 ≤ Complex.normSq (x - w v) + (u - v) ^ 2) :
    ‖stretchMixed (fun _ => x) w (fun _ => a) w' S (u, v)‖ ≤ ‖a‖ * ‖w' v‖ * (c ^ 2)⁻¹ :=
  norm_stretchMixed_le hc (le_sqrt_stretch hS hv)

theorem aestronglyMeasurable_stretchMixed_const (hw : ContinuousOn w (Icc γ δ))
    (hw' : IntegrableOn w' (Icc γ δ)) (S : ℝ) : AEStronglyMeasurable
      (fun v => stretchMixed (fun _ => x) w (fun _ => a) w' S (u, v))
      (volume.restrict (Icc γ δ)) := by
  have h1 : AEMeasurable (fun v => Complex.normSq (x - w v)) (volume.restrict (Icc γ δ)) :=
    Complex.continuous_normSq.measurable.comp_aemeasurable
      ((hw.aestronglyMeasurable measurableSet_Icc).aemeasurable.const_sub x)
  have h2 : AEMeasurable (fun v => ((starRingEnd ℂ) a * w' v).im) (volume.restrict (Icc γ δ)) :=
    Complex.measurable_im.comp_aemeasurable (hw'.aestronglyMeasurable.aemeasurable.const_mul _)
  have h3 : Measurable fun v : ℝ => S * (u - v) := by fun_prop
  exact ((h3.aemeasurable.mul h2).div
    ((h1.add (h3.pow_const 2).aemeasurable).sqrt.pow_const 3)).aestronglyMeasurable

/-- The integral over the graph is the sum of the integrals of its two parts. -/
theorem integral_horizontal (hw : ContinuousOn w (Icc γ δ)) (hw' : IntegrableOn w' (Icc γ δ))
    (hc : 0 < c) (hS : 1 ≤ S)
    (hsep : ∀ v ∈ Icc γ δ, c ^ 2 ≤ Complex.normSq (x - w v) + (u - v) ^ 2) :
    ∫ v in Icc γ δ, gaussIntegrand (a.re, a.im, 0) ((w' v).re, (w' v).im, S)
        ((x - w v).re, (x - w v).im, S * (u - v)) =
      (∫ v in Icc γ δ, S * (a * (starRingEnd ℂ) (x - w v)).im /
        √(Complex.normSq (x - w v) + (S * (u - v)) ^ 2) ^ 3) +
        ∫ v in Icc γ δ, stretchMixed (fun _ => x) w (fun _ => a) w' S (u, v) := by
  simp only [gaussIntegrand_horizontal]
  refine integral_add (ContinuousOn.integrableOn_compact isCompact_Icc ?_)
    (((hw'.norm.const_mul ‖a‖).mul_const (c ^ 2)⁻¹).mono'
      (aestronglyMeasurable_stretchMixed_const hw hw' S) ?_)
  · have h1 : ContinuousOn (fun v => x - w v) (Icc γ δ) := continuousOn_const.sub hw
    have h2 : ContinuousOn (fun v : ℝ => (S * (u - v)) ^ 2) (Icc γ δ) := by fun_prop
    refine (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_conj.comp_continuousOn h1)))).div
      (((Complex.continuous_normSq.comp_continuousOn h1).add h2).sqrt.pow 3) fun v hv => ?_
    have := hc.trans_le (le_sqrt_stretch hS (hsep v hv))
    positivity
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    exact norm_stretchMixed_const_le hc hS (hsep v hv)

/-- The field of a stretched graph on a horizontal vector is bounded. -/
theorem abs_integral_horizontal_le (hw : ContinuousOn w (Icc γ δ))
    (hw' : IntegrableOn w' (Icc γ δ)) (hc : 0 < c) (hS : 1 ≤ S) (hB0 : 0 ≤ B)
    (hB : ∀ v ∈ Icc γ δ, ‖x - w v‖ ≤ B)
    (hsep : ∀ v ∈ Icc γ δ, c ^ 2 ≤ Complex.normSq (x - w v) + (u - v) ^ 2) :
    |∫ v in Icc γ δ, gaussIntegrand (a.re, a.im, 0) ((w' v).re, (w' v).im, S)
        ((x - w v).re, (x - w v).im, S * (u - v))| ≤
      ‖a‖ * B * (∫ y : ℝ, 2 / c * (c ^ 2 + y ^ 2)⁻¹) +
        ∫ v in Icc γ δ, ‖a‖ * ‖w' v‖ * (c ^ 2)⁻¹ := by
  rw [integral_horizontal hw hw' hc hS hsep]
  refine (abs_add_le _ _).trans (add_le_add (abs_integral_stretch_le hc hS (by positivity)
    (fun v hv => ?_) (fun v _ => Complex.normSq_nonneg _) hsep) ?_)
  · refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (hB v hv) (norm_nonneg a)
  · rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hw'.norm.const_mul ‖a‖).mul_const (c ^ 2)⁻¹) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    exact norm_stretchMixed_const_le hc hS (hsep v hv)

/-- **The limit of the field of a stretched graph on a horizontal vector.** -/
theorem tendsto_integral_horizontal (hw : ContinuousOn w (Icc γ δ))
    (hw' : IntegrableOn w' (Icc γ δ)) (hc : 0 < c)
    (hsep : ∀ v ∈ Icc γ δ, c ^ 2 ≤ Complex.normSq (x - w v) + (u - v) ^ 2)
    (h0 : u ∈ Icc γ δ → (a * (starRingEnd ℂ) (x - w u)).im = 0) :
    Tendsto (fun S : ℝ => ∫ v in Icc γ δ, gaussIntegrand (a.re, a.im, 0)
      ((w' v).re, (w' v).im, S) ((x - w v).re, (x - w v).im, S * (u - v))) atTop (𝓝 0) := by
  have h1 : ContinuousOn (fun v => x - w v) (Icc γ δ) := continuousOn_const.sub hw
  have h2 := tendsto_integral_stretch_zero hc (Complex.continuous_im.comp_continuousOn
    (continuousOn_const.mul (Complex.continuous_conj.comp_continuousOn h1)))
    (Complex.continuous_normSq.comp_continuousOn h1) (fun v _ => Complex.normSq_nonneg _) hsep h0
  have h3 : Tendsto (fun S : ℝ => ∫ v in Icc γ δ,
      stretchMixed (fun _ => x) w (fun _ => a) w' S (u, v)) atTop (𝓝 0) := by
    rw [← integral_zero ℝ ℝ (μ := volume.restrict (Icc γ δ))]
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun S => aestronglyMeasurable_stretchMixed_const hw hw' S) ?_
      ((hw'.norm.const_mul ‖a‖).mul_const (c ^ 2)⁻¹) (ae_of_all _ fun v => ?_)
    · filter_upwards [eventually_ge_atTop 1] with S hS
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      exact norm_stretchMixed_const_le hc hS (hsep v hv)
    · exact tendsto_stretchMixed _ _ _ _ _
  have h4 := h2.add h3
  rw [add_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with S hS
  exact (integral_horizontal hw hw' hc hS hsep).symm

end GaussLinking
