/-
The gradient flow of the real part on the circle.
-/
import Canon.Geometry.Manifold.Analytic.DefiningFunction
import Canon.Lemmas.ComplementaryLemmas.CircleMorse.Turn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-!
# The gradient flow of the real part on the circle

The flow runs from the lowest point `-1` to the highest point `1` along the two half-circles.
-/

open Set Filter Bundle Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.CircleMorse

/-- The lowest point of the circle, `-1`. -/
def bottom : Circle := Circle.exp Real.pi

/-- The gradient field of the real part for the metric of length one. -/
def grad (z : Circle) : TangentSpace (𝓡 1) z := (-im z) • turn z

theorem contMDiff_grad :
    ContMDiff (𝓡 1) (𝓡 1).tangent ∞ fun z => (⟨z, grad z⟩ : TangentBundle (𝓡 1) Circle) :=
  ContMDiff.smul_section contMDiff_im.neg contMDiff_turn

theorem inner_grad {g : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
    (fun z : Circle => TangentSpace (𝓡 1) z)} (hg : ∀ z, g.inner z (turn z) (turn z) = 1)
    (z : Circle) (w : TangentSpace (𝓡 1) z) :
    g.inner z (grad z) w = mfderiv (𝓡 1) 𝓘(ℝ, ℝ) re z w := by
  obtain ⟨a, rfl⟩ := exists_smul_turn z w
  have h₁ : g.inner z ((-im z) • turn z) (a • turn z) =
      a * (-im z * g.inner z (turn z) (turn z)) := by
    rw [map_smul, map_smul]
    rfl
  have h₂ : (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) re z (a • turn z) : ℝ) = a * -im z := by
    rw [map_smul]
    exact congrArg (a * ·) (mfderiv_re_turn z)
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  rw [hg, mul_one]

/-- The angle of a point that flows along the gradient. -/
def angle (w t : ℝ) : ℝ := 2 * Real.arctan (w * Real.exp (-t))

theorem hasDerivAt_angle (w t : ℝ) : HasDerivAt (angle w) (-Real.sin (angle w t)) t := by
  have h := (((hasDerivAt_neg t).exp.const_mul w).arctan.const_mul 2)
  refine h.congr_deriv ?_
  rw [angle, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  set u := w * Real.exp (-t) with hu
  have h1 : 0 < 1 + u ^ 2 := by positivity
  have h2 := Real.sq_sqrt h1.le
  field_simp
  rw [h2]

/-- The flow line through the point with the angle `2 arctan w`. -/
def flow (w t : ℝ) : Circle := Circle.exp (angle w t)

theorem isMIntegralCurve_flow (w : ℝ) : IsMIntegralCurve (I := 𝓡 1) (flow w) grad := by
  intro t
  have h := (hasMFDerivAt_exp (angle w t)).comp t (hasDerivAt_angle w t).hasFDerivAt.hasMFDerivAt
  refine h.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  show ((1 : ℝ) * -Real.sin (angle w t)) • turn (flow w t) =
    (1 : ℝ) • (-im (flow w t)) • turn (flow w t)
  rw [one_mul, one_smul, flow, im_exp]

theorem tendsto_flow_atTop (w : ℝ) : Tendsto (flow w) atTop (𝓝 1) := by
  have h : Tendsto (angle w) atTop (𝓝 0) := by
    have h1 := ((Real.continuous_arctan.tendsto _).comp
      (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul w)).const_mul 2
    rwa [mul_zero, Real.arctan_zero, mul_zero] at h1
  have h2 := (Circle.exp.continuous.tendsto 0).comp h
  rwa [Circle.exp_zero] at h2

theorem tendsto_flow_atBot {w : ℝ} (hw : w ≠ 0) : Tendsto (flow w) atBot (𝓝 bottom) := by
  have he : Tendsto (fun t : ℝ => Real.exp (-t)) atBot atTop :=
    Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
  rcases lt_or_gt_of_ne hw with hw | hw
  · have h : Tendsto (angle w) atBot (𝓝 (-Real.pi)) := by
      have h1 := ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
        (he.const_mul_atTop_of_neg hw)).const_mul 2
      have e : 2 * -(Real.pi / 2) = -Real.pi := by ring
      rwa [e] at h1
    have h2 := (Circle.exp.continuous.tendsto (-Real.pi)).comp h
    have e : Circle.exp (-Real.pi) = bottom := by
      rw [← Circle.periodic_exp (-Real.pi), bottom]
      ring_nf
    rwa [e] at h2
  · have h : Tendsto (angle w) atBot (𝓝 Real.pi) := by
      have h1 := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (he.const_mul_atTop hw)).const_mul 2
      have e : 2 * (Real.pi / 2) = Real.pi := by ring
      rwa [e] at h1
    exact (Circle.exp.continuous.tendsto Real.pi).comp h

/-- Every point except the lowest one lies on such a flow line. -/
theorem exists_flow_eq {z : Circle} (hz : z ≠ bottom) : ∃ w, flow w 0 = z := by
  have h := Complex.arg_mem_Ioc (z : ℂ)
  have hne : Complex.arg z ≠ Real.pi := fun e => hz (by rw [bottom, ← e, Circle.exp_arg])
  refine ⟨Real.tan (Complex.arg z / 2), ?_⟩
  rw [flow, angle, neg_zero, Real.exp_zero, mul_one, Real.arctan_tan (by linarith [h.1])
    (by linarith [h.2.lt_of_ne hne]), mul_div_cancel₀ _ two_ne_zero, Circle.exp_arg]

theorem flow_zero (t : ℝ) : flow 0 t = 1 := by
  rw [flow, angle, zero_mul, Real.arctan_zero, mul_zero, Circle.exp_zero]

/-- The real part grows along the gradient. -/
theorem hasDerivWithinAt_re {γ : ℝ → Circle} {s : Set ℝ}
    (h : IsMIntegralCurveOn (I := 𝓡 1) γ grad s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun t => re (γ t)) (im (γ t) ^ 2) s t := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := mfderiv (𝓡 1) 𝓘(ℝ, ℝ) re (γ t)
  let u : EuclideanSpace ℝ (Fin 1) := grad (γ t)
  have h₁ : HasFDerivWithinAt (fun t => re (γ t)) (L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight u)) s t :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 ((contMDiff_re.mdifferentiable (by simp)
      (γ t)).hasMFDerivAt.comp_hasMFDerivWithinAt t (h t ht))
  have h₂ : L u = -im (γ t) * -im (γ t) := (L.map_smul (-im (γ t)) _).trans
    (congrArg (-im (γ t) * ·) (mfderiv_re_turn (γ t)))
  refine h₁.hasDerivWithinAt.congr_deriv ((congrArg L (one_smul ℝ u)).trans (h₂.trans ?_))
  ring

theorem monotoneOn_re {γ : ℝ → Circle} {s : Set ℝ} (hs : Convex ℝ s)
    (h : IsMIntegralCurveOn (I := 𝓡 1) γ grad s) : MonotoneOn (fun t => re (γ t)) s :=
  monotoneOn_of_hasDerivWithinAt_nonneg hs
    (fun _ ht => (hasDerivWithinAt_re h ht).continuousWithinAt)
    (fun _ ht => (hasDerivWithinAt_re h (interior_subset ht)).mono interior_subset)
    fun _ _ => sq_nonneg _

theorem continuous_re : Continuous re := contMDiff_re.continuous

theorem re_bottom : re bottom = -1 := by rw [bottom, re_exp, Real.cos_pi]

theorem re_one : re 1 = 1 := by rw [← Circle.exp_zero, re_exp, Real.cos_zero]

theorem im_bottom : im bottom = 0 := by rw [bottom, im_exp, Real.sin_pi]

theorem im_one : im 1 = 0 := by rw [← Circle.exp_zero, im_exp, Real.sin_zero]

theorem ext_re_im {z z' : Circle} (h : re z = re z') (h' : im z = im z') : z = z' :=
  Circle.ext (Complex.ext h h')

/-- The lowest point is determined by its real part. -/
theorem eq_bottom_of_re_le {z : Circle} (h : re z ≤ -1) : z = bottom := by
  have h1 := re_sq_add_im_sq z
  have h2 := sq_nonneg (im z)
  have h3 : re z = -1 := by nlinarith
  have h4 : im z = 0 := by simpa [h3] using h1
  exact ext_re_im (h3.trans re_bottom.symm) (h4.trans im_bottom.symm)

/-- The highest point is determined by its real part. -/
theorem eq_one_of_le_re {z : Circle} (h : 1 ≤ re z) : z = 1 := by
  have h1 := re_sq_add_im_sq z
  have h2 := sq_nonneg (im z)
  have h3 : re z = 1 := by nlinarith
  have h4 : im z = 0 := by simpa [h3] using h1
  exact ext_re_im (h3.trans re_one.symm) (h4.trans im_one.symm)

/-- No other point flows to the lowest point. -/
theorem eq_bottom_of_flow {y : Circle}
    (h : y ∈ flowLimitSet (𝓡 1) grad bottom atTop (Ici 0)) : y = bottom := by
  obtain ⟨γ, hγ, rfl, hlim⟩ := h
  exact eq_bottom_of_re_le (re_bottom ▸ ge_of_tendsto ((continuous_re.tendsto _).comp hlim)
    ((eventually_ge_atTop 0).mono fun t ht => monotoneOn_re (convex_Ici 0) hγ self_mem_Ici ht ht))

/-- No other point comes from the highest point. -/
theorem eq_one_of_flow {y : Circle}
    (h : y ∈ flowLimitSet (𝓡 1) grad 1 atBot (Iic 0)) : y = 1 := by
  obtain ⟨γ, hγ, rfl, hlim⟩ := h
  exact eq_one_of_le_re (re_one ▸ le_of_tendsto ((continuous_re.tendsto _).comp hlim)
    ((eventually_le_atBot 0).mono fun t ht => monotoneOn_re (convex_Iic 0) hγ ht self_mem_Iic ht))

/-- All points except the lowest one flow to the highest point. -/
theorem mem_stable {y : Circle} (h : y ≠ bottom) :
    y ∈ flowLimitSet (𝓡 1) grad 1 atTop (Ici 0) := by
  obtain ⟨w, rfl⟩ := exists_flow_eq h
  exact ⟨flow w, (isMIntegralCurve_flow w).isMIntegralCurveOn _, rfl, tendsto_flow_atTop w⟩

/-- All points except the highest one come from the lowest point. -/
theorem mem_unstable {y : Circle} (h : y ≠ 1) :
    y ∈ flowLimitSet (𝓡 1) grad bottom atBot (Iic 0) := by
  rcases eq_or_ne y bottom with rfl | hb
  · refine ⟨fun _ => bottom, fun t _ => ?_, rfl, tendsto_const_nhds⟩
    refine ((hasMFDerivAt_const bottom t).congr_mfderiv
      (ContinuousLinearMap.ext_ring ?_)).hasMFDerivWithinAt
    show (0 : EuclideanSpace ℝ (Fin 1)) = (1 : ℝ) • (-im bottom) • turn bottom
    rw [im_bottom, neg_zero, zero_smul, smul_zero]
    rfl
  · obtain ⟨w, rfl⟩ := exists_flow_eq hb
    refine ⟨flow w, (isMIntegralCurve_flow w).isMIntegralCurveOn _, rfl, tendsto_flow_atBot ?_⟩
    rintro rfl
    exact h (flow_zero 0)

end ComplementaryLemmas.CircleMorse
