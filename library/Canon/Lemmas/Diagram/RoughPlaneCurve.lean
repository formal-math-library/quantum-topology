import Canon.Lemmas.Knot.NonSmoothCurve
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A plane closed curve that is `C¹` and not `C²`

The curve `Diagram.roughPlaneCurve : t ↦ (cos t, sin t + sin t * |sin t|)` is an oval: it has
period `2π`, is injective modulo its period and has nowhere vanishing velocity.  It is continuously
differentiable and not smooth, so that it separates the curves of plane diagrams from merely
continuously differentiable ones.
-/

open scoped ContDiff

noncomputable section

namespace Diagram

/-- The closed plane curve `t ↦ (cos t, sin t + sin t * |sin t|)`. -/
def roughPlaneCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos t, Real.sin t + Knot.roughHeight t]

/-- The curve has period `2π`. -/
theorem periodic_roughPlaneCurve : Function.Periodic roughPlaneCurve (2 * Real.pi) := by
  intro t
  simp only [roughPlaneCurve, Knot.roughHeight, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The curve is continuously differentiable. -/
theorem contDiff_one_roughPlaneCurve : ContDiff ℝ 1 roughPlaneCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin.add Knot.contDiff_one_roughHeight

/-- The velocity of the curve. -/
theorem hasDerivAt_roughPlaneCurve (t : ℝ) : HasDerivAt roughPlaneCurve
    (!₂[-Real.sin t, Real.cos t + 2 * |Real.sin t| * Real.cos t] : EuclideanSpace ℝ (Fin 2)) t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos t
  · exact (Real.hasDerivAt_sin t).add (Knot.hasDerivAt_roughHeight t)

/-- The velocity of the curve vanishes nowhere. -/
theorem deriv_roughPlaneCurve_ne_zero (t : ℝ) : deriv roughPlaneCurve t ≠ 0 := by
  rw [(hasDerivAt_roughPlaneCurve t).deriv]
  intro h
  have h0 : -Real.sin t = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.cos t + 2 * |Real.sin t| * Real.cos t = 0 :=
    congrFun (congrArg WithLp.ofLp h) 1
  have h2 : Real.sin t = 0 := neg_eq_zero.1 h0
  rw [h2, abs_zero, mul_zero, zero_mul, add_zero] at h1
  have := Real.sin_sq_add_cos_sq t
  rw [h1, h2] at this
  norm_num at this

/-- The curve is injective modulo its period. -/
theorem roughPlaneCurve_injective {s t : ℝ} (h : roughPlaneCurve s = roughPlaneCurve t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : Real.cos s = Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.sin s + Real.sin s * |Real.sin s| = Real.sin t + Real.sin t * |Real.sin t| :=
    congrFun (congrArg WithLp.ofLp h) 1
  have hmono : StrictMono fun y : ℝ => y + y * |y| :=
    strictMono_of_deriv_pos fun y => by
      have hd : HasDerivAt (fun y : ℝ => y + y * |y|) (1 + 2 * |y|) y :=
        (hasDerivAt_id' y).add (Knot.hasDerivAt_mul_abs y)
      rw [hd.deriv]
      positivity
  exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h0 (hmono.injective h1)

/-- The curve is not smooth: its second coordinate is the sine plus a function with a corner in
its derivative. -/
theorem not_contDiff_roughPlaneCurve : ¬ ContDiff ℝ ∞ roughPlaneCurve := fun h =>
  Knot.not_contDiff_two_roughHeight <| by
    have h1 : ContDiff ℝ 2 fun t => Real.sin t + Knot.roughHeight t :=
      (contDiff_euclidean.1 (h.of_le (WithTop.coe_le_coe.2 le_top))) 1
    simpa using h1.sub Real.contDiff_sin

end Diagram
