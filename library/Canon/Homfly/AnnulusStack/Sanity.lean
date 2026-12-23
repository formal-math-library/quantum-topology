/-
Tests for the annulus and the maps onto its halves.
-/
import Canon.Homfly.AnnulusStack
import Canon.Lemmas.Homfly.AnnulusStack

/-!
# Tests for the annulus

The annulus is the compact planar surface `1 ≤ |w| ≤ 2` with a hole at the middle, and the two
radial maps carry it to its outer and inner half.
-/

namespace Homfly.AnnulusStackSanity

noncomputable section

open Set Metric Annulus

/-- A point belongs to the annulus when its distance from `0` is between `1` and `2`. -/
theorem mem_iff (w : ℂ) : w ∈ region ↔ 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 := by
  simp [region, and_comm]

/-- Both boundary circles and the middle one belong to it, the middle and the outside do not. -/
theorem points : (1 : ℂ) ∈ region ∧ (2 * Complex.I) ∈ region ∧ (-3 / 2 : ℂ) ∈ region ∧
    (0 : ℂ) ∉ region ∧ (1 / 2 : ℂ) ∉ region ∧ (5 / 2 : ℂ) ∉ region := by
  simp only [mem_iff]
  norm_num [norm_neg]

/-- It is the product of the circle and an interval: a point has an angle and a distance. -/
theorem exists_homeomorph_circle_prod_unitInterval :
    ∃ e : region ≃ₜ Circle × unitInterval, ∀ w : region,
      (w : ℂ) = (1 + (e w).2 : ℝ) * (e w).1 := by
  have h0 (w : region) : (‖(w : ℂ)‖ : ℂ) ≠ 0 := by
    have := ((mem_iff w).1 w.2).1
    exact Complex.ofReal_ne_zero.2 (by positivity)
  have hn (z : Circle) (t : unitInterval) : ‖((1 + (t : ℝ) : ℝ) * z : ℂ)‖ = 1 + t := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg]
    linarith [t.2.1]
  have hp (t : unitInterval) : ((1 + (t : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (by linarith [t.2.1])
  refine ⟨{
    toFun := fun w => (⟨w / ‖(w : ℂ)‖, mem_sphere_zero_iff_norm.2 ?_⟩, ⟨‖(w : ℂ)‖ - 1, ?_⟩)
    invFun := fun p => ⟨(1 + (p.2 : ℝ) : ℝ) * p.1, ?_⟩
    left_inv := fun w => Subtype.ext ?_
    right_inv := fun p => Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    continuous_toFun := ?_
    continuous_invFun := ?_ }, fun w => ?_⟩
  · have := h0 w
    simp_all
  · have := (mem_iff w).1 w.2
    exact ⟨by linarith, by linarith⟩
  · rw [mem_iff, hn]
    exact ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩
  · simp [mul_div_cancel₀ _ (h0 w)]
  · simp only [hn]
    exact mul_div_cancel_left₀ _ (hp p.2)
  · simp only [hn]
    ring
  · refine .prodMk (.subtype_mk ?_ _) (.subtype_mk (by fun_prop) _)
    exact .div₀ (by fun_prop) (by fun_prop) h0
  · exact .subtype_mk (by fun_prop) _
  · simp [mul_div_cancel₀ _ (h0 w)]

/-- It is a compact planar surface and not convex. -/
theorem surface : IsCompact region ∧ Knot.IsPlanarSurface region ∧ ¬ Convex ℝ region := by
  refine ⟨(isCompact_closedBall 0 2).diff isOpen_ball, planar_region, fun h => ?_⟩
  have := h ((mem_iff 1).2 (by norm_num)) ((mem_iff (-1)).2 (by norm_num))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  rw [mem_iff] at this
  norm_num at this

/-- Its interior, over which links lie, is `1 < |w| < 2`. -/
theorem interior_iff (w : ℂ) : w ∈ interior region ↔ 1 < ‖w‖ ∧ ‖w‖ < 2 :=
  mem_interior_region

/-- At distance `3/2` from the axis the halves move to the distances `7/4` and `5/4`, keeping
angle and height. -/
theorem halves_value (h : ℝ) :
    outerHalf !₂[0, 3 / 2, h] = !₂[0, 7 / 4, h] ∧
      innerHalf !₂[0, 3 / 2, h] = !₂[0, 5 / 4, h] := by
  have e : shadow !₂[0, 3 / 2, h] ≠ 0 := fun e => by
    have := congrArg Complex.im e
    simp [shadow] at this
  constructor <;>
  · simp only [outerHalf, innerHalf, radialHalf_eq _ e]
    ext i
    fin_cases i <;>
      norm_num [show Real.sqrt (9 : ℝ) = 3 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num,
        show Real.sqrt (4 : ℝ) = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num, Matrix.cons_val]
    all_goals rfl

/-- The outer half lands in `3/2 < |w| < 2` and the inner one in `1 < |w| < 3/2`. -/
theorem halves_range {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ thickening region) :
    ‖shadow (outerHalf p)‖ ∈ Ioo (3 / 2 : ℝ) 2 ∧ ‖shadow (innerHalf p)‖ ∈ Ioo (1 : ℝ) (3 / 2) := by
  have h := mem_thickening_region.1 hp
  have hne : shadow p ≠ 0 := norm_pos_iff.1 (by linarith [h.1])
  simp only [outerHalf, innerHalf, norm_shadow_radialHalf two_pos.le hne,
    norm_shadow_radialHalf one_pos.le hne, mem_Ioo]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h.1, h.2]

end

end Homfly.AnnulusStackSanity
