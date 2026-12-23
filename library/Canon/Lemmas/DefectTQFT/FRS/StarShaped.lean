/-
Open star-shaped sets with continuous radius are homeomorphic to the whole space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Star-shaped open sets

If the radius `R` depends only on the direction, is bounded below by a positive constant and
above, and is continuous away from the origin, the set `‖x‖ < R x` is homeomorphic to the space.

## Main results

* `DefectTQFT.StarShaped.homeomorph`: the homeomorphism.
-/

open Set Filter Topology

noncomputable section

namespace DefectTQFT.StarShaped

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : E → ℝ} {a b : ℝ}

/-- The radial stretch of a star-shaped set onto the space. -/
def stretch (R : E → ℝ) (x : E) : E := (R x - ‖x‖)⁻¹ • x

/-- The radial shrinking of the space onto a star-shaped set. -/
def shrink (R : E → ℝ) (y : E) : E := (R y / (1 + ‖y‖)) • y

theorem shrink_mem (ha : 0 < a) (hR : ∀ x, a ≤ R x)
    (hinv : ∀ x, ∀ t : ℝ, 0 < t → R (t • x) = R x) (y : E) :
    ‖shrink R y‖ < R (shrink R y) := by
  have h0 : 0 < R y := ha.trans_le (hR y)
  have h1 : (0 : ℝ) < 1 + ‖y‖ := by positivity
  rw [shrink, hinv y _ (div_pos h0 h1), norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h0 h1),
    div_mul_eq_mul_div, div_lt_iff₀ h1]
  nlinarith [norm_nonneg y]

theorem continuousAt_shrink (hR : ∀ x, a ≤ R x) (hb : ∀ x, R x ≤ b) (ha : 0 < a)
    (hc : ContinuousOn R {0}ᶜ) (y : E) : ContinuousAt (shrink R) y := by
  rcases eq_or_ne y 0 with rfl | hy
  · have h : Tendsto (shrink R) (𝓝 0) (𝓝 0) := by
      refine squeeze_zero_norm (a := fun x => b * ‖x‖) (fun x => ?_)
        (by simpa using (continuous_norm.const_mul b).tendsto (0 : E))
      have h0 : 0 ≤ R x := ha.le.trans (hR x)
      have h1 : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
      rw [shrink, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 (by linarith))]
      exact mul_le_mul_of_nonneg_right ((div_le_self h0 h1).trans (hb x)) (norm_nonneg x)
    simpa [ContinuousAt, shrink] using h
  · exact (((hc.continuousAt (isOpen_compl_singleton.mem_nhds hy)).div (by fun_prop)
      (by positivity)).smul continuousAt_id)

theorem continuousAt_stretch (hR : ∀ x, a ≤ R x) (ha : 0 < a) (hc : ContinuousOn R {0}ᶜ)
    {x : E} (hx : ‖x‖ < R x) : ContinuousAt (stretch R) x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have h : Tendsto (stretch R) (𝓝 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun x => (a / 2)⁻¹ * ‖x‖) ?_
        (by simpa using (continuous_norm.const_mul (a / 2)⁻¹).tendsto (0 : E))
      filter_upwards [(continuous_norm.tendsto (0 : E)).eventually
        (gt_mem_nhds (show ‖(0 : E)‖ < a / 2 by simpa using half_pos ha))] with z hz
      have h1 : a / 2 ≤ R z - ‖z‖ := by linarith [hR z]
      rw [stretch, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) h1) (norm_nonneg z)
    simpa [ContinuousAt, stretch] using h
  · exact (((hc.continuousAt (isOpen_compl_singleton.mem_nhds hx0)).sub (by fun_prop)).inv₀
      (sub_pos.2 hx).ne').smul continuousAt_id

/-- A star-shaped set with radius continuous away from the origin is homeomorphic to the
space. -/
def homeomorph (ha : 0 < a) (hR : ∀ x, a ≤ R x) (hb : ∀ x, R x ≤ b) (hc : ContinuousOn R {0}ᶜ)
    (hinv : ∀ x, ∀ t : ℝ, 0 < t → R (t • x) = R x) : {x | ‖x‖ < R x} ≃ₜ E where
  toFun x := stretch R x
  invFun y := ⟨shrink R y, shrink_mem ha hR hinv y⟩
  left_inv x := Subtype.ext <| by
    have h : 0 < R x.1 - ‖x.1‖ := sub_pos.2 x.2
    have h0 : 0 < R x.1 := ha.trans_le (hR x.1)
    show shrink R (stretch R x.1) = x.1
    rw [shrink, stretch, hinv _ _ (inv_pos.2 h), norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 h), smul_smul]
    convert one_smul ℝ x.1 using 2
    field_simp
    ring
  right_inv y := by
    have h0 : 0 < R y := ha.trans_le (hR y)
    have h1 : (0 : ℝ) < 1 + ‖y‖ := by positivity
    show stretch R (shrink R y) = y
    rw [stretch, shrink, hinv _ _ (div_pos h0 h1), norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos h0 h1), smul_smul]
    convert one_smul ℝ y using 2
    field_simp
    ring_nf
  continuous_toFun := continuous_iff_continuousAt.2 fun x =>
    (continuousAt_stretch hR ha hc x.2).comp continuous_subtype_val.continuousAt
  continuous_invFun :=
    (continuous_iff_continuousAt.2 (continuousAt_shrink hR hb ha hc)).subtype_mk _

end DefectTQFT.StarShaped

end
