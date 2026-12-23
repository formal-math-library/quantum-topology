import Canon.AlgebraicTopology.TQFT.OpenClosed.Basic.Widening.PantsOrientation

/-!
The three boundary circles of the planar pants, as maps of the unit circle.
-/

open Set Topology Function

noncomputable section

universe u

namespace OpenClosedPants

/-- The unit circle lies in the pants. -/
theorem outer_mem (z : Circle) : (z : ℂ) ∈ Pants := by
  have h := Circle.norm_coe z
  have t1 := norm_sub_norm_le (z : ℂ) (1 / 2)
  have t2 := norm_sub_norm_le (z : ℂ) (-(1 / 2))
  rw [sub_neg_eq_add] at t2
  have n1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have n2 : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by norm_num
  exact ⟨h.le, by linarith, by linarith⟩

/-- The outer circle `z ↦ z` of the pants. -/
def outerCirc (z : Circle) : PantsU.{u} := ULift.up ⟨(z : ℂ), outer_mem z⟩

/-- The centres `1/2`, `-1/2` of the inner circles. -/
def centre (i : Fin 2) : ℂ := if i = 0 then 1 / 2 else -(1 / 2)

/-- The centres are `±1/2`. -/
theorem centre_cases (i : Fin 2) : centre i = 1 / 2 ∨ centre i = -(1 / 2) := by
  unfold centre
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `‖z / 4‖ = 1/4` on the unit circle. -/
theorem norm_quarter_circle (z : Circle) : ‖(z : ℂ) / 4‖ = 1 / 4 := by
  rw [norm_div, Circle.norm_coe]; norm_num

/-- The inner circles lie in the pants. -/
theorem inner_mem (i : Fin 2) (z : Circle) : centre i + (z : ℂ) / 4 ∈ Pants :=
  mem_pants_of_centre (centre_cases i) (by rw [add_sub_cancel_left, norm_quarter_circle])
    (by rw [add_sub_cancel_left, norm_quarter_circle]; norm_num)

/-- The inner circle `z ↦ c + z/4` of the pants about the centre `c = ±1/2`. -/
def innerCirc (i : Fin 2) (z : Circle) : PantsU.{u} :=
  ULift.up ⟨centre i + (z : ℂ) / 4, inner_mem i z⟩

/-- The outer circle is continuous. -/
theorem continuous_outerCirc : Continuous outerCirc.{u} :=
  continuous_uliftUp.comp (continuous_subtype_val.subtype_mk outer_mem)

/-- The inner circles are continuous. -/
theorem continuous_innerCirc (i : Fin 2) : Continuous (innerCirc.{u} i) :=
  continuous_uliftUp.comp ((continuous_const.add (continuous_subtype_val.div_const _)).subtype_mk
    (inner_mem i))

end OpenClosedPants
