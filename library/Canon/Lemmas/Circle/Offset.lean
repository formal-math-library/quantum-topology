/-
Offsets between points of the unit circle.
-/
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Offsets on the circle

The offset of `y` from `x` is the length in `[0, 1)` of the positively oriented arc from `x` to
`y` on the circle `ℝ/ℤ`.
-/

noncomputable section

namespace UnitAddCircle

open Set

/-- The offset of `y` from `x`: the number `t ∈ [0, 1)` with `x + t = y`. -/
def offset (x y : UnitAddCircle) : ℝ := (AddCircle.equivIco 1 0 (y - x) : ℝ)

variable {x y z : UnitAddCircle} {t u : ℝ}

theorem offset_nonneg (x y : UnitAddCircle) : 0 ≤ offset x y :=
  (AddCircle.equivIco 1 0 (y - x)).2.1

theorem offset_lt_one (x y : UnitAddCircle) : offset x y < 1 := by
  simpa [offset] using (AddCircle.equivIco 1 0 (y - x)).2.2

theorem add_offset (x y : UnitAddCircle) : x + ↑(offset x y) = y := by
  rw [offset, AddCircle.coe_equivIco, add_sub_cancel]

theorem offset_eq (ht₀ : 0 ≤ t) (ht₁ : t < 1) (h : x + ↑t = y) : offset x y = t := by
  subst h
  rw [offset, add_sub_cancel_left, AddCircle.equivIco_coe_eq (by simp [ht₀, ht₁])]

theorem offset_add (ht₀ : 0 ≤ t) (ht₁ : t < 1) : offset x (x + ↑t) = t :=
  offset_eq ht₀ ht₁ rfl

@[simp]
theorem offset_self (x : UnitAddCircle) : offset x x = 0 :=
  offset_eq le_rfl one_pos (by simp)

theorem offset_eq_zero_iff : offset x y = 0 ↔ y = x :=
  ⟨fun h => by rw [← add_offset x y, h]; simp, fun h => by rw [h, offset_self]⟩

theorem offset_pos (h : y ≠ x) : 0 < offset x y :=
  (offset_nonneg x y).lt_of_ne fun e => h (offset_eq_zero_iff.1 e.symm)

theorem offset_injective (x : UnitAddCircle) : Function.Injective (offset x) := fun y z h => by
  rw [← add_offset x y, h, add_offset]

theorem coe_add_one (t : ℝ) : ((t + 1 : ℝ) : UnitAddCircle) = t :=
  AddCircle.coe_add_period 1 t

theorem coe_sub_one (t : ℝ) : ((t - 1 : ℝ) : UnitAddCircle) = t := by
  conv_rhs => rw [← sub_add_cancel t 1, coe_add_one]

theorem add_coe_add (x : UnitAddCircle) (t u : ℝ) : x + ↑t + ↑u = x + ↑(t + u) := by
  rw [AddCircle.coe_add]; abel

/-- Offsets from two base points differ by the offset between these where nothing wraps. -/
theorem offset_add_left (h : t ≤ offset x y) (ht : 0 ≤ t) :
    offset (x + ↑t) y = offset x y - t := by
  refine offset_eq (by linarith) (by linarith [offset_lt_one x y]) ?_
  rw [add_coe_add, add_sub_cancel, add_offset]

/-- Offsets from a later base point wrap around for earlier points. -/
theorem offset_add_left_of_lt (h : offset x y < t) (ht : t < 1) :
    offset (x + ↑t) y = offset x y - t + 1 := by
  refine offset_eq (by linarith [offset_nonneg x y]) (by linarith) ?_
  rw [add_coe_add, ← add_assoc, add_sub_cancel, coe_add_one, add_offset]

theorem continuous_add_coe (x : UnitAddCircle) : Continuous fun t : ℝ => x + (t : UnitAddCircle) :=
  continuous_const.add (AddCircle.continuous_mk' 1)

end UnitAddCircle
