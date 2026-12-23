import Canon.GroupTheory.OrderableGroup
import Mathlib.Algebra.Group.Basic

/-!
# The cone order and the positive cone without hypotheses

The cone order is defined for every subset of a group and the positive cone for every relation
on it. The two facts below hold at that generality: the subset is recovered from its cone
order, and the cone order of the positive cone of a relation compares `g` and `h` through
`g⁻¹ * h`.
-/

namespace Group.WideningProbe

variable {G : Type*} [Group G]

/-- For any subset `P` of a group, positive cone or not, the elements above `1` in the cone
order of `P` are the elements of `P`. -/
theorem positiveCone_coneOrder_of_any_set (P : Set G) : positiveCone (ConeOrder P) = P :=
  Set.ext fun g => by
    change (1 : G)⁻¹ * g ∈ P ↔ g ∈ P
    rw [inv_one, one_mul]

/-- For any relation `r` on a group, left ordering or not, `g` is below `h` in the cone order
of the positive cone of `r` exactly when `g⁻¹ * h` is above `1` for `r`. -/
theorem coneOrder_positiveCone_of_any_rel (r : G → G → Prop) (g h : G) :
    ConeOrder (positiveCone r) g h ↔ r 1 (g⁻¹ * h) :=
  Iff.rfl

end Group.WideningProbe
