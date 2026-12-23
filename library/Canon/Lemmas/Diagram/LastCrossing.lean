/-
The darts of a diagram with one crossing more: the last crossing apart from the others.
-/
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Sum.Basic
import Mathlib.Data.Fin.Basic

/-!
# The last crossing of a diagram

The darts of a diagram with `n + 1` crossings and end points in `B` are the darts of the first
`n` crossings with the end points, and the four darts of the last crossing.  A pairing of the
former and a pairing of the latter give a pairing of all of them (`Diagram.extendEdge`): the code
of the diagram with one more crossing, not yet joined to the rest.

## Main definitions

* `Diagram.splitLastCrossing`, `Diagram.joinLastCrossing`, `Diagram.lastCrossingEquiv`: the darts
  of the last crossing apart from the other points.
* `Diagram.extendEdge`: a pairing extended by a pairing of the four darts of a new crossing.
-/

namespace Diagram

variable {n : ℕ} {B : Type*}

/-- Separating the darts of the last of `n + 1` crossings from the other points of a diagram with
end points in `B`. -/
def splitLastCrossing : (Fin (n + 1) × ZMod 4) ⊕ B → ((Fin n × ZMod 4) ⊕ B) ⊕ ZMod 4
  | Sum.inl (c, i) => if h : c.val < n then Sum.inl (Sum.inl (⟨c.val, h⟩, i)) else Sum.inr i
  | Sum.inr b => Sum.inl (Sum.inr b)

/-- The inverse of `splitLastCrossing`. -/
def joinLastCrossing : ((Fin n × ZMod 4) ⊕ B) ⊕ ZMod 4 → (Fin (n + 1) × ZMod 4) ⊕ B
  | Sum.inl (Sum.inl (c, i)) => Sum.inl (c.castSucc, i)
  | Sum.inl (Sum.inr b) => Sum.inr b
  | Sum.inr i => Sum.inl (Fin.last n, i)

/-- Joining after separating gives back the point. -/
theorem joinLastCrossing_splitLastCrossing (x : (Fin (n + 1) × ZMod 4) ⊕ B) :
    joinLastCrossing (splitLastCrossing x) = x := by
  rcases x with ⟨c, i⟩ | b
  · by_cases h : c.val < n
    · simp [splitLastCrossing, joinLastCrossing, h]
    · have hc : c = Fin.last n := Fin.ext (by have := c.isLt; simp only [Fin.val_last]; omega)
      simp [splitLastCrossing, joinLastCrossing, hc]
  · rfl

/-- Separating after joining gives back the point. -/
theorem splitLastCrossing_joinLastCrossing (y : ((Fin n × ZMod 4) ⊕ B) ⊕ ZMod 4) :
    splitLastCrossing (joinLastCrossing y) = y := by
  rcases y with (⟨c, i⟩ | b) | i
  · simp [splitLastCrossing, joinLastCrossing]
  · rfl
  · simp [splitLastCrossing, joinLastCrossing]

/-- The darts of a diagram with `n + 1` crossings and end points in `B`, as the darts of the
first `n` crossings with the end points, and the four darts of the last crossing. -/
def lastCrossingEquiv : ((Fin n × ZMod 4) ⊕ B) ⊕ ZMod 4 ≃ (Fin (n + 1) × ZMod 4) ⊕ B :=
  ⟨joinLastCrossing, splitLastCrossing, splitLastCrossing_joinLastCrossing,
    joinLastCrossing_splitLastCrossing⟩

/-- The pairing of the points of a diagram with one crossing more, the last one, whose four darts
are paired among themselves by `κ`, while the other points are paired by `σ`. -/
def extendEdge (σ : (Fin n × ZMod 4) ⊕ B → (Fin n × ZMod 4) ⊕ B) (κ : ZMod 4 → ZMod 4)
    (x : (Fin (n + 1) × ZMod 4) ⊕ B) : (Fin (n + 1) × ZMod 4) ⊕ B :=
  joinLastCrossing (Sum.map σ κ (splitLastCrossing x))

/-- The extension of an involution by an involution is an involution. -/
theorem extendEdge_extendEdge {σ : (Fin n × ZMod 4) ⊕ B → (Fin n × ZMod 4) ⊕ B}
    {κ : ZMod 4 → ZMod 4} (h : ∀ x, σ (σ x) = x) (hκ : ∀ i, κ (κ i) = i)
    (x : (Fin (n + 1) × ZMod 4) ⊕ B) : extendEdge σ κ (extendEdge σ κ x) = x := by
  unfold extendEdge
  rw [splitLastCrossing_joinLastCrossing]
  rcases hx : splitLastCrossing x with y | i
  · simp only [Sum.map_inl, h]
    rw [← hx, joinLastCrossing_splitLastCrossing]
  · simp only [Sum.map_inr, hκ]
    rw [← hx, joinLastCrossing_splitLastCrossing]

/-- The extension of a map without fixed points by a map without fixed points has no fixed
points. -/
theorem extendEdge_ne {σ : (Fin n × ZMod 4) ⊕ B → (Fin n × ZMod 4) ⊕ B}
    {κ : ZMod 4 → ZMod 4} (h : ∀ x, σ x ≠ x) (hκ : ∀ i, κ i ≠ i)
    (x : (Fin (n + 1) × ZMod 4) ⊕ B) : extendEdge σ κ x ≠ x := by
  unfold extendEdge
  intro hx
  have h' := congrArg splitLastCrossing hx
  rw [splitLastCrossing_joinLastCrossing] at h'
  rcases hy : splitLastCrossing x with y | i
  · rw [hy] at h'
    simp only [Sum.map_inl, Sum.inl.injEq] at h'
    exact h y h'
  · rw [hy] at h'
    simp only [Sum.map_inr, Sum.inr.injEq] at h'
    exact hκ i h'

end Diagram
