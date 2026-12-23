/-
The space obtained by identifying two points of a space.
-/
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Identifying two points of a space

For two points `p`, `q` of a topological space `X`, the space `X / (p ∼ q)` in which the two
points are one point, with the quotient topology, and the quotient map.  A marked surface is
glued at two of its marked points through this space.

* `BordismB.Pinch p q`: the space `X / (p ∼ q)`.
* `BordismB.pinchMap p q`: the quotient map `X → X / (p ∼ q)`.
-/

namespace BordismB

/-- The equivalence relation on `X` which identifies the two points `p` and `q` with each other
and no other points. -/
def pinchSetoid {X : Type*} (p q : X) : Setoid X where
  r x y := x = y ∨ (x = p ∧ y = q) ∨ (x = q ∧ y = p)
  iseqv :=
    ⟨fun _ => Or.inl rfl, by
      rintro x y (h | h | h)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨h.2, h.1⟩)
      · exact Or.inr (Or.inl ⟨h.2, h.1⟩), by
      rintro x y z (h | h | h) (h' | h' | h')
      · exact Or.inl (h.trans h')
      · exact Or.inr (Or.inl ⟨h.trans h'.1, h'.2⟩)
      · exact Or.inr (Or.inr ⟨h.trans h'.1, h'.2⟩)
      · exact Or.inr (Or.inl ⟨h.1, h'.symm.trans h.2⟩)
      · exact Or.inr (Or.inl ⟨h.1, h'.2⟩)
      · exact Or.inl (h.1.trans h'.2.symm)
      · exact Or.inr (Or.inr ⟨h.1, h'.symm.trans h.2⟩)
      · exact Or.inl (h.1.trans h'.2.symm)
      · exact Or.inr (Or.inr ⟨h.1, h'.2⟩)⟩

/-- The space `X / (p ∼ q)` obtained from the space `X` by identifying the two points `p` and
`q`: the quotient of `X` by this identification, with the quotient topology. -/
abbrev Pinch {X : Type*} (p q : X) : Type _ :=
  Quotient (pinchSetoid p q)

/-- The natural map `X → X / (p ∼ q)` onto the space in which the two points `p` and `q` are one
point: the quotient map. -/
def pinchMap {X : Type*} [TopologicalSpace X] (p q : X) : C(X, Pinch p q) :=
  ⟨Quotient.mk _, continuous_quotient_mk'⟩

/-- The two points have the same image in the space in which they are identified. -/
theorem pinchMap_left_eq_right {X : Type*} [TopologicalSpace X] (p q : X) :
    pinchMap p q p = pinchMap p q q :=
  Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- Two points of `X` have the same image in `X / (p ∼ q)` exactly when they are equal or are
the two points `p` and `q`. -/
theorem pinchMap_eq_iff {X : Type*} [TopologicalSpace X] (p q x y : X) :
    pinchMap p q x = pinchMap p q y ↔ x = y ∨ (x = p ∧ y = q) ∨ (x = q ∧ y = p) :=
  Quotient.eq (r := pinchSetoid p q)

end BordismB
