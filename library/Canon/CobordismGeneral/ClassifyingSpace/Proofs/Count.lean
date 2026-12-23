import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting a group with one element besides the unit

The fundamental group of the classifying space of framed bordisms has two elements as soon as
one loop is not trivial and every loop is trivial or equal to one fixed loop.

## Main results

* `CobordismGeneral.card_eq_two_of_forall_eq_one_or_eq`
-/

namespace CobordismGeneral

/-- A type with a unit in which every element is the unit or one other element has exactly two
elements when some element is not the unit. -/
theorem card_eq_two_of_forall_eq_one_or_eq {G : Type*} [One G] {η : G}
    (h : ∀ g : G, g = 1 ∨ g = η) (hne : ∃ g : G, g ≠ 1) : Nat.card G = 2 := by
  obtain ⟨g, hg⟩ := hne
  exact (Nat.card_eq_two_iff' 1).2 ⟨g, hg, fun x hx =>
    ((h x).resolve_left hx).trans ((h g).resolve_left hg).symm⟩

end CobordismGeneral
