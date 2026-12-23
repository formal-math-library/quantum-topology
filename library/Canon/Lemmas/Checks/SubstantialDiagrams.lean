/-
Substantial Jacobi diagrams by their connected components.
-/
import Canon.FiniteTypeFoundations.JacobiCategory.Parts
import Canon.Lemmas.Jacobi.Linked

/-!
# Struts as components of a Jacobi diagram

A strut of a uni-trivalent graph is a component without trivalent vertices.  Such a component is an
edge between two legs, and every edge between two legs is one.  So a coloured graph is substantial
for a set of colours exactly when each of its struts has an end whose colour is not in the set.

## Main results

* `Checks.SubstantialDiagrams.linked_iff_of_pair_eq`: an edge between two legs is a component.
* `Checks.SubstantialDiagrams.not_linked_inl_iff`: a component without trivalent vertices is an edge
  between two legs.
* `Checks.SubstantialDiagrams.isSubstantial_iff`: substantial graphs by their components.
-/

open Jacobi FiniteTypeFoundations

namespace Checks.SubstantialDiagrams

variable {V L C : Type} {D : Diagram V L}

/-- The component of a leg whose edge ends at another leg consists of these two legs. -/
theorem linked_iff_of_pair_eq {l l' : L} (h : D.pair (Sum.inr l) = Sum.inr l') (a : V ⊕ L) :
    D.Linked (Sum.inr l) a ↔ a = Sum.inr l ∨ a = Sum.inr l' := by
  refine ⟨fun ha => ?_, ?_⟩
  · have h' : D.pair (Sum.inr l') = Sum.inr l := by rw [← h, D.pair_pair]
    induction ha with
    | refl => exact Or.inl rfl
    | tail _ hab ih =>
      obtain ⟨x, hx, rfl⟩ := hab
      rcases x with ⟨v, i⟩ | m
      · rcases ih with rfl | rfl <;> cases hx
      · rcases ih with rfl | rfl <;> cases hx
        · exact Or.inr (by rw [h]; rfl)
        · exact Or.inl (by rw [h']; rfl)
  · rintro (rfl | rfl)
    · exact Diagram.Linked.refl D _
    · have hp := D.linked_pair (Sum.inr l)
      rwa [h] at hp

/-- The component of a leg has no trivalent vertex exactly when the edge of the leg ends at another
leg. -/
theorem not_linked_inl_iff {l : L} :
    (∀ v, ¬ D.Linked (Sum.inr l) (Sum.inl v)) ↔ ∃ l', D.pair (Sum.inr l) = Sum.inr l' := by
  refine ⟨fun h => ?_, fun ⟨l', h⟩ v hv => ?_⟩
  · rcases hx : D.pair (Sum.inr l) with ⟨v, i⟩ | l'
    · have hp := D.linked_pair (Sum.inr l)
      rw [hx] at hp
      exact absurd hp (h v)
    · exact ⟨l', rfl⟩
  · simpa using (linked_iff_of_pair_eq h _).1 hv

/-- A coloured graph is substantial for the colours `T` exactly when every component without
trivalent vertices has a leg whose colour is not in `T`. -/
theorem isSubstantial_iff {T : Set C} {col : L → C} :
    DiagramSpace.IsSubstantial T D col ↔ ∀ l, (∀ v, ¬ D.Linked (Sum.inr l) (Sum.inl v)) →
      ∃ l', D.Linked (Sum.inr l) (Sum.inr l') ∧ col l' ∉ T := by
  refine ⟨fun h l hl => ?_, fun h l l' hl hT => ?_⟩
  · obtain ⟨l', hl'⟩ := not_linked_inl_iff.1 hl
    rcases not_and_or.1 (h l l' hl') with hc | hc
    · exact ⟨l, Diagram.Linked.refl D _, hc⟩
    · exact ⟨l', (linked_iff_of_pair_eq hl' _).2 (Or.inr rfl), hc⟩
  · obtain ⟨m, hm, hc⟩ := h l (not_linked_inl_iff.2 ⟨l', hl⟩)
    rcases (linked_iff_of_pair_eq hl _).1 hm with e | e <;> cases e
    · exact hc hT.1
    · exact hc hT.2

end Checks.SubstantialDiagrams
