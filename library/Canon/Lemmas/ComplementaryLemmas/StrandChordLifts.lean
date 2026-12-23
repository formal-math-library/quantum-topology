import Canon.Lemmas.StrandChord.Lifts

/-!
# Liftings of a stack of chord diagrams

The liftings of a stack of two chord diagrams along a map of strands are the stacks of their
liftings.
-/

namespace ComplementaryLemmas

open StrandChord StrandChord.Diagram

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]

/-- The liftings of a stack are the stacks of the liftings of the two diagrams. -/
theorem lifts_stack (f : κ → Option ι) (D E : Diagram ι) :
    lifts f (stack D E) = (lifts f D ×ˢ lifts f E).map fun p => stack p.1 p.2 := by
  have hs {α : Type _} (s : Finset α) (g : α → Diagram κ) :
      ∑ x ∈ s, ({g x} : Multiset (Diagram κ)) = s.val.map g :=
    (congrArg Multiset.sum (Multiset.map_map _ g s.val).symm).trans
      (Multiset.sum_map_singleton (s.val.map g))
  have h := sum_rawLifts_mul f D E fun F => ({F} : Multiset (Diagram κ))
  rw [hs] at h
  refine h.trans ?_
  simp only [hs, lifts]
  change ((rawLifts f D.chords).val.map fun A => (rawLifts f E.chords).val.map fun B =>
    ofRaw A * ofRaw B).sum = ((((rawLifts f D.chords).val.map ofRaw).bind fun a =>
      ((rawLifts f E.chords).val.map ofRaw).map (Prod.mk a))).map fun p => stack p.1 p.2
  simp only [Multiset.map_bind, Multiset.map_map, Multiset.bind_map]
  rfl

end ComplementaryLemmas
