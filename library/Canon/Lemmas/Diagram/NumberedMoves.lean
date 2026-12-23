/-
Sequences of Reidemeister moves of plane diagrams that keep the numbering of the curves.
-/
import Canon.Lemmas.Diagram.PlaneMoveRelations

/-!
# Reidemeister moves with the numbering of the curves kept

A plane isotopy may carry the curves of a diagram onto the curves of another in any order
(`Diagram.PlaneDiagram.PlaneIsotopic`).  When the components of a link are followed one by one,
as along a movie of a surface, the isotopies must carry the `i`-th curve onto the `i`-th curve
(`Diagram.PlaneDiagram.NumberedIsotopic`); the Reidemeister moves keep the numbering by
themselves.

* `Diagram.PlaneDiagram.NumberedEquivalentWithin S D D'`: the diagrams are joined by a sequence
  of isotopies of the plane that keep the numbering of the curves and of Reidemeister moves of
  the oriented forms in `S`;
* it is an equivalence relation, monotone in `S`, and contains these isotopies and moves;
* `Diagram.PlaneDiagram.NumberedEquivalentWithin.orientedReidemeisterEquivalentWithin`,
  `Diagram.PlaneDiagram.NumberedEquivalentWithin.orientedReidemeisterEquivalent`: forgetting
  the numbering.
-/

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ} {S T : Set (Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool)}
  {D D' D'' : PlaneDiagram n}

/-- The diagram `D` can be transformed into the diagram `D'` by a finite sequence of isotopies
of the plane, each carrying the `i`-th curve onto the `i`-th curve for every `i`, and of
Reidemeister moves whose oriented forms belong to the set `S`, each move being applied in either
direction.  This is the relation `Diagram.PlaneDiagram.OrientedReidemeisterEquivalentWithin S`
with the numbering of the curves kept along the sequence. -/
def NumberedEquivalentWithin (S : Set (Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool))
    (D D' : PlaneDiagram n) : Prop :=
  Relation.EqvGen
    (fun E E' : PlaneDiagram n => E.NumberedIsotopic E' ∨ ∃ τ ∈ S, E.IsOrientedMove τ E') D D'

/-- Every diagram is related to itself. -/
theorem NumberedEquivalentWithin.refl
    (S : Set (Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool)) (D : PlaneDiagram n) :
    D.NumberedEquivalentWithin S D :=
  Relation.EqvGen.refl D

/-- Sequences of isotopies and moves that keep the numbering can be composed. -/
theorem NumberedEquivalentWithin.trans (h : D.NumberedEquivalentWithin S D')
    (h' : D'.NumberedEquivalentWithin S D'') : D.NumberedEquivalentWithin S D'' :=
  Relation.EqvGen.trans _ _ _ h h'

/-- Sequences of isotopies and moves that keep the numbering can be reversed. -/
theorem NumberedEquivalentWithin.symm (h : D.NumberedEquivalentWithin S D') :
    D'.NumberedEquivalentWithin S D :=
  Relation.EqvGen.symm _ _ h

/-- With more oriented forms allowed, more diagrams are related. -/
theorem NumberedEquivalentWithin.of_subset (hST : S ⊆ T) (h : D.NumberedEquivalentWithin S D') :
    D.NumberedEquivalentWithin T D' := by
  refine Relation.EqvGen.mono (fun E E' hstep => ?_) _ _ h
  rcases hstep with h1 | ⟨τ, hτ, h1⟩
  · exact Or.inl h1
  · exact Or.inr ⟨τ, hST hτ, h1⟩

/-- Diagrams that differ by an isotopy of the plane which keeps the numbering of the curves are
related. -/
theorem NumberedIsotopic.numberedEquivalentWithin (h : D.NumberedIsotopic D') :
    D.NumberedEquivalentWithin S D' :=
  Relation.EqvGen.rel _ _ (Or.inl h)

/-- Two diagrams of which the second is obtained from the first by a move of an oriented form in
`S`, applied forwards, are related. -/
theorem IsForwardMove.numberedEquivalentWithin
    {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool} (hτ : τ ∈ S)
    (h : IsForwardMove τ D D') : D.NumberedEquivalentWithin S D' :=
  Relation.EqvGen.rel _ _ (Or.inr ⟨τ, hτ, h.isOrientedMove⟩)

/-- Two diagrams that differ by a first move are related, if all oriented forms of the first move
are allowed. -/
theorem IsOmega1.numberedEquivalentWithin (hS : ∀ f : Bool × Bool, Sum.inl f ∈ S)
    (h : D.IsOmega1 D') : D.NumberedEquivalentWithin S D' := by
  rcases h with ⟨c, r, i, a, b, s, t, h⟩ | ⟨c, r, i, a, b, s, t, h⟩
  · obtain ⟨f, hf⟩ := h.exists_isForwardMove
    exact hf.numberedEquivalentWithin (hS f)
  · obtain ⟨f, hf⟩ := h.exists_isForwardMove
    exact (hf.numberedEquivalentWithin (hS f)).symm

/-- Two diagrams that differ by a second move are related, if all oriented forms of the second
move are allowed. -/
theorem IsOmega2.numberedEquivalentWithin (hS : ∀ f : Bool × Bool, Sum.inr (Sum.inl f) ∈ S)
    (h : D.IsOmega2 D') : D.NumberedEquivalentWithin S D' := by
  rcases h with ⟨c, r, i, j, a, b, a', b', p, q, h⟩ | ⟨c, r, i, j, a, b, a', b', p, q, h⟩
  · obtain ⟨f, hf⟩ := h.exists_isForwardMove
    exact hf.numberedEquivalentWithin (hS f)
  · obtain ⟨f, hf⟩ := h.exists_isForwardMove
    exact (hf.numberedEquivalentWithin (hS f)).symm

/-- **Forgetting the numbering.**  Diagrams related by isotopies that keep the numbering of the
curves and moves of the oriented forms in `S` are related by isotopies of the plane and moves of
these forms. -/
theorem NumberedEquivalentWithin.orientedReidemeisterEquivalentWithin
    (h : D.NumberedEquivalentWithin S D') : D.OrientedReidemeisterEquivalentWithin S D' := by
  refine Relation.EqvGen.mono (fun E E' hstep => ?_) _ _ h
  rcases hstep with h1 | h1
  · exact Or.inl h1.planeIsotopic
  · exact Or.inr h1

/-- Diagrams related by isotopies that keep the numbering of the curves and oriented moves are
oriented Reidemeister equivalent. -/
theorem NumberedEquivalentWithin.orientedReidemeisterEquivalent
    (h : D.NumberedEquivalentWithin S D') : D.OrientedReidemeisterEquivalent D' :=
  h.orientedReidemeisterEquivalentWithin.orientedReidemeisterEquivalent

end PlaneDiagram

end Diagram
