/-
The vertical projection of a link is determined by the link.
-/
import Canon.Diagram.Projection
import Canon.Lemmas.Diagram.PlaneCrossings

/-!
# A link has at most one vertical projection

`Diagram.PlaneDiagram.IsProjectionOf.diagram_eq`: two plane diagrams that are the vertical
projection of the same parametrized link are equal, curves and overcrossings.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-- A link has at most one vertical projection: two plane diagrams that are both the vertical
projection of the same parametrized link are equal. -/
theorem IsProjectionOf.diagram_eq {D D' : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) (h' : D'.IsProjectionOf L) : D = D' := by
  have hfun : ∀ i t, D i t = D' i t := fun i t => (h.1 i t).trans (h'.1 i t).symm
  refine ext hfun fun i s => ?_
  constructor
  · intro ho
    obtain ⟨j, t, h1, h2⟩ := D.isOver_crossing ho
    have h1' : D' i s = D' j t := by rw [← hfun, ← hfun, h1]
    exact (h'.2 i j s t h1' h2).2 ((h.2 i j s t h1 h2).1 ho)
  · intro ho
    obtain ⟨j, t, h1, h2⟩ := D'.isOver_crossing ho
    have h1' : D i s = D j t := by rw [hfun, hfun, h1]
    exact (h.2 i j s t h1' h2).2 ((h'.2 i j s t h1 h2).1 ho)

/-- The crossings of the vertical projection of a link are the points of the plane over which the
link passes twice. -/
theorem IsProjectionOf.mem_crossings_iff {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ D.crossings ↔
      ∃ i j s t, vertProj (L i s) = p ∧ vertProj (L j t) = p ∧ ¬ SameParam i j s t := by
  simp only [crossings, Set.mem_ofPred_eq, h.1]

end PlaneDiagram

end Diagram
