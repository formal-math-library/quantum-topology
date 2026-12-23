/-
Moves keep the knot, so a state reached from a diagram of the unknot presents the unknot.
-/
import Canon.Diagram.MoveBound.Proofs.Simplifies
import Canon.Knot.Standard
import Canon.Lemmas.Diagram.MoveLink
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.PicturedKnot

/-!
# The grid diagrams met from a diagram of the unknot

Reidemeister steps and isotopies of the plane keep the knot of a diagram, so a grid diagram
pictured by a diagram to which a diagram of the unknot simplifies presents the unknot.

## Main results

* `LowDimensionalTopology.SimplifiesWithin.isDiagramOf`
* `LowDimensionalTopology.GridJoin.presents_unknot_of_simplifiesWithin`

This file contains auxiliary lemmas only.
-/

open Diagram

open scoped Manifold

namespace LowDimensionalTopology

/-- Simplifications keep the knot of a diagram. -/
theorem SimplifiesWithin.isDiagramOf {m B : ℕ} {D D' : PlaneDiagram 1}
    (h : SimplifiesWithin m B D D')
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hD : D.IsDiagramOf K) : D'.IsDiagramOf K := by
  obtain ⟨a, -, E, h₀, hs, -, hl⟩ := h
  refine hl.isDiagramOf ?_
  have : ∀ i, (E i).IsDiagramOf K := by
    intro i
    induction i using Fin.induction with
    | zero => rwa [h₀]
    | succ i ih =>
      obtain ⟨F, F', h1, h2, h3⟩ := hs i
      exact h3.isDiagramOf ((h2.isDiagramOf_iff K).1 (h1.isDiagramOf ih))
  exact this _

/-- A grid diagram pictured by a simplification of a diagram of the unknot presents the unknot. -/
theorem GridJoin.presents_unknot_of_simplifiesWithin {n m B : ℕ} {G : Grid.Diagram n}
    {D D' : PlaneDiagram 1} (hD : D.IsDiagramOf Knot.unknot) (h : SimplifiesWithin m B D D')
    (hG : GridPicture.IsPictured G D') : G.Presents Knot.unknot.toSphere :=
  hG.presents (h.isDiagramOf hD)

end LowDimensionalTopology
