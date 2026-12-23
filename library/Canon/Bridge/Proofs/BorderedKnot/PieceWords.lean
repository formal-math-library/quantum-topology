/-
Two diagrams of one knot have words of pieces joined by moves.
-/
import Canon.Bridge.Proofs.BorderedKnot.SlabWordLink
import Canon.Lemmas.BorderedKnot.Invariance.Topology.CutInvariance
import Canon.Lemmas.BorderedKnot.Invariance.Topology.LinkedDiagrams

/-!
# The moves between two diagrams of one knot

The morphisms of the slab words of two diagrams of one knot differ by curls at the marked
minimum, so the pieces above the marked minima are joined by moves of marked diagrams.

## Main results

* `BorderedKnot.MarkedSlicedDiagram.markedEquiv_pieces_of_isDiagramOf`: the pieces are joined.
-/

open scoped Manifold
open Autonomous.WordCat

namespace BorderedKnot.MarkedSlicedDiagram

/-- **Diagrams of one knot have pieces joined by moves of marked diagrams.** -/
theorem markedEquiv_pieces_of_isDiagramOf
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {D D' : MarkedSlicedDiagram} (hD : D.IsDiagramOf K) (hD' : D'.IsDiagramOf K) :
    MarkedEquiv D.pieces D'.pieces := by
  obtain ⟨a, W, hW, hWp⟩ := D.exists_slabWord_eq_cons
  obtain ⟨b, V, hV, hVp⟩ := D'.exists_slabWord_eq_cons
  obtain ⟨k, hp, e⟩ := exists_ofWord_twist_eq hD hD' hW
  have hW' : IsPath [] (⟨[], .cup a, []⟩ :: W) [] := hW ▸ D.isPath_slabWord
  have hV' : IsPath [] (⟨[], .cup b, []⟩ :: V) [] := hV ▸ D'.isPath_slabWord
  have h := markedEquiv_of_ofWord_eq hW'.2 hV' hp (hV ▸ D'.isLinked_slabWord)
    ((TangleB.RibbonCat.ofWord_congr hV.symm hV' D'.isPath_slabWord).trans e)
  simpa [piecesOf, hWp, hVp] using h

end BorderedKnot.MarkedSlicedDiagram
