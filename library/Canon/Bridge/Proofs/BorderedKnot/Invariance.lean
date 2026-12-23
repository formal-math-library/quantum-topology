/-
Invariance of the Kauffman-state homology, from the moves of pieces.
-/
import Canon.BorderedKnot.Statements
import Canon.Bridge.Proofs.BorderedKnot.PieceWords
import Canon.Lemmas.BorderedKnot.Invariance.Closing
import Canon.Lemmas.BorderedKnot.Invariance.Words

/-!
# Invariance of the Kauffman-state homology

Diagrams of one knot have words of pieces joined by moves, the crossing above the marked minimum
keeps the homology, and so does every move of pieces that gives equivalent products.

## Main results

* `BorderedKnot.exists_homologyIso_of_isInvariantMove`: invariance once the moves of pieces give
  equivalent products.
-/

open scoped Manifold

namespace BorderedKnot

/-- **Invariance from the moves of pieces.** -/
theorem exists_homologyIso_of_isInvariantMove
    (hmove : ∀ x y, PieceMove x y → IsInvariantMove x y)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (D D' : MarkedSlicedDiagram) (hD : D.IsDiagramOf K) (hD' : D'.IsDiagramOf K) :
    ∃ e : D.complex.extendScalars.homology ≃ₗ[UVRing] D'.complex.extendScalars.homology,
      BigradedUVComplex.IsHomologyIso e :=
  MarkedSlicedDiagram.hasIsoHomology_complex_of_markedEquiv hmove hasIsoHomology_closing
    (MarkedSlicedDiagram.markedEquiv_pieces_of_isDiagramOf hD hD')

end BorderedKnot
