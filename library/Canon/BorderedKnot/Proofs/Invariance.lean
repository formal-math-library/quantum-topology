/-
Proof of the invariance of the Kauffman-state homology.
-/
import Canon.BorderedKnot.Statements
import Canon.Bridge.Proofs.BorderedKnot.PieceWords
import Canon.Lemmas.BorderedKnot.Assembly.Defined
import Canon.Lemmas.BorderedKnot.Invariance.CrossingCertificates
import Canon.Lemmas.BorderedKnot.Invariance.FarCrossings.Move
import Canon.Lemmas.BorderedKnot.Invariance.FarMaximum
import Canon.Lemmas.BorderedKnot.Invariance.MaximumCurl
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.Comparison
import Canon.Lemmas.BorderedKnot.Invariance.Minimum.MaximumFirst
import Canon.Lemmas.BorderedKnot.Invariance.MinimumFirstCrossingMove
import Canon.Lemmas.BorderedKnot.Invariance.OtherMoves
import Canon.Lemmas.BorderedKnot.Invariance.TridentMax
import Canon.Lemmas.FurtherNotions.BigradedHomotopy
import Canon.Lemmas.StatementNotions.BorderedKnot.ClosingMove
import Canon.Lemmas.StatementNotions.BorderedKnot.HomologyIso
import Canon.Lemmas.StatementNotions.BorderedKnot.IntegralGradings

/-!
# The Kauffman-state homology is a knot invariant

The proof of the invariance statement.
-/

open scoped Manifold

namespace BorderedKnot

open Diagram

set_option maxSynthPendingDepth 3

/-- Invariance of the Kauffman-state homology.

Route: two diagrams of one knot have slab words with one morphism of the presented ribbon category
up to curls at the marked minimum, and cutting that morphism open there joins their words of pieces
by moves (`markedEquiv_pieces_of_isDiagramOf`).  Each move of pieces gives equivalent products.  For
crossings these are the cancellation and the braid relation (`isInvariantMove_crossingCancel`,
`isInvariantMove_crossingBraid`), at a maximum the trident and the curl
(`isInvariantMove_tridentMax`, `isInvariantMove_curl`), and for distant pieces the changes of height
(`isInvariantMove_crossings_far`, `isInvariantMove_crossing_cap`, `isInvariantMove_cap_crossing`,
`isInvariantMove_cap_cap`); tensor products are bracketed anew by `box_assoc_of_chains`.  Moves with
minima follow from the step of a minimum and from four at the first minimum
(`isInvariantMove_of_basicMove`): it cancels a maximum (`isInvariantMove_zigFirst`), and a crossing,
a second minimum or a maximum passes it (`isInvariantMove_crossingFirst`,
`isInvariantMove_twoMinima`, `isInvariantMove_maximumFirst`).  Equivalent products, and the crossing
above the marked minimum, keep the complex over `F[U]` up to homotopy
(`homotopyEquivalent_complex_of_markedEquiv`), so the homologies are isomorphic
(`HomotopyEquivalent.exists_isHomologyIso`).  The coefficients over `F[v]`
are even because all generators of a diagram lie over the middle interval
(`vComplex_isComplex_and_expand`), so the homotopy equivalence extends to `F[v]`
(`FurtherNotions.homotopyEquivalent_of_restrictToSquare`), and the gradings are integral by the state
sum of the Alexander polynomial (`MarkedSlicedDiagram.exists_int_alexander`).  Departures:
cancelling crossings and the braid relation are lifted from finite certificates of their matrices
over the canonical type DD bimodule, and the curl and the trident at a minimum follow from the other
moves, in place of computing each bimodule identity of the source. -/
theorem nonempty_homologyIso_of_isDiagramOf_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (D D' : MarkedSlicedDiagram) (hD : D.IsDiagramOf K) (hD' : D'.IsDiagramOf K) :
    (D.vComplex.IsComplex ∧ (∀ g, ∃ z : ℤ, D.vComplex.alexander g = z) ∧
      (∀ g h, Polynomial.expand (ZMod 2) 2 (D.complex.coefficient g h) =
        D.vComplex.coefficient g h) ∧
      D.complex.IsComplex ∧ Set.BijOn D.stateOfGen Set.univ {q | D.IsKauffmanState q}) ∧
      FurtherNotions.BigradedHomotopyEquivalent D.vComplex D'.vComplex ∧
      ∃ e : D.complex.homology ≃ₗ[Polynomial (ZMod 2)] D'.complex.homology,
        BigradedVComplex.IsHomologyIso e := by
  have hcross : ∀ (m k : ℕ) (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
      (positiveCrossing m k T i).IsDABimodule := fun _ _ _ _ _ _ =>
    positiveCrossing_isDABimodule
  have hmove : ∀ x y, PieceMove x y → IsInvariantMove x y := fun _ _ h =>
    isInvariantMove_of_basicMove
      (fun _ _ h hmin => isInvariantMove_of_noMinimum isInvariantMove_crossingCancel
        isInvariantMove_crossingBraid isInvariantMove_tridentMax isInvariantMove_curl
        isInvariantMove_crossings_far isInvariantMove_crossing_cap isInvariantMove_cap_crossing
        isInvariantMove_cap_cap h hmin)
      isInvariantMove_zigFirst (fun _ hd => isInvariantMove_crossingFirst hd)
      isInvariantMove_twoMinima isInvariantMove_maximumFirst h
  obtain ⟨hv, heven⟩ := D.vComplex_isComplex_and_expand hcross
  obtain ⟨hv', heven'⟩ := D'.vComplex_isComplex_and_expand hcross
  have h := MarkedSlicedDiagram.homotopyEquivalent_complex_of_markedEquiv hmove
    (MarkedSlicedDiagram.markedEquiv_pieces_of_isDiagramOf hD hD')
  exact ⟨⟨hv, D.exists_int_alexander hD, heven, D.isComplex_complex_of_crossing hcross,
      D.bijOn_stateOfGen⟩,
    FurtherNotions.bigradedHomotopyEquivalent_iff.2
      ⟨hv, hv', FurtherNotions.homotopyEquivalent_of_restrictToSquare heven heven' h⟩,
    h.exists_isHomologyIso⟩

end BorderedKnot
