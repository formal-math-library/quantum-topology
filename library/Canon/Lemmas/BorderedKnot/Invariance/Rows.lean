/-
One more piece below equivalent products of rows.
-/
import Canon.Lemmas.BorderedKnot.CrossingBimodule
import Canon.Lemmas.BorderedKnot.Invariance.Moves
import Canon.Lemmas.BorderedKnot.Invariance.Transport
import Canon.Lemmas.BorderedKnot.RowProduct

/-!
# One more piece below equivalent products

A piece that fits below a product of rows takes equivalent products to equivalent ones, adapted
to the pairing below the piece.

## Main results

* `BorderedKnot.PartialProduct.EquivalentAlong.crossing`,
  `BorderedKnot.PartialProduct.EquivalentAlong.maximum`,
  `BorderedKnot.PartialProduct.EquivalentAlong.minimum`: the three kinds of pieces.
-/

namespace BorderedKnot

open Diagram DAOperations

namespace PartialProduct

variable {c : ℕ} {f : ℕ → ℕ} {A B : PartialProduct}

/-- A crossing below a product of rows. -/
theorem addPiece_crossing (hc : 1 ≤ c) (positive : Bool) :
    A.addPiece (Piece.crossing positive c) =
      bif positive then
        addPositive A c
      else
        addNegative A c := by
  cases positive
  · rw [show Piece.crossing false c = (Elementary.crossNeg, c, false) from rfl, addPiece, addRow,
      MarkedSlicedDiagram.pieceIndex_row (e := .crossNeg) (by decide) hc,
      MarkedSlicedDiagram.pieceKind_row (e := .crossNeg) (by decide)]
    rfl
  · rw [show Piece.crossing true c = (Elementary.crossPos, c, false) from rfl, addPiece, addRow,
      MarkedSlicedDiagram.pieceIndex_row (e := .crossPos) (by decide) hc,
      MarkedSlicedDiagram.pieceKind_row (e := .crossPos) (by decide)]
    rfl

/-- A maximum below a product of rows. -/
theorem addPiece_max (hc : 1 ≤ c) (up : Bool) :
    A.addPiece (.max, c, up) =
      addMaximum A c up := by
  have hu : (Piece.below (Elementary.max, c, up)).getD (c - 1) false = up :=
    MarkedSlicedDiagram.getD_below _
  rw [addPiece, addRow, MarkedSlicedDiagram.pieceIndex_row (by decide) hc,
    MarkedSlicedDiagram.pieceKind_row (by decide)]
  dsimp only
  rw [hu]

/-- A minimum below a product of rows. -/
theorem addPiece_min (hc : 1 ≤ c) (up : Bool) :
    A.addPiece (.min, c, up) =
      addMinimum A c := by
  rw [addPiece, addRow, MarkedSlicedDiagram.pieceIndex_row (by decide) hc,
    MarkedSlicedDiagram.pieceKind_row (by decide)]

namespace EquivalentAlong

/-- A crossing below equivalent products gives equivalent products. -/
theorem crossing (h : EquivalentAlong f A B) (hc : 1 ≤ c) (hcm : c + 1 ≤ A.points)
    (positive : Bool) :
    EquivalentAlong (crossingPairing c f) (A.addPiece (Piece.crossing positive c))
      (B.addPiece (Piece.crossing positive c)) := by
  cases h with
  | @mk m k S X Y cX cY dX dY h =>
    rw [addPiece_crossing hc, addPiece_crossing hc]
    cases positive
    · exact mk _ _ _ _ _ _ (h.box_inner negativeCrossing_isDABimodule fun _ hT hA =>
        (negativeCrossing_box hc hcm negativeCrossing_isDABimodule hT hA).2)
    · exact mk _ _ _ _ _ _ (h.box_inner positiveCrossing_isDABimodule fun _ hT hA =>
        (positiveCrossing_box hc hcm positiveCrossing_isDABimodule hT hA).2)

/-- A maximum below equivalent products gives equivalent products. -/
theorem maximum (h : EquivalentAlong f A B) (hS : A.upward ⊆ Finset.Icc 1 A.points)
    (hc : 1 ≤ c) (hcm : c ≤ A.points + 1) (up : Bool) :
    EquivalentAlong (maximumPairing c f) (A.addPiece (.max, c, up))
      (B.addPiece (.max, c, up)) := by
  cases h with
  | @mk m k S X Y cX cY dX dY h =>
    rw [addPiece_max hc, addPiece_max hc]
    exact mk _ _ _ _ _ _ (h.box_inner (maximum_isDABimodule hS hc hcm) fun _ hT hA =>
      (maximum_box hS hc hcm up hT hA).2)

/-- A minimum below equivalent products, whose pairing does not join its ends, gives equivalent
products. -/
theorem minimum (h : EquivalentAlong f A B) (hS : A.upward ⊆ Finset.Icc 1 A.points)
    (hc : 1 ≤ c) (hcm : c + 1 ≤ A.points) (hone : c ∈ A.upward ↔ c + 1 ∉ A.upward)
    (hf : f c ≠ c + 1) (up : Bool) :
    EquivalentAlong (minimumPairing c f) (A.addPiece (.min, c, up))
      (B.addPiece (.min, c, up)) := by
  cases h with
  | @mk m k S X Y cX cY dX dY h =>
    rw [addPiece_min hc, addPiece_min hc]
    have hcross : ∀ (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
        (positiveCrossing m k T i).IsDABimodule := fun _ _ _ _ => positiveCrossing_isDABimodule
    exact mk _ _ _ _ _ _ (h.box_inner (minimum_isDABimodule hcross hc hcm hS hone) fun _ hT hA =>
      (minimum_box hcross hS hc hcm hone hT hA hf).2)

end EquivalentAlong

end PartialProduct

end BorderedKnot
