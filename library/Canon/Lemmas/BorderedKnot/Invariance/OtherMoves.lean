/-
The moves without minima.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Minimum.Invariant

/-!
# Moves of pieces without minima

A move without minima is a cancellation or a braid relation of crossings, one of the two moves of a
crossing at a maximum, or two crossings or maxima that change their heights.

## Main results

* `BorderedKnot.isInvariantMove_of_noMinimum`: the moves without minima.
-/

namespace BorderedKnot

open Diagram

/-- The direction recorded with a crossing is not used by a product. -/
theorem addPiece_crossing_turn (A : PartialProduct) {e : Elementary}
    (he : e = .crossPos ∨ e = .crossNeg) (c : ℕ) (u v : Bool) :
    A.addPiece (e, c, u) = A.addPiece (e, c, v) := by
  obtain ⟨n, k, S, X, cX, d⟩ := A
  rcases he with rfl | rfl <;>
    simp only [PartialProduct.addPiece, PartialProduct.addRow,
      MarkedSlicedDiagram.pieceKind_row (by decide : Elementary.crossPos ≠ .id),
      MarkedSlicedDiagram.pieceKind_row (by decide : Elementary.crossNeg ≠ .id)] <;>
    rfl

/-- **Moves without minima**, from their cases. -/
theorem isInvariantMove_of_noMinimum
    (hcancel : ∀ p c, IsInvariantMove [Piece.crossing p c, Piece.crossing (!p) c] [])
    (hbraid : ∀ c, IsInvariantMove
      [Piece.crossing true c, Piece.crossing true (c + 1), Piece.crossing true c]
      [Piece.crossing true (c + 1), Piece.crossing true c, Piece.crossing true (c + 1)])
    (htrident : ∀ p c u, IsInvariantMove [(.max, c + 1, u), Piece.crossing p c]
      [(.max, c, u), Piece.crossing (!p) (c + 1)])
    (hcurl : ∀ p c u, IsInvariantMove [(.max, c, u), Piece.crossing p c] [(.max, c, !u)])
    (hcrossings : ∀ p q c d, c + 2 ≤ d →
      IsInvariantMove [Piece.crossing p c, Piece.crossing q d]
        [Piece.crossing q d, Piece.crossing p c])
    (hcrossMax : ∀ p c d u, c + 2 ≤ d →
      IsInvariantMove [Piece.crossing p c, Piece.cap d u] [Piece.cap d u, Piece.crossing p c])
    (hmaxCross : ∀ p c d u, c ≤ d →
      IsInvariantMove [Piece.cap c u, Piece.crossing p (d + 2)] [Piece.crossing p d, Piece.cap c u])
    (hmaxima : ∀ c d u v, c ≤ d →
      IsInvariantMove [Piece.cap c u, Piece.cap (d + 2) v] [Piece.cap d v, Piece.cap c u])
    {x y : List Piece} (h : PieceMove x y) (hmin : ∀ e ∈ x ++ y, e.1 ≠ Elementary.min) :
    IsInvariantMove x y := by
  cases h with
  | zig c u => exact absurd rfl (hmin (.min, c, false) (by simp))
  | zag c u => exact absurd rfl (hmin (.min, c + 1, false) (by simp))
  | tridentMin p c => exact absurd rfl (hmin (.min, c + 1, false) (by simp))
  | tridentMax p c u => exact htrident p c u
  | curl p c u => exact hcurl p c u
  | cancel p c => exact hcancel p c
  | braid c => exact hbraid c
  | commute e e' c d u u' hd he he' =>
    have hn : e ≠ .min := hmin (e, c, u) (by simp)
    have hn' : e' ≠ .min := hmin (e', d, u') (by simp)
    intro l m A f hA hx hy hcx hcy
    cases e <;> first | exact absurd rfl he | exact absurd rfl hn | skip
    all_goals cases e' <;> first | exact absurd rfl he' | exact absurd rfl hn' | skip
    all_goals simp only [Elementary.ends, Nat.add_sub_cancel] at hd hx hy hcy ⊢
    all_goals try obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ d by omega)
    all_goals simp only [List.foldl_cons, List.foldl_nil,
      fun A c u => addPiece_crossing_turn A (Or.inl rfl) c u false,
      fun A c u => addPiece_crossing_turn A (Or.inr rfl) c u false] at *
    all_goals first
      | exact hcrossings true true c (d + 2) hd l m A f hA hx hy hcx hcy
      | exact hcrossings true false c (d + 2) hd l m A f hA hx hy hcx hcy
      | exact hcrossings false true c (d + 2) hd l m A f hA hx hy hcx hcy
      | exact hcrossings false false c (d + 2) hd l m A f hA hx hy hcx hcy
      | exact hcrossMax true c (d + 2) u' hd l m A f hA hx hy hcx hcy
      | exact hcrossMax false c (d + 2) u' hd l m A f hA hx hy hcx hcy
      | exact hmaxCross true c d u (by omega) l m A f hA hx hy hcx hcy
      | exact hmaxCross false c d u (by omega) l m A f hA hx hy hcx hcy
      | exact hmaxima c d u u' (by omega) l m A f hA hx hy hcx hcy

end BorderedKnot
