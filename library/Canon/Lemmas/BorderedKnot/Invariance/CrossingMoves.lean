/-
The moves of crossings, from their certificates.
-/
import Canon.Lemmas.BorderedKnot.Invariance.WordCertificates

/-!
# Moves of crossings

Cancelling two opposite crossings and the braid relation happen in windows of two and of three
points.  Certificates of the two pairs of words in these windows make both invariant moves.

## Main results

* `BorderedKnot.isInvariantMove_cancel`: two opposite crossings cancel.
* `BorderedKnot.isInvariantMove_braid`: the braid relation.
-/

namespace BorderedKnot

open DDWindow

/-- The upward points of a window are bits of its length. -/
theorem upAt_mem_allBits (o w : ℕ) (S : Finset ℕ) : upAt o w S ∈ allBits w :=
  mem_allBits.2 (by simp [upAt])

/-- **Two opposite crossings cancel**, from certificates in a window of two points. -/
theorem isInvariantMove_cancel
    (hcert : ∀ (p : Bool), ∀ up ∈ allBits 2, ∃ f a b c e,
      IsWordCertificate 2 up [(!p, 1), (p, 1)] [] f a b c e)
    (p : Bool) (c : ℕ) : IsInvariantMove [Piece.crossing p c, Piece.crossing (!p) c] [] := by
  refine isInvariantMove_crossingWord [(!p, c), (p, c)] [] (PieceMove.cancel p c)
    fun m k S _ _ _ hfit e => ?_
  obtain ⟨hc, hcm⟩ := hfit (!p, c) (by simp)
  obtain ⟨o, rfl⟩ : ∃ o, c = o + 1 := ⟨c - 1, by simp only at hc; omega⟩
  obtain ⟨f, a, b, d, g, h⟩ := hcert p _ (upAt_mem_allBits o 2 S)
  exact isEquivalentAlong_crossingWord (w := 2) (st := [(!p, 1), (p, 1)]) (st' := []) (by simp)
    (by simp) (show o + 2 ≤ m by simp only at hcm; omega)
    (fun t _ _ => by interval_cases t <;> rfl) e h

/-- **The braid relation**, from certificates in a window of three points. -/
theorem isInvariantMove_braid
    (hcert : ∀ up ∈ allBits 3, ∃ f a b c e,
      IsWordCertificate 3 up [(true, 1), (true, 2), (true, 1)] [(true, 2), (true, 1), (true, 2)]
        f a b c e)
    (c : ℕ) : IsInvariantMove
      [Piece.crossing true c, Piece.crossing true (c + 1), Piece.crossing true c]
      [Piece.crossing true (c + 1), Piece.crossing true c, Piece.crossing true (c + 1)] := by
  refine isInvariantMove_crossingWord [(true, c), (true, c + 1), (true, c)]
    [(true, c + 1), (true, c), (true, c + 1)] (PieceMove.braid c) fun m k S _ _ _ hfit e => ?_
  obtain ⟨hc, -⟩ := hfit (true, c) (by simp)
  obtain ⟨-, hcm⟩ := hfit (true, c + 1) (by simp)
  obtain ⟨o, rfl⟩ : ∃ o, c = o + 1 := ⟨c - 1, by simp only at hc; omega⟩
  obtain ⟨f, a, b, d, g, h⟩ := hcert _ (upAt_mem_allBits o 3 S)
  exact isEquivalentAlong_crossingWord (w := 3) (st := [(true, 1), (true, 2), (true, 1)])
    (st' := [(true, 2), (true, 1), (true, 2)]) (by simp) (by simp)
    (show o + 3 ≤ m by simp only at hcm; omega)
    (fun t _ _ => by interval_cases t <;> rfl) e h

end BorderedKnot
