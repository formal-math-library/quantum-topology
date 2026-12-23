/-
The certificates of the moves of crossings, and the two invariant moves.
-/
import Canon.Lemmas.BorderedKnot.Duality.DD.Checks.BraidDownDown
import Canon.Lemmas.BorderedKnot.Duality.DD.Checks.BraidDownUp
import Canon.Lemmas.BorderedKnot.Duality.DD.Checks.BraidUpDown
import Canon.Lemmas.BorderedKnot.Duality.DD.Checks.BraidUpUp
import Canon.Lemmas.BorderedKnot.Duality.DD.Checks.Cancel
import Canon.Lemmas.BorderedKnot.Invariance.CrossingMoves

/-!
# Certificates of the moves of crossings

The listed tables, checked in windows of two and of three points, are certificates of the
cancellation of two crossings and of the braid relation, so both moves are invariant.

## Main results

* `BorderedKnot.isInvariantMove_crossingCancel`: two opposite crossings cancel.
* `BorderedKnot.isInvariantMove_crossingBraid`: the braid relation.
-/

namespace BorderedKnot

open DDWindow

namespace DDWindow

/-- Listed tables that pass the three checks are a certificate of two words. -/
theorem isWordCertificate_wordTable {w : ℕ} {up : List Bool} {st st' : List Cross}
    {f a b c e : List Entry} (hA : upBelowAll w st' up = upBelowAll w st up)
    (h₁ : checkEquations w up st st' f a b c e = true)
    (h₂ : checkGradings w up st st' f a b c e = true)
    (h₃ : checkAllCommute w up st st' f a b c e = true) :
    IsWordCertificate w up st st' (wordTable w up st st st' f) (wordTable w up st st st a)
      (wordTable w up st st st' b) (wordTable w up st st' st c)
      (wordTable w up st st' st' e) := by
  obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := isGradedTab_wordTable h₂
  simp only [checkAllCommute, Bool.and_eq_true, and_assoc] at h₃
  obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := h₃
  exact ⟨isCertificate_wordTable hA h₁, g₁, g₂, g₃, g₄, g₅, commutesNear_wordTable c₁,
    commutesNear_wordTable c₂, commutesNear_wordTable c₃, commutesNear_wordTable c₄,
    commutesNear_wordTable c₅⟩

/-- The certificates of the cancellation of two crossings. -/
theorem exists_isWordCertificate_cancel (p : Bool) : ∀ up ∈ allBits 2, ∃ f a b c e,
    IsWordCertificate 2 up [(!p, 1), (p, 1)] [] f a b c e := by
  intro up hup
  have hA : ∀ (q : Bool) (u : List Bool), u ∈ allBits 2 →
      upBelowAll 2 [] u = upBelowAll 2 (cancelWord q) u := by decide
  cases p
  · exact ⟨_, _, _, _, _, isWordCertificate_wordTable (hA false up hup)
      (cancelEquationsNeg up hup) (cancelGradingsNeg up hup) (cancelCommutesNeg up hup)⟩
  · exact ⟨_, _, _, _, _, isWordCertificate_wordTable (hA true up hup)
      (cancelEquationsPos up hup) (cancelGradingsPos up hup) (cancelCommutesPos up hup)⟩

/-- The certificates of the braid relation. -/
theorem exists_isWordCertificate_braid : ∀ up ∈ allBits 3, ∃ f a b c e,
    IsWordCertificate 3 up [(true, 1), (true, 2), (true, 1)] [(true, 2), (true, 1), (true, 2)]
      f a b c e := by
  intro up hup
  have hA : ∀ u ∈ allBits 3, upBelowAll 3 braidWord' u = upBelowAll 3 braidWord u := by decide
  have key : checkEquations 3 up braidWord braidWord' braidMap braidHomotopy [] braidBack
        braidHomotopy' = true ∧
      checkGradings 3 up braidWord braidWord' braidMap braidHomotopy [] braidBack
        braidHomotopy' = true ∧
      checkAllCommute 3 up braidWord braidWord' braidMap braidHomotopy [] braidBack
        braidHomotopy' = true := by
    obtain ⟨x, y, z, rfl⟩ : ∃ x y z, up = [x, y, z] :=
      match up, mem_allBits.1 hup with
      | [x, y, z], _ => ⟨x, y, z, rfl⟩
    cases x <;> cases y <;> cases z
    exacts [⟨braidEquations_downDownDown, braidGradings_downDownDown, braidCommutes_downDownDown⟩,
      ⟨braidEquations_downDownUp, braidGradings_downDownUp, braidCommutes_downDownUp⟩,
      ⟨braidEquations_downUpDown, braidGradings_downUpDown, braidCommutes_downUpDown⟩,
      ⟨braidEquations_downUpUp, braidGradings_downUpUp, braidCommutes_downUpUp⟩,
      ⟨braidEquations_upDownDown, braidGradings_upDownDown, braidCommutes_upDownDown⟩,
      ⟨braidEquations_upDownUp, braidGradings_upDownUp, braidCommutes_upDownUp⟩,
      ⟨braidEquations_upUpDown, braidGradings_upUpDown, braidCommutes_upUpDown⟩,
      ⟨braidEquations_upUpUp, braidGradings_upUpUp, braidCommutes_upUpUp⟩]
  exact ⟨_, _, _, _, _, isWordCertificate_wordTable (hA up hup) key.1 key.2.1 key.2.2⟩

end DDWindow

/-- **Two opposite crossings cancel.** -/
theorem isInvariantMove_crossingCancel (p : Bool) (c : ℕ) :
    IsInvariantMove [Piece.crossing p c, Piece.crossing (!p) c] [] :=
  isInvariantMove_cancel exists_isWordCertificate_cancel p c

/-- **The braid relation.** -/
theorem isInvariantMove_crossingBraid (c : ℕ) : IsInvariantMove
    [Piece.crossing true c, Piece.crossing true (c + 1), Piece.crossing true c]
    [Piece.crossing true (c + 1), Piece.crossing true c, Piece.crossing true (c + 1)] :=
  isInvariantMove_braid exists_isWordCertificate_braid c

end BorderedKnot
