import Canon.FoamCategories.Webster.Proofs.RedKLR.Positions
import Canon.FoamCategories.Webster.Proofs.RedKLR.PassStrand

/-!
# The word of a pass

The word of a strand that passes its neighbours one after another: one letter more at the far
end, the colours away from it and the colour of the strand that moves.

## Main results

* `FloerLinks.Webster.RedKLR.passLetters_succ`: one letter more.
* `FloerLinks.Webster.RedKLR.getElem?_wordSeq_passLetters`: the colour of the moved strand.
-/

noncomputable section

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.KLR
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {μ : I →₀ ℕ}

/-- Words that only use crossings that commute with an element commute with it. -/
theorem commute_crossingWord {w : List ℕ} {L : KLRAlgebra P μ}
    (h : ∀ b ∈ w, Commute (tau P μ b) L) : Commute (crossingWord P μ w) L :=
  Commute.list_prod_left _ _ fun y hy => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    exact h b hb

/-- One letter more at the far end. -/
theorem passLetters_succ : ∀ (o n : ℕ), passLetters o (n + 1) = (o + n) :: passLetters o n
  | o, 0 => by simp [passLetters]
  | o, n + 1 => by
    rw [passLetters, passLetters_succ (o + 1) n, passLetters, show o + 1 + n = o + (n + 1) by omega]
    rfl

/-- The colours away from a word stay. -/
theorem getElem?_wordSeq_of_far (w : List ℕ) (s : Canon.KLR.Seq μ) {p : ℕ}
    (h : ∀ b ∈ w, p ≠ b ∧ p ≠ b + 1) : (wordSeq w s).1[p]? = s.1[p]? := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    show (swapAt (wordSeq w s).1 a)[p]? = _
    rw [swapAt_getElem? _ (h a (by simp)).1 (h a (by simp)).2,
      ih fun b hb => h b (by simp [hb])]

/-- The colour of the moved strand on top of the word of a pass. -/
theorem getElem?_wordSeq_passLetters (s : Canon.KLR.Seq μ) (o n : ℕ) (hn : o + n < s.1.length) :
    (wordSeq (passLetters o n) s).1[o + n]? = s.1[o]? := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [passLetters_succ]
    show (swapAt (wordSeq (passLetters o n) s).1 (o + n))[o + n + 1]? = _
    rcases swapAt_getElem?_self (wordSeq (passLetters o n) s).1 (o + n) with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h, ih (by omega)]
    · exact absurd (List.getElem?_eq_none_iff.1 h) (by simp [s.length_eq] at hn ⊢; omega)

end FloerLinks.Webster.RedKLR

end
