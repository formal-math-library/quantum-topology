/-
Alternating sums over braid words as marked braid words without marks.
-/
import Canon.Lemmas.Braid.ConfLoop.HolonomyMarked

/-!
# Braid words as marked words without marks

A braid word is a marked word without marks (`Braid.MarkedWord.ofWord`); its only resolution is
the word itself, every one of its marks, of which there are none, is carried by exactly one
letter, and the alternating sum of a function of braid words over it is the value of the
function on the word.
-/

namespace Braid.MarkedWord

variable {n : ℕ}

/-- In a word without marks every mark is carried by exactly one letter. -/
theorem isMarked_ofWord (u : List (Fin (n - 1) × Bool)) : (ofWord (k := 0) u).IsMarked :=
  fun j => j.elim0

/-- The alternating sum over a word without marks is the value on the word. -/
theorem altSum_ofWord {A : Type*} [AddCommGroup A] (f : List (Fin (n - 1) × Bool) → A)
    (u : List (Fin (n - 1) × Bool)) : altSum f (ofWord (k := 0) u) = f u := by
  unfold altSum
  rw [Fintype.sum_unique]
  simp [resolve_ofWord]

end Braid.MarkedWord
