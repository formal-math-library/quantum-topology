import Canon.Diagram.StripTangle
import Canon.Lemmas.Diagram.SlicedLookup
import Canon.Lemmas.FoamCategories.Sl2.SmoothedWord

/-!
# The crossings of a sliced link diagram

The code of a sliced link diagram has as many crossings as the rows of its word together.

## Main definitions

* `ComplementaryLemmas.wordCrossings`: the number of crossings of a word.

## Main results

* `ComplementaryLemmas.numCrossings_toPD`: it is the number of crossings of the code.
-/

open Diagram Diagram.Sliced

namespace ComplementaryLemmas

/-- The number of crossings of a word. -/
def wordCrossings (w : List (List Elementary)) : ℕ :=
  (w.map fun s => s.countP Elementary.isCross).sum

theorem wordCrossings_append (u v : List (List Elementary)) :
    wordCrossings (u ++ v) = wordCrossings u + wordCrossings v := by
  simp [wordCrossings]

theorem countP_isCross_pad (l r : ℕ) (s : List Elementary) :
    (pad l r s).countP Elementary.isCross = s.countP Elementary.isCross := by
  have h : ∀ n : ℕ, (List.replicate n Elementary.id).countP Elementary.isCross = 0 := fun n => by
    simp [List.countP_replicate, Elementary.isCross]
  simp [pad, h]

theorem wordCrossings_pad (l r : ℕ) (w : List (List Elementary)) :
    wordCrossings (w.map (pad l r)) = wordCrossings w := by
  simp [wordCrossings, Function.comp_def, countP_isCross_pad]

theorem wordCrossings_replicate {e : Elementary} (he : e.isCross = true) (k : ℕ) :
    wordCrossings (List.replicate k [e]) = k := by
  simp [wordCrossings, he]

/-- The code of a sliced link diagram has the crossings of its word. -/
theorem numCrossings_toPD {w : List (List Elementary)} (hw : IsSliced w 0 0) :
    (toPD w).numCrossings = wordCrossings w := by
  rw [FoamCat.toPD_eq_wordPD hw]
  show (dartEnds w).length / 4 = _
  rw [length_dartEnds, Nat.mul_div_cancel_left _ (by norm_num : 0 < 4)]
  rfl

end ComplementaryLemmas
