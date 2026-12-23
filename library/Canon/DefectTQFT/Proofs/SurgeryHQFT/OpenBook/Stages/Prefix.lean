/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Book

/-!
# The flips of the letters of an open book

The flips of a word are, letter by letter, those of the letter with the slits and the triangles
renamed by the letters before it, and the table before a letter is the row so renamed.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.letterStart`: the number of flips before a letter.

## Main results

* `Stages.wordFlips_append`: the flips of two words in turn.
* `Stages.after_letterStart`: the table before a letter.
* `Stages.getElem_bookFlips`: the flips of a letter in the open book.
-/

open Function

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

open Model (Vertex rename)
open Braid.BraidGroup (adjSwap)

variable {n : ℕ}

/-- **The flips of two words in turn.** -/
theorem wordFlips_append : ∀ p q : List (Fin (n - 1) × Bool),
    wordFlips (p ++ q) = wordFlips p ++
      (wordFlips q).map (Flip.map (rename (Braid.strandPerm p)⁻¹) (wordIndex p).symm)
  | [], q => by
    simp only [List.nil_append, wordFlips, Braid.strandPerm_nil, inv_one, rename_one, wordIndex]
    exact (List.map_id _).symm.trans (List.map_congr_left fun f _ => rfl)
  | a :: p, q => by
    rw [List.cons_append, wordFlips, wordFlips, wordFlips_append p q, List.map_append,
      List.map_map, List.append_assoc]
    refine congrArg _ (congrArg _ (List.map_congr_left fun f _ => ?_))
    have hg : rename (Braid.strandPerm (a :: p))⁻¹ =
        rename (adjSwap n a.1) ∘ rename (Braid.strandPerm p)⁻¹ := by
      rw [← rename_mul, Braid.strandPerm_cons, mul_inv_rev, adjSwap, Equiv.swap_inv]
    rw [hg]
    rfl

/-- The number of flips before the letter `j`. -/
def letterStart (n j : ℕ) : ℕ :=
  (staticFlips n).length + 9 * j

variable {w : List (Fin (n - 1) × Bool)}

theorem letterStart_le {j : ℕ} (hj : j ≤ (bookWord w).length) :
    letterStart n j ≤ (bookFlips w).length := by
  rw [bookFlips, List.length_append, length_wordFlips, letterStart]
  omega

theorem letterStart_length : letterStart n (bookWord w).length = (bookFlips w).length := by
  rw [bookFlips, List.length_append, length_wordFlips, letterStart]

/-- The flips before a letter are those at rest and of the letters before it. -/
theorem take_letterStart {j : ℕ} (hj : j ≤ (bookWord w).length) :
    (bookFlips w).take (letterStart n j) =
      staticFlips n ++ wordFlips ((bookWord w).take j) := by
  conv_lhs => rw [bookFlips, ← List.take_append_drop j (bookWord w), wordFlips_append,
    ← List.append_assoc]
  refine List.take_left' ?_
  rw [List.length_append, length_wordFlips, List.length_take, min_eq_left hj, letterStart]

/-- **The table before a letter** is the row renamed by the letters before it. -/
theorem after_letterStart {j : ℕ} (hj : j ≤ (bookWord w).length) (x : Fin (4 * (n + 1))) :
    after (rowTable n) ((bookFlips w).take (letterStart n j))
        ((wordIndex ((bookWord w).take j)).symm x) =
      renameTri (rename (Braid.strandPerm ((bookWord w).take j))⁻¹) (rowTable n x) := by
  set p := (bookWord w).take j
  rw [take_letterStart hj, after_append, (runs_staticFlips n).2]
  conv_rhs => rw [← (wordIndex p).apply_symm_apply x, ← after_wordFlips]
  simp only [renameTri, ← comp_assoc, ← rename_mul, inv_mul_cancel, rename_one, id_comp]
  rfl

/-- **The flips of a letter in the open book.** -/
theorem getElem_bookFlips {j m : ℕ} (hj : j < (bookWord w).length) (hm : m < 9)
    (hk : letterStart n j + m < (bookFlips w).length) :
    (bookFlips w)[letterStart n j + m] = Flip.map
      (rename (Braid.strandPerm ((bookWord w).take j))⁻¹) (wordIndex ((bookWord w).take j)).symm
      ((letterFlips (bookWord w)[j])[m]'(by rw [length_letterFlips]; exact hm)) := by
  have hL : ((staticFlips n ++ wordFlips ((bookWord w).take j)).length) = letterStart n j := by
    rw [List.length_append, length_wordFlips, List.length_take, min_eq_left hj.le, letterStart]
  have e : bookFlips w = (staticFlips n ++ wordFlips ((bookWord w).take j)) ++
      (wordFlips ((bookWord w)[j] :: (bookWord w).drop (j + 1))).map
        (Flip.map (rename (Braid.strandPerm ((bookWord w).take j))⁻¹)
          (wordIndex ((bookWord w).take j)).symm) := by
    conv_lhs => rw [bookFlips, ← List.take_append_drop j (bookWord w), wordFlips_append,
      ← List.append_assoc, List.drop_eq_getElem_cons hj]
  simp only [e]
  rw [List.getElem_append_right (by omega)]
  simp only [hL, Nat.add_sub_cancel_left, List.getElem_map, wordFlips]
  rw [List.getElem_append_left (by rw [length_letterFlips]; exact hm)]

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
