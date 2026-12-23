/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LetterBook
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.RestStrands
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LetterBands
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.SeamRows

/-!
# The rows of an open book with one colour of triangles

When all triangles of the pages of an open book have one object, the letters of the strands of a
page only depend on the objects at the slots: a triangle runs up exactly when its order is
anticlockwise, a slot runs down.  The entries of the window of a letter have one such letter at
every step, and the rows at the two ends of a letter are the row at rest with the slots exchanged.

## Main definitions

* `FieldTheoryResults.Orbifold.pageFactor`, `rowWord`: the letters of a row at rest.
* `FieldTheoryResults.Orbifold.letterFactors`: those of the entries of the window of a letter.

## Main results

* `FieldTheoryResults.Orbifold.map_stageLabel`: the labels of the stages of a book.
* `FieldTheoryResults.Orbifold.flatMap_letterFactors_start`, `flatMap_letterFactors_end`: the two ends.
-/

open Autonomous
open Braid.BraidGroup (adjSwap)
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.BookPicture (Strand startRow letterRow)
open DefectTQFT.BookPage (pictureStrands)

universe u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-! ### The letters of the entries -/

/-- Whether an old triangle of a window runs up. -/
def oldUp : Fin 10 → Bool :=
  ![true, false, false, true, true, false, false, true, true, false]

/-- Whether a new triangle of a flip runs up. -/
def newUp (m : Fin 9) (c : Bool) : Bool :=
  if c then ![false, true, true, false, false, false, false, true, true] m
  else ![true, false, false, true, true, false, true, true, false] m

/-- The directions of the ten triangles of a step of a letter are those of their names. -/
theorem windowTable_up : ∀ (b : Bool) (k j : Fin 10), (!(windowTable b k j).2) =
    (match laneName b k j with
      | .old i => oldUp i
      | .new m c => newUp m c
      | _ => false) := by
  decide +kernel

variable {C : Type u} (X : C) {n : ℕ}

/-- **The letter of a strand of a row at rest**: the object `X` at a triangle, up when its order
is anticlockwise, and the object of a slot, down. -/
def pageFactor (sl : Fin n → C) : PageStrand n → C × Bool :=
  Sum.elim (fun x => (X, !(rowTable n x).2)) fun i => (sl i, false)

/-- **The word of a row at rest**: the bottom fan, the slots and the top fan. -/
abbrev rowWord (sl : Fin n → C) : List (C × Bool) :=
  (pictureStrands n).map (pageFactor X sl)

/-- The letter of a strand after `m` flips of a letter, in the names of the letter. -/
def stepFactor (a : Fin (n - 1) × Bool) (m : Fin 10) (sl : Fin n → C) :
    PageStrand n → C × Bool :=
  Sum.elim (fun x => (X, !(after (rowTable n) ((letterFlips a).take m) x).2)) fun i => (sl i, false)

/-- **The letters of an entry of the window of a letter** with the objects `sl` at the slots
before it. -/
def letterFactors (a : Fin (n - 1) × Bool) (sl : Fin n → C) : Strand → List (C × Bool)
  | .rest blk r => (restStrands a.1 blk r).map (pageFactor X sl)
  | .slot c => [(sl (slotSlit a c), false)]
  | .old i => [(X, oldUp i)]
  | .new m c => [(X, newUp m c)]

variable {X}

/-- **An entry has its letters at every step at which it stands in the window.** -/
theorem map_stepFactor (a : Fin (n - 1) × Bool) (sl : Fin n → C) (m : Fin 10) {y : Strand}
    (hy : y ∈ pictureRow (windowStep a.2 m)) :
    (expandStrand a m y).map (stepFactor X a m sl) = letterFactors X a sl y := by
  rcases cases_of_mem_pictureRow hy with ⟨blk, r, rfl⟩ | ⟨c, rfl⟩ | ⟨i, rfl⟩
  · refine List.map_congr_left fun x hx => ?_
    rcases mem_expandStrand hx with ⟨c, e, -⟩ | ⟨i, e, -⟩ | ⟨r', i, -, rfl, -⟩ |
      ⟨z, r', -, rfl, hz, -⟩
    · simp at e
    · exact absurd e.symm ((laneName_ne _ _ i).1 blk r)
    · rfl
    · refine Prod.ext rfl (congrArg not (congrArg Prod.snd
        ((after_take_letterFlips a m).2 _ fun j e => ?_)))
      rw [place_apply] at e
      exact hz j ((number n).injective e)
  · rfl
  · rw [expandStrand_laneName]
    have hup := windowTable_up a.2 m i
    have hne := laneName_ne a.2 m i
    have e : stepFactor X a m sl (Sum.inl (place a.1 i)) = (X, !(windowTable a.2 m i).2) :=
      Prod.ext rfl (congrArg not (congrArg Prod.snd ((after_take_letterFlips a m).1 i)))
    rw [List.map_singleton, e]
    generalize laneName a.2 m i = y at hup hne ⊢
    cases y with
    | rest blk r => exact absurd rfl (hne.1 blk r)
    | slot c => exact absurd rfl (hne.2 c)
    | old o => simp only at hup; simp only [letterFactors, hup]
    | new f c => simp only at hup; simp only [letterFactors, hup]

/-! ### The two ends -/

/-- The order of the picture is that of the row at rest. -/
theorem pictureStrands_eq_seamRow : pictureStrands n = seamRow n := by
  simp [pictureStrands, seamRow, rowFan, fanList, List.finRange_succ_last, List.flatMap_map,
    List.flatMap_append]

/-- The first row of a letter is the row at rest. -/
theorem pageRow_zero (a : Fin (n - 1) × Bool) :
    pageRow a 0 (pictureRow (windowStep a.2 0)) = seamRow n := by
  have hstep : ∀ b, windowStep b 0 ≠ 4 := by decide
  have h₀ : (0 : ℝ) ∈ Set.Icc (turnTime a.2 (0 : Fin 10)) (turnTime a.2 ((0 : Fin 10) + 1 : ℕ)) :=
    ⟨le_of_eq (by simp [turnTime]), by
      have := turnTime_le_succ a.2 0; simpa [turnTime] using this⟩
  have p₀ := pairwise_pageRow a 0 h₀ fun h => absurd h (hstep _)
  rw [pagePath_zero] at p₀
  let R : PageStrand n → PageStrand n → Prop := fun u v =>
    (Coordinates.slant (restPath n u)).re < (Coordinates.slant (restPath n v)).re
  have nodup : ∀ {l : List (PageStrand n)}, l.Pairwise R → l.Nodup := fun h =>
    List.nodup_iff_pairwise_ne.2 (h.imp fun {u v} (huv : R u v) (e : u = v) =>
      lt_irrefl _ (e ▸ huv : R v v))
  exact List.Perm.eq_of_pairwise (fun u v _ _ h h' => absurd (h' : _ < _) (h : _ < _).not_gt)
    p₀ (pairwise_seamRow n) ((List.perm_ext_iff_of_nodup (nodup p₀)
      (nodup (pairwise_seamRow n))).2 fun x =>
        iff_of_true (mem_pageRow a 0 (List.Perm.refl _) x) (mem_seamRow x))

/-- The letters of a row of a window are those of its strands. -/
theorem flatMap_letterFactors (a : Fin (n - 1) × Bool) (sl : Fin n → C) (m : Fin 10) :
    flatMap' (letterFactors X a sl) (pictureRow (windowStep a.2 m)) =
      (pageRow a m (pictureRow (windowStep a.2 m))).map (stepFactor X a m sl) := by
  simp only [flatMap', List.map_flatMap]
  exact (List.flatMap_congr fun y hy => map_stepFactor a sl m hy).symm

/-- **Before a letter the window has the row at rest.** -/
theorem flatMap_letterFactors_start (a : Fin (n - 1) × Bool) (sl : Fin n → C) :
    flatMap' (letterFactors X a sl) (pictureRow (windowStep a.2 0)) = rowWord X sl := by
  rw [flatMap_letterFactors, pageRow_zero, rowWord, pictureStrands_eq_seamRow]
  refine List.map_congr_left fun x _ => ?_
  rcases x with x | x <;> rfl

/-- **After it the row at rest with the two slots exchanged.** -/
theorem flatMap_letterFactors_end (a : Fin (n - 1) × Bool) (sl : Fin n → C) :
    flatMap' (letterFactors X a sl) (pictureRow (windowStep a.2 9)) =
      rowWord X (sl ∘ adjSwap n a.1) := by
  rw [flatMap_letterFactors, rowWord, pictureStrands_eq_seamRow, ← pageRow_zero a,
    ← pageRow_join a a, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  rcases x with x | i
  · refine Prod.ext rfl (congrArg not ?_)
    have e : (letterFlips a).take (9 : Fin 10).val = letterFlips a :=
      List.take_of_length_le (length_letterFlips a).le
    rw [e]
    exact (congrArg Prod.snd (after_letterFlips a x) :)
  · exact Prod.ext (congrArg sl (by simp [adjSwap])) rfl

/-! ### The stages of a book -/

section Stages

variable {w : List (Fin (n - 1) × Bool)}

/-- The objects at the slots before the letter `j` of a book. -/
def stageSlots (w : List (Fin (n - 1) × Bool)) (slotCol : Fin n → C) (j : ℕ) : Fin n → C :=
  slotCol ∘ (Braid.strandPerm ((bookWord w).take j)).symm

/-- A letter exchanges the objects of its two slots. -/
theorem stageSlots_succ (slotCol : Fin n → C) {j : ℕ} (hj : j < (bookWord w).length) :
    stageSlots w slotCol (j + 1) =
      stageSlots w slotCol j ∘ adjSwap n (bookWord w)[j].1 := by
  funext i
  simp only [stageSlots, Function.comp_apply]
  congr 1
  rw [Equiv.symm_apply_eq, List.take_succ_eq_append_getElem hj, Braid.strandPerm_append,
    Braid.strandPerm_cons, Braid.strandPerm_nil, one_mul]
  simp [adjSwap]

/-- The first slots have their objects. -/
theorem stageSlots_zero (slotCol : Fin n → C) : stageSlots w slotCol 0 = slotCol := by
  funext i
  simp [stageSlots, Equiv.Perm.one_def]

/-- **The labels of a stage of a letter** are the letters of the strands in its names. -/
theorem map_stageLabel (slotCol : Fin n → C) {j : ℕ} (hj : j < (bookWord w).length) (m : Fin 10)
    {y : Strand} (hy : y ∈ pictureRow (windowStep (bookWord w)[j].2 m)) :
    (expandStrand (bookWord w)[j] m y).map (fun z => Cell.stageLabel w (fun _ _ => X) slotCol
        (fun _ => false) (letterStart n j + m)
        ((letterStrand ((bookWord w).take j)).symm z)) =
      letterFactors X (bookWord w)[j] (stageSlots w slotCol j) y := by
  rw [← map_stepFactor _ _ m hy]
  refine List.map_congr_left fun z _ => ?_
  rcases z with x | i
  · refine Prod.ext rfl (congrArg not ?_)
    show (after (rowTable n) ((bookFlips w).take (letterStart n j + m))
      ((wordIndex ((bookWord w).take j)).symm x)).2 = _
    rw [after_letterStart_add hj (Nat.lt_succ_iff.1 m.isLt)]
    rfl
  · rfl

end Stages

end FieldTheoryResults.Orbifold

end
