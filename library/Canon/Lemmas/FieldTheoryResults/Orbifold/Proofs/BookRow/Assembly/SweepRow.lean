/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.SlotBraid
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookWindows.Operators

/-!
# The row at rest in the order of the sweep

The letters of a row at rest stand in three blocks, the bottom fan, the slots and the top fan; in
the order of the sweep they run from the left corner through gaps and slots to the right corner.
The window of a letter stands between a front and a back of this order, whose blocks are the rests
of the window.

## Main definitions

* `FieldTheoryResults.Orbifold.sweepWord`: the letters of a row at rest with their blocks, in that order.
* `FieldTheoryResults.Orbifold.windowFront`, `windowBack`, `windowLetter`: the parts at a window.

## Main results

* `FieldTheoryResults.Orbifold.map_rowWord_sweep`: the blocks of the sweep are the row at rest.
* `FieldTheoryResults.Orbifold.map_restStrands_segment`: the blocks of the parts are the rests of a window.
-/

open Autonomous
open Braid.BraidGroup (adjSwap)
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.BookPicture (Strand blockDepth)
open DefectTQFT.BookPage (pictureStrands)

universe u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} (X : C)

/-- A letter of a row with its block. -/
abbrev SweepLetter (C : Type u) : Type u :=
  Fin 3 × (C × Bool)

/-- The block of a letter. -/
abbrev sweepDepth (x : SweepLetter C) : ℕ :=
  x.1.val

/-- The two triangles of a gap. -/
abbrev gapWord : List (SweepLetter C) :=
  [(0, (X, true)), (2, (X, false))]

/-- The two triangles and the object of a slot. -/
abbrev slotWord (s : C) : List (SweepLetter C) :=
  [(2, (X, true)), (1, (s, false)), (0, (X, false))]

/-- The order of the sweep after the first gap. -/
def gapsTail : ∀ {n : ℕ}, (Fin n → C) → List (SweepLetter C)
  | 0, _ => [(2, (X, true))]
  | _ + 1, sl => slotWord X (sl 0) ++ (gapWord X ++ gapsTail fun s => sl s.succ)

/-- The order of the sweep after the left corner. -/
def gapsWord {n : ℕ} (sl : Fin n → C) : List (SweepLetter C) :=
  gapWord X ++ gapsTail X sl

/-- **The letters of a row at rest with their blocks, in the order of the sweep.** -/
def sweepWord {n : ℕ} (sl : Fin n → C) : List (SweepLetter C) :=
  (0, (X, false)) :: gapsWord X sl

/-- The order of the sweep between the left corner and a window. -/
def windowFront : ∀ {n : ℕ}, Fin (n - 1) → (Fin n → C) → List (SweepLetter C)
  | 0, i, _ => i.elim0
  | 1, i, _ => i.elim0
  | _ + 2, ⟨0, _⟩, _ => []
  | n + 2, ⟨i + 1, hi⟩, sl =>
    gapWord X ++ slotWord X (sl 0) ++
      windowFront (n := n + 1) ⟨i, by omega⟩ fun s => sl s.succ

/-- The order of the sweep after a window. -/
def windowBack : ∀ {n : ℕ}, Fin (n - 1) → (Fin n → C) → List (SweepLetter C)
  | 0, i, _ => i.elim0
  | 1, i, _ => i.elim0
  | _ + 2, ⟨0, _⟩, sl => gapsTail X fun s => sl s.succ.succ
  | n + 2, ⟨i + 1, hi⟩, sl => windowBack (n := n + 1) ⟨i, by omega⟩ fun s => sl s.succ

variable {n : ℕ}

/-- **The letter of an entry of a window**, with its block before and after the letter. -/
def windowLetter (a : Fin (n - 1) × Bool) (sl : Fin n → C) : Strand → SweepLetter C
  | .rest b _ => (b, (X, false))
  | .slot c => (1, (sl (slotSlit a c), false))
  | .old i => (⟨2 * (i.val % 2), by omega⟩, (X, oldUp i))
  | .new m c => (if (m = 7 ∧ c = true) ∨ m = 8 ∨ (m = 3 ∧ c = false) then 0 else 2, (X, newUp m c))

theorem sweepDepth_windowLetter (a : Fin (n - 1) × Bool) (sl : Fin n → C) (s : Strand) :
    sweepDepth (windowLetter X a sl s) = blockDepth s := by
  rcases s with ⟨b, r⟩ | c | i | ⟨m, c⟩
  iterate 3 rfl
  simp only [windowLetter, blockDepth, sweepDepth]
  split_ifs <;> rfl

/-- The letters of a window behind one more slot. -/
theorem windowLetter_succ {i : ℕ} (hi : i + 1 < n + 2 - 1) (b : Bool) (sl : Fin (n + 2) → C) :
    windowLetter X (n := n + 2) (⟨i + 1, hi⟩, b) sl =
      windowLetter X (n := n + 1) (⟨i, by omega⟩, b) fun s => sl s.succ := by
  funext s
  rcases s with _ | c | _ | _ <;> try rfl
  simp only [windowLetter, slotSlit]
  split_ifs <;> rfl

/-- The window of a letter with the left slit above stands in the sweep after it. -/
theorem gapsWord_windowStart : ∀ {n : ℕ} (i : Fin (n - 1)) (sl : Fin n → C),
    gapsWord X (sl ∘ adjSwap n i) = windowFront X i sl ++
      (BookPicture.windowStart.map (windowLetter X (i, true) sl) ++ windowBack X i sl)
  | 0, i, _ => i.elim0
  | 1, i, _ => i.elim0
  | n + 2, ⟨0, h⟩, sl => by
    have e : ∀ s : Fin n, adjSwap (n + 2) ⟨0, h⟩ s.succ.succ = s.succ.succ := fun s =>
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have e₀ : adjSwap (n + 2) ⟨0, h⟩ 0 = 1 := Equiv.swap_apply_left _ _
    have e₁ : adjSwap (n + 2) ⟨0, h⟩ (Fin.succ 0) = 0 := Equiv.swap_apply_right _ _
    simp only [gapsWord, gapsTail, windowFront, windowBack, Function.comp_apply, e, e₀, e₁]
    simp [BookPicture.windowStart, windowLetter, slotSlit, oldUp]
  | n + 2, ⟨i + 1, hi⟩, sl => by
    have e₀ : adjSwap (n + 2) ⟨i + 1, hi⟩ 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have e : (fun s => (sl ∘ adjSwap (n + 2) ⟨i + 1, hi⟩) s.succ) =
        (fun s => sl s.succ) ∘ adjSwap (n + 1) ⟨i, by omega⟩ :=
      funext fun s => congrArg sl (adjSwap_succ_apply i (by omega) s)
    have ih := gapsWord_windowStart (n := n + 1) ⟨i, by omega⟩ fun s => sl s.succ
    rw [← e] at ih
    simp only [gapsWord, windowFront, windowBack, windowLetter_succ, List.append_assoc]
      at ih ⊢
    rw [← ih]
    simp [gapsTail, e₀]

/-- It stands in the sweep before it. -/
theorem gapsWord_windowEnd : ∀ {n : ℕ} (i : Fin (n - 1)) (sl : Fin n → C),
    gapsWord X sl = windowFront X i sl ++
      (BookPicture.windowEnd.map (windowLetter X (i, true) sl) ++ windowBack X i sl)
  | 0, i, _ => i.elim0
  | 1, i, _ => i.elim0
  | n + 2, ⟨0, h⟩, sl => by
    simp [gapsWord, gapsTail, windowFront, windowBack, BookPicture.windowEnd, windowLetter, slotSlit, oldUp,
      newUp]
  | n + 2, ⟨i + 1, hi⟩, sl => by
    have ih := gapsWord_windowEnd (n := n + 1) ⟨i, by omega⟩ fun s => sl s.succ
    simp only [gapsWord, windowFront, windowBack, windowLetter_succ, List.append_assoc]
      at ih ⊢
    rw [← ih]
    simp [gapsTail]

/-- The three blocks of the sweep after the first gap. -/
theorem filter_gapsTail : ∀ {n : ℕ} (sl : Fin n → C),
    (gapsTail X sl).filter (fun x => sweepDepth x == 0) =
        (List.finRange n).flatMap (fun _ => [(0, (X, false)), (0, (X, true))]) ∧
      (gapsTail X sl).filter (fun x => sweepDepth x == 1) =
        (List.finRange n).map (fun s => (1, (sl s, false))) ∧
      (gapsTail X sl).filter (fun x => sweepDepth x == 2) =
        (List.finRange n).flatMap (fun _ => [(2, (X, true)), (2, (X, false))]) ++ [(2, (X, true))]
  | 0, sl => by simp [gapsTail]
  | n + 1, sl => by
    obtain ⟨h₀, h₁, h₂⟩ := filter_gapsTail fun s => sl s.succ
    simp [gapsTail, List.finRange_succ, List.flatMap_map, Function.comp_def, h₀, h₁, h₂]

/-- The blocks of the sweep are the row at rest. -/
theorem map_rowWord_sweep (sl : Fin n → C) :
    rowWord X sl = ((sweepWord X sl).filter (fun x => sweepDepth x == 0) ++
      ((sweepWord X sl).filter (fun x => sweepDepth x == 1) ++
        (sweepWord X sl).filter (fun x => sweepDepth x == 2))).map Prod.snd := by
  obtain ⟨h₀, h₁, h₂⟩ := filter_gapsTail X sl
  have hf : ∀ b, fanList n b = .inr (.inl (0, b)) ::
      (List.finRange n).flatMap fun k => [.inl (k, b), .inr (.inl (k.succ, b))] := fun b =>
    DefectTQFT.BookPage.flatMap_step (fun g => (.inr (.inl (g, b)) : Index n)) fun k => .inl (k, b)
  simp only [rowWord, pictureStrands, hf]
  simp [sweepWord, gapsWord, h₀, h₁, h₂, List.map_flatMap, pageFactor, rowTable, rowClockwise,
    Function.comp_def]

/-- The blocks of the sweep before a window. -/
theorem filter_windowFront : ∀ {n : ℕ} (i : Fin (n - 1)) (sl : Fin n → C),
    (windowFront X i sl).filter (fun x => sweepDepth x == 0) =
        (List.finRange i.val).flatMap (fun _ => [(0, (X, true)), (0, (X, false))]) ∧
      (windowFront X i sl).filter (fun x => sweepDepth x == 1) =
        (((List.finRange n).map sl).take i).map (fun s => (1, (s, false))) ∧
      (windowFront X i sl).filter (fun x => sweepDepth x == 2) =
        (List.finRange i.val).flatMap (fun _ => [(2, (X, false)), (2, (X, true))])
  | 0, i, _ => i.elim0
  | 1, i, _ => i.elim0
  | n + 2, ⟨0, h⟩, sl => by simp [windowFront]
  | n + 2, ⟨i + 1, hi⟩, sl => by
    obtain ⟨h₀, h₁, h₂⟩ := filter_windowFront (n := n + 1) ⟨i, by omega⟩ fun s => sl s.succ
    simp [windowFront, List.finRange_succ, List.flatMap_map, Function.comp_def, h₀, h₁, h₂]

/-- The blocks of the sweep after a window. -/
theorem filter_windowBack : ∀ {n : ℕ} (i : Fin (n - 1)) (sl : Fin n → C),
    (windowBack X i sl).filter (fun x => sweepDepth x == 0) =
        (List.finRange (n - (i.val + 2))).flatMap (fun _ => [(0, (X, false)), (0, (X, true))]) ∧
      (windowBack X i sl).filter (fun x => sweepDepth x == 1) =
        (((List.finRange n).map sl).drop (i + 2)).map (fun s => (1, (s, false))) ∧
      (windowBack X i sl).filter (fun x => sweepDepth x == 2) =
        (List.finRange (n - (i.val + 2))).flatMap (fun _ => [(2, (X, true)), (2, (X, false))]) ++
          [(2, (X, true))]
  | 0, i, _ => i.elim0
  | 1, i, _ => i.elim0
  | n + 2, ⟨0, h⟩, sl => by
    obtain ⟨h₀, h₁, h₂⟩ := filter_gapsTail X fun s : Fin n => sl s.succ.succ
    exact ⟨h₀, h₁.trans (by simp [List.finRange_succ, Function.comp_def]), h₂⟩
  | n + 2, ⟨i + 1, hi⟩, sl => by
    obtain ⟨h₀, h₁, h₂⟩ := filter_windowBack (n := n + 1) ⟨i, by omega⟩ fun s => sl s.succ
    have e : n + 2 - (i + 1 + 2) = n + 1 - (i + 2) := by omega
    refine ⟨h₀.trans (by simp only; rw [e]), h₁.trans ?_, h₂.trans (by simp only; rw [e])⟩
    simp [List.finRange_succ, Function.comp_def]

/-- **The blocks of the parts beside a window are its rests.** -/
theorem map_restStrands_segment (a : Fin (n - 1) × Bool) (sl : Fin n → C) (b : Fin 3) (r : Bool) :
    (restStrands a.1 b r).map (pageFactor X sl) =
      (BookPicture.segment sweepDepth ((0, (X, false)) :: windowFront X a.1 sl) (windowBack X a.1 sl) b r).map
        Prod.snd := by
  obtain ⟨f₀, f₁, f₂⟩ := filter_windowFront X a.1 sl
  obtain ⟨b₀, b₁, b₂⟩ := filter_windowBack X a.1 sl
  have hl : ((List.finRange n).map sl).take a.1 =
      (List.finRange a.1).map (fun k : Fin a.1 => sl ⟨k, by omega⟩) :=
    List.ext_getElem (by simp; omega) fun k _ _ => by simp
  have hr : ((List.finRange n).map sl).drop (a.1 + 2) =
      (List.finRange (n - (a.1 + 2))).map (fun k : Fin (n - (a.1 + 2)) =>
        sl ⟨a.1 + 2 + k, by omega⟩) :=
    List.ext_getElem (by simp) fun k _ _ => by simp
  fin_cases b <;> cases r <;>
    simp [BookPicture.segment, restStrands, fanLeft, fanRight, f₀, f₁, f₂, b₀, b₁, b₂, hl, hr,
      List.map_flatMap, pageFactor, rowTable, rowClockwise, Function.comp_def]

end FieldTheoryResults.Orbifold

end
