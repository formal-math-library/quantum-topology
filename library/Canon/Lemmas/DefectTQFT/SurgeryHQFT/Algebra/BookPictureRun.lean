/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Autonomous.SortWord
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookPicture
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookWindowFlips

/-!
# The picture of a letter as a programme

Brought from the order of its three blocks to that of the sweep, the bottom block in front and
the top one at the back, a row of a window lists the twelve things of the window between the rests
to the left and those to the right.  This carries the picture of a letter to the programme that is
swept through the window.  Two orders of the depths are needed, one for the flips and one for the
saddles; where they meet nothing is linked.

## Main definitions

* `DefectTQFT.NeutralBraiding.ofBraided`: the braiding of a braided category.
* `DefectTQFT.BookPicture.runRow`, `runStartRow`, `runLetterRow`: rows in the order of the sweep.

## Main results

* `DefectTQFT.BookPicture.letterPicture_programme`: the picture is the programme.
-/

open CategoryTheory MonoidalCategory Autonomous

noncomputable section

universe v u

namespace DefectTQFT

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]

variable (D) in
/-- All objects of a braided category, with the braiding. -/
def NeutralBraiding.ofBraided : NeutralBraiding D where
  mem _ := True
  tensor_mem _ _ := trivial
  β X _ Y := β_ X Y
  natural_left _ _ f Y := BraidedCategory.braiding_naturality_left f Y
  natural_right X _ _ _ f := BraidedCategory.braiding_naturality_right X f
  hexagon_forward X _ Y Z := BraidedCategory.hexagon_forward X Y Z
  hexagon_reverse X Y _ _ Z := BraidedCategory.hexagon_reverse X Y Z

namespace BookPicture

/-- A row in the order of the sweep. -/
def runRow (W : List Strand) : List Strand :=
  .rest 0 false :: .rest 1 false :: .rest 2 false :: W ++ [.rest 0 true, .rest 1 true, .rest 2 true]

/-- The row before the letter in the order of the sweep. -/
def runStartRow : List Strand :=
  runRow [.old 0, .old 1, .old 3, .slot false, .old 2, .old 4, .old 5, .old 7, .slot true,
    .old 6, .old 8, .old 9]

/-- The rows of the letter in the order of the sweep. -/
def runLetterRow : Fin 9 → List Strand
  | 0 => runRow [.old 0, .old 1, .old 3, .old 5, .old 7, .slot true, .slot false, .old 2,
      .new 0 false, .new 0 true, .old 8, .old 9]
  | 1 => runRow [.old 0, .old 1, .new 1 true, .new 1 false, .old 7, .slot true, .slot false,
      .old 2, .new 0 false, .new 0 true, .old 8, .old 9]
  | 2 => runRow [.old 0, .new 2 true, .new 2 false, .old 7, .slot true, .new 0 false,
      .new 1 false, .slot false, .old 2, .new 0 true, .old 8, .old 9]
  | 3 => runRow [.old 0, .new 2 true, .new 2 false, .old 7, .slot true, .new 0 false,
      .new 1 false, .slot false, .old 2, .new 3 false, .new 3 true, .old 9]
  | 4 => runRow [.old 0, .new 2 true, .new 2 false, .old 7, .slot true, .new 4 true,
      .new 4 false, .slot false, .old 2, .new 3 false, .new 3 true, .old 9]
  | 5 => runRow [.old 0, .new 2 true, .new 2 false, .old 7, .slot true, .new 4 true,
      .new 4 false, .slot false, .old 2, .new 3 false, .new 5 false, .new 5 true]
  | 6 => runRow [.old 0, .new 2 true, .new 2 false, .old 7, .slot true, .new 4 true, .new 6 true,
      .new 6 false, .slot false, .old 2, .new 3 false, .new 5 true]
  | 7 => runRow [.new 7 true, .new 7 false, .new 2 false, .old 7, .slot true, .new 4 true,
      .new 6 true, .new 6 false, .slot false, .old 2, .new 3 false, .new 5 true]
  | 8 => runRow [.new 7 true, .new 2 false, .old 7, .slot true, .new 8 false, .new 8 true,
      .new 6 true, .new 6 false, .slot false, .old 2, .new 3 false, .new 5 true]

/-- The depths during the flips. -/
def flipDepth (x : Strand) : ℕ :=
  [.rest 0 false, .old 0, .old 2, .old 4, .old 6, .old 8, .new 7 true, .new 7 false,
    .new 8 false, .new 8 true, .new 3 false, .new 0 true, .rest 0 true, .new 4 true,
    .rest 1 true, .new 3 true, .slot false, .new 1 false, .new 4 false, .new 0 false, .slot true,
    .new 2 true, .rest 1 false, .rest 2 false, .old 1, .old 3, .old 5, .old 7, .old 9,
    .new 1 true, .new 2 false, .new 6 true, .new 6 false, .new 5 false, .new 5 true,
      .rest 2 true].idxOf x

/-- The depths during the saddles. -/
def saddleDepth (x : Strand) : ℕ :=
  [.rest 0 false, .old 0, .old 2, .old 4, .old 6, .old 8, .new 0 true, .rest 0 true,
    .new 0 false, .rest 1 false, .slot false, .slot true, .rest 1 true, .new 1 false,
    .rest 2 false, .old 1, .old 3, .old 5, .old 7, .old 9, .new 1 true, .rest 2 true].idxOf x

/-- The sweep keeps the strands of a row. -/
theorem perm_runLetterRow : ∀ k : Fin 9, (letterRow k).Perm (runLetterRow k) := by
  decide +kernel

theorem perm_runStartRow : startRow.Perm runStartRow := by
  decide +kernel

/-- During the flips the strands lie at different depths. -/
theorem nodup_flipDepth : ∀ k : Fin 9, ((letterRow k).map flipDepth).Nodup := by
  decide +kernel

/-- During the saddles the strands lie at different depths. -/
theorem nodup_saddleDepth : (startRow.map saddleDepth).Nodup ∧
    ∀ k : Fin 2, ((letterRow (k.castLE (by decide))).map saddleDepth).Nodup := by
  decide +kernel

/-- The strands of a row, the two at `i` and `i + 1` first. -/
theorem perm_replaced (a b : Strand) (i : ℕ) (l : List Strand) :
    (replaced a b i l).Perm (a :: b :: (l.take i ++ l.drop (i + 2))) :=
  perm_flatMap_pair a b _ _

/-- Two rows with the same strands beside a pair have the same strands with another pair. -/
theorem perm_replaced_of_perm {a b : Strand} (a' b' : Strand) {i j : ℕ} {l m : List Strand}
    (h : (replaced a b i l).Perm (replaced a b j m)) :
    (replaced a' b' i l).Perm (replaced a' b' j m) :=
  (perm_replaced a' b' i l).trans ((((((perm_replaced a b i l).symm.trans
    (h.trans (perm_replaced a b j m))).cons_inv.cons_inv).cons b').cons a').trans
      (perm_replaced a' b' j m).symm)

/-- A morphism of the pair at one place of a row passes a change of order. -/
theorem pairAct_pairAt (o : Strand → D) {a b a' b' : Strand} (d : Strand → ℕ)
    (f : o a ⊗ o b ⟶ o a' ⊗ o b') (i j : ℕ) {l m : List Strand}
    (h : (replaced a b i l).Perm (replaced a b j m))
    (hd : ((replaced a b i l).map d).Nodup) (hd' : ((replaced a' b' i l).map d).Nodup)
    (hs : ∀ y ∈ l.take i, y ∈ m.drop (j + 2) → ∀ z ∈ [b, a', b'], d z < d y ↔ d a < d y)
    (hs' : ∀ y ∈ l.drop (i + 2), y ∈ m.take j → ∀ z ∈ [b, a', b'], d z < d y ↔ d a < d y) :
    pairAct o f (pairAt i l) ≫ braidTo o (sortWord d (replaced a' b' i l) (replaced a' b' j m))
        (braidList_sortWord (perm_replaced_of_perm a' b' h)) =
      braidTo o (sortWord d (replaced a b i l) (replaced a b j m)) (braidList_sortWord h) ≫
        pairAct o f (pairAt j m) :=
  pairAct_sortWord_of_perm o d f ((perm_replaced a b i l).symm.trans
      (h.trans (perm_replaced a b j m))).cons_inv.cons_inv
    (((perm_replaced a b i l).map d).nodup_iff.1 hd)
    (((perm_replaced a' b' i l).map d).nodup_iff.1 hd') hs hs' rfl rfl _ _

omit [MonoidalCategory D] [BraidedCategory D] in
/-- One square after another. -/
theorem paste_square {A B A' B' X X' : D} {a : A ⟶ B} {a' : A' ⟶ B'} {σ : A ⟶ A'}
    {τ : B ⟶ B'} {b : B ⟶ X} {b' : B' ⟶ X'} {υ : X ⟶ X'} (h : a ≫ τ = σ ≫ a')
    (h' : b ≫ υ = τ ≫ b') : (a ≫ b) ≫ υ = σ ≫ a' ≫ b' := by
  rw [Category.assoc, h', reassoc_of% h]

omit [MonoidalCategory D] [BraidedCategory D] in
/-- A square followed by a morphism. -/
theorem reassoc_square {A B A' B' X : D} {a : A ⟶ B} {a' : A' ⟶ B'} {σ : A ⟶ A'} {τ : B ⟶ B'}
    (h : a ≫ τ = σ ≫ a') (q : B' ⟶ X) : a ≫ τ ≫ q = σ ≫ a' ≫ q := by
  rw [reassoc_of% h]

variable (o : Strand → D)

/-- The turn between the flips and the saddles, before and after the change to the order of the
sweep. -/
theorem braid_turn :
    braidTo o [(8, false), (9, false), (10, false), (11, true), (12, true), (13, true)]
        (l := replaced (.old 1) (.new 1 true) 13 (letterRow 2)) (m := letterRow 1) rfl ≫
      braidTo o (sortWord saddleDepth (letterRow 1) (runLetterRow 1))
        (braidList_sortWord (perm_runLetterRow 1)) =
    braidTo o (sortWord flipDepth (replaced (.old 1) (.new 1 true) 13 (letterRow 2))
        (replaced (.old 1) (.new 1 true) 4 (runLetterRow 2)))
        (braidList_sortWord (perm_replaced_of_perm _ _ (perm_runLetterRow 2))) ≫
      braidTo o [(8, false), (9, false), (10, false), (7, false), (6, false)]
        (m := runLetterRow 1) rfl :=
  braidTo_square_of_isLayered o flipDepth saddleDepth
    (l := replaced (.old 1) (.new 1 true) 13 (letterRow 2)) (l₁ := letterRow 1)
    (l₁' := replaced (.old 1) (.new 1 true) 4 (runLetterRow 2)) (m := runLetterRow 1) rfl rfl
    (perm_replaced_of_perm _ _ (perm_runLetterRow 2)) (by decide +kernel) (nodup_saddleDepth.2 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The programme of a letter as coupons and words of crossings. -/
def runProgramme
    (f₀ : o (.new 0 false) ⊗ o (.new 0 true) ⟶ o (.old 4) ⊗ o (.old 6))
    (f₁ : o (.new 1 true) ⊗ o (.new 1 false) ⟶ o (.old 3) ⊗ o (.old 5))
    (f₂ : o (.new 2 true) ⊗ o (.new 2 false) ⟶ o (.old 1) ⊗ o (.new 1 true))
    (f₃ : o (.new 3 false) ⊗ o (.new 3 true) ⟶ o (.new 0 true) ⊗ o (.old 8))
    (f₄ : o (.new 4 true) ⊗ o (.new 4 false) ⟶ o (.new 0 false) ⊗ o (.new 1 false))
    (f₅ : o (.new 5 false) ⊗ o (.new 5 true) ⟶ o (.new 3 true) ⊗ o (.old 9))
    (f₆ : o (.new 6 true) ⊗ o (.new 6 false) ⟶ o (.new 4 false) ⊗ o (.new 5 false))
    (f₇ : o (.new 7 true) ⊗ o (.new 7 false) ⟶ o (.old 0) ⊗ o (.new 2 true))
    (f₈ : o (.new 8 false) ⊗ o (.new 8 true) ⟶ o (.new 7 false) ⊗ o (.new 4 true)) :
    listObj o (runLetterRow 8) ⟶ listObj o runStartRow :=
  pairAct o f₈ (pairAt 7 (runLetterRow 8)) ≫
    braidTo o [(6, false), (5, false), (4, false)]
      (m := runLetterRow 7) rfl ≫
  pairAct o f₇ (pairAt 3 (runLetterRow 7)) ≫
    braidTo o []
      (m := runLetterRow 6) rfl ≫
  pairAct o f₆ (pairAt 9 (runLetterRow 6)) ≫
    braidTo o [(10, false), (11, false), (12, false)]
      (m := runLetterRow 5) rfl ≫
  pairAct o f₅ (pairAt 13 (runLetterRow 5)) ≫
    braidTo o []
      (m := runLetterRow 4) rfl ≫
  pairAct o f₄ (pairAt 8 (runLetterRow 4)) ≫
    braidTo o []
      (m := runLetterRow 3) rfl ≫
  pairAct o f₃ (pairAt 12 (runLetterRow 3)) ≫
    braidTo o []
      (m := runLetterRow 2) rfl ≫
  pairAct o f₂ (pairAt 4 (runLetterRow 2)) ≫
    braidTo o [(8, false), (9, false), (10, false), (7, false), (6, false)]
      (m := runLetterRow 1) rfl ≫
  pairAct o f₁ (pairAt 5 (runLetterRow 1)) ≫
    braidTo o []
      (m := runLetterRow 0) rfl ≫
  pairAct o f₀ (pairAt 11 (runLetterRow 0)) ≫
    braidTo o [(8, false), (9, false), (10, false), (7, false), (8, false), (9, false), (6,
      false), (7, false),
      (8, false)]
      (m := runStartRow) rfl

/-- The picture of a letter carried to the order of the sweep. -/
theorem letterPicture_runProgramme
    (f₀ : o (.new 0 false) ⊗ o (.new 0 true) ⟶ o (.old 4) ⊗ o (.old 6))
    (f₁ : o (.new 1 true) ⊗ o (.new 1 false) ⟶ o (.old 3) ⊗ o (.old 5))
    (f₂ : o (.new 2 true) ⊗ o (.new 2 false) ⟶ o (.old 1) ⊗ o (.new 1 true))
    (f₃ : o (.new 3 false) ⊗ o (.new 3 true) ⟶ o (.new 0 true) ⊗ o (.old 8))
    (f₄ : o (.new 4 true) ⊗ o (.new 4 false) ⟶ o (.new 0 false) ⊗ o (.new 1 false))
    (f₅ : o (.new 5 false) ⊗ o (.new 5 true) ⟶ o (.new 3 true) ⊗ o (.old 9))
    (f₆ : o (.new 6 true) ⊗ o (.new 6 false) ⟶ o (.new 4 false) ⊗ o (.new 5 false))
    (f₇ : o (.new 7 true) ⊗ o (.new 7 false) ⟶ o (.old 0) ⊗ o (.new 2 true))
    (f₈ : o (.new 8 false) ⊗ o (.new 8 true) ⟶ o (.new 7 false) ⊗ o (.new 4 true)) :
    letterPicture o f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ ≫
        braidTo o (sortWord (startRow.idxOf ·) startRow runStartRow)
          (braidList_sortWord perm_runStartRow) =
      braidTo o (sortWord ((letterRow 8).idxOf ·) (letterRow 8) (runLetterRow 8))
          (braidList_sortWord (perm_runLetterRow 8)) ≫
        runProgramme o f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ := by
  have s₈ := pairAct_pairAt o flipDepth f₈ 2 7 (l := letterRow 8) (m := runLetterRow 8)
    (perm_runLetterRow 8) (nodup_flipDepth 8) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have s₇ := pairAct_pairAt o flipDepth f₇ 1 3 (l := letterRow 7) (m := runLetterRow 7)
    (perm_runLetterRow 7) (nodup_flipDepth 7) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have s₆ := pairAct_pairAt o flipDepth f₆ 14 9 (l := letterRow 6) (m := runLetterRow 6)
    (perm_runLetterRow 6) (nodup_flipDepth 6) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have s₅ := pairAct_pairAt o flipDepth f₅ 15 13 (l := letterRow 5) (m := runLetterRow 5)
    (perm_runLetterRow 5) (nodup_flipDepth 5) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have s₄ := pairAct_pairAt o flipDepth f₄ 8 8 (l := letterRow 4) (m := runLetterRow 4)
    (perm_runLetterRow 4) (nodup_flipDepth 4) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have s₃ := pairAct_pairAt o flipDepth f₃ 3 12 (l := letterRow 3) (m := runLetterRow 3)
    (perm_runLetterRow 3) (nodup_flipDepth 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have s₂ := pairAct_pairAt o flipDepth f₂ 13 4 (l := letterRow 2) (m := runLetterRow 2)
    (perm_runLetterRow 2) (nodup_flipDepth 2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have s₁ := pairAct_pairAt o saddleDepth f₁ 13 5 (l := letterRow 1) (m := runLetterRow 1)
    (perm_runLetterRow 1) (nodup_saddleDepth.2 1) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have s₀ := pairAct_pairAt o saddleDepth f₀ 3 11 (l := letterRow 0) (m := runLetterRow 0)
    (perm_runLetterRow 0) (nodup_saddleDepth.2 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have g₁ := braidTo_square_of_perm o flipDepth
    (w := [(3, false), (4, false), (5, false), (6, true), (7, true)])
    (w' := [(6, false), (5, false), (4, false)])
    (l := (replaced (.new 7 false) (.new 4 true) 2 (letterRow 8)))
    (l₁ := letterRow 7) (l₁' := (replaced (.new 7 false) (.new 4 true) 7 (runLetterRow 8)))
    (m := runLetterRow 7) (by decide +kernel) (by decide +kernel)
    (perm_replaced_of_perm _ _ (perm_runLetterRow 8)) (nodup_flipDepth 7) (by decide +kernel)
    (by decide +kernel)
  have g₂ := braidTo_square_of_perm o flipDepth
    (w := [(2, false), (3, false), (4, false), (5, true)])
    (w' := []) (l := (replaced (.old 0) (.new 2 true) 1 (letterRow 7)))
    (l₁ := letterRow 6) (l₁' := (replaced (.old 0) (.new 2 true) 3 (runLetterRow 7)))
    (m := runLetterRow 6) (by decide +kernel) (by decide +kernel)
    (perm_replaced_of_perm _ _ (perm_runLetterRow 7)) (nodup_flipDepth 6) (by decide +kernel)
    (by decide +kernel)
  have g₃ := braidTo_square_of_perm o flipDepth
    (w := [(13, false), (12, false), (11, false), (10, true), (9, true)])
    (w' := [(10, false), (11, false), (12, false)])
    (l := (replaced (.new 4 false) (.new 5 false) 14 (letterRow 6)))
    (l₁ := letterRow 5) (l₁' := (replaced (.new 4 false) (.new 5 false) 9 (runLetterRow 6)))
    (m := runLetterRow 5) (by decide +kernel) (by decide +kernel)
    (perm_replaced_of_perm _ _ (perm_runLetterRow 6)) (nodup_flipDepth 5) (by decide +kernel)
    (by decide +kernel)
  have g₄ := braidTo_square_of_perm o flipDepth
    (w := [(14, false), (13, false), (12, false), (11, true)])
    (w' := []) (l := (replaced (.new 3 true) (.old 9) 15 (letterRow 5)))
    (l₁ := letterRow 4) (l₁' := (replaced (.new 3 true) (.old 9) 13 (runLetterRow 5)))
    (m := runLetterRow 4) (by decide +kernel) (by decide +kernel)
    (perm_replaced_of_perm _ _ (perm_runLetterRow 5)) (nodup_flipDepth 4) (by decide +kernel)
    (by decide +kernel)
  have g₅ := braidTo_square_of_perm o flipDepth
    (w := [(7, false), (8, false), (9, false), (7, false), (8, false), (7, false), (10, false),
      (9, false), (8, false), (7, false), (6, false), (5, false), (4, true)])
    (w' := []) (l := (replaced (.new 0 false) (.new 1 false) 8 (letterRow 4)))
    (l₁ := letterRow 3) (l₁' := (replaced (.new 0 false) (.new 1 false) 8 (runLetterRow 4)))
    (m := runLetterRow 3) (by decide +kernel) (by decide +kernel)
    (perm_replaced_of_perm _ _ (perm_runLetterRow 4)) (nodup_flipDepth 3) (by decide +kernel)
    (by decide +kernel)
  have g₆ := braidTo_square_of_perm o flipDepth
    (w := [(7, false), (8, false), (9, false), (10, false), (11, false), (12, true)])
    (w' := []) (l := (replaced (.new 0 true) (.old 8) 3 (letterRow 3)))
    (l₁ := letterRow 2) (l₁' := (replaced (.new 0 true) (.old 8) 12 (runLetterRow 3)))
    (m := runLetterRow 2) (by decide +kernel) (by decide +kernel)
    (perm_replaced_of_perm _ _ (perm_runLetterRow 3)) (nodup_flipDepth 2) (by decide +kernel)
    (by decide +kernel)
  have g₈ := braidTo_square_of_perm o saddleDepth
    (w := [(7, false), (6, false), (5, true), (4, true), (3, true)])
    (w' := []) (l := (replaced (.old 3) (.old 5) 13 (letterRow 1)))
    (l₁ := letterRow 0) (l₁' := (replaced (.old 3) (.old 5) 5 (runLetterRow 1)))
    (m := runLetterRow 0) (by decide +kernel) (by decide +kernel)
    (perm_replaced_of_perm _ _ (perm_runLetterRow 1)) (nodup_saddleDepth.2 0) (by decide +kernel)
    (by decide +kernel)
  have p : (replaced (.old 4) (.old 6) 3 (letterRow 0)).Perm
      (replaced (.old 4) (.old 6) 11 (runLetterRow 0)) :=
    perm_replaced_of_perm _ _ (perm_runLetterRow 0)
  have e := braidTo_comp_of_isLayered o saddleDepth
    (w₁ := sortWord saddleDepth startRow (replaced (.old 4) (.old 6) 11 (runLetterRow 0)))
    (w₂ := [(8, false), (9, false), (10, false), (7, false), (8, false), (9, false), (6, false),
      (7, false), (8, false)]) (w := sortWord (startRow.idxOf ·) startRow runStartRow)
    (m := runStartRow) (braidList_sortWord p) (by decide +kernel)
    (braidList_sortWord perm_runStartRow) (isLayered_sortWord p nodup_saddleDepth.1)
    (by decide +kernel) (by decide +kernel)
  refine Eq.trans ?_ (congrArg (· ≫ _) (braidTo_congr o flipDepth
    (w := sortWord flipDepth (letterRow 8) (runLetterRow 8)) (m := runLetterRow 8)
    (isLayered_sortWord (perm_runLetterRow 8) (nodup_flipDepth 8)) (by decide +kernel)
    (braidList_sortWord (perm_runLetterRow 8)) (braidList_sortWord (perm_runLetterRow 8))))
  exact paste_square s₈ (paste_square g₁ (paste_square s₇ (paste_square g₂ (paste_square s₆
    (paste_square g₃ (paste_square s₅ (paste_square g₄ (paste_square s₄ (paste_square g₅
    (paste_square s₃ (paste_square g₆ (paste_square s₂ (paste_square (braid_turn o) (paste_square s₁
    (paste_square g₈ ((congrArg (_ ≫ ·) e.symm).trans
    (reassoc_square s₀ _)))))))))))))))))

end BookPicture

end DefectTQFT

end
