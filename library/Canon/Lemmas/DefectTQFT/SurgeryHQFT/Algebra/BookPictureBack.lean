/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookBackProgramme
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookPictureProgramme

/-!
# The picture of a letter run backwards as a programme

Brought to the order of the sweep, the picture of a letter run backwards is a row of coupons with
layered braids between them.  It differs from the programme of the window run backwards only in
the order of the two saddles, whose coupons lie at separate places.

## Main results

* `DefectTQFT.BookPicture.saddlesBack_eq`: the two saddles commute.
* `DefectTQFT.BookPicture.runProgrammeBack_eq`: the coupons and crossings are the programme.
* `DefectTQFT.BookPicture.letterPictureBack_programme`: so is the picture, between layered braids.
-/

open CategoryTheory MonoidalCategory Autonomous
open DefectTQFT.BookCells (flipProgrammeBack saddleProgrammeBack couponFront)

noncomputable section

universe v u

namespace DefectTQFT.BookPicture

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D] (o : Strand → D)

omit [MonoidalCategory D] [BraidedCategory D] in
/-- A square with two opposite sides undone. -/
theorem undo_square {A B A' B' : D} {a : A ⟶ B} {a' : B ⟶ A} {b : A' ⟶ B'} {b' : B' ⟶ A'}
    {s : B ⟶ B'} {t : A ⟶ A'} (h : a ≫ s = t ≫ b) (ha : a' ≫ a = 𝟙 B) (hb : b ≫ b' = 𝟙 A') :
    a' ≫ t = s ≫ b' := by
  rw [← Category.comp_id t, ← hb, ← reassoc_of% h, reassoc_of% ha]

/-- The saddles of the programme run backwards, the one of `1` first. -/
theorem saddlesBack_eq
    (g₀ : o (.old 4) ⊗ o (.old 6) ⟶ o (.new 0 false) ⊗ o (.new 0 true))
    (g₁ : o (.old 3) ⊗ o (.old 5) ⟶ o (.new 1 true) ⊗ o (.new 1 false)) {X : D}
    (q : listObj o (replaced (.old 1) (.new 1 true) 4 (runLetterRow 2)) ⟶ X) :
    braidTo o [(8, true), (7, true), (6, true), (9, true), (8, true), (7, true), (10, true),
      (9, true), (8, true)]
        (l := runStartRow) (m := replaced (.old 4) (.old 6) 11 (runLetterRow 0))
        (by decide +kernel) ≫
      pairAct o g₀ (pairAt 11 (runLetterRow 0)) ≫
      braidTo o [] (m := replaced (.old 3) (.old 5) 5 (runLetterRow 1)) rfl ≫
      pairAct o g₁ (pairAt 5 (runLetterRow 1)) ≫
      braidTo o [(6, true), (7, true), (10, true), (9, true), (8, true)]
        (m := replaced (.old 1) (.new 1 true) 4 (runLetterRow 2)) rfl ≫ q =
    braidTo o [(8, true), (7, true), (6, true)] (l := runStartRow)
        (m := replaced (.old 3) (.old 5) 5 turnedRow) (by decide +kernel) ≫
      pairAct o g₁ (pairAt 5 turnedRow) ≫
      braidTo o [(9, true), (8, true), (7, true), (6, true), (10, true), (9, true), (8, true),
        (7, true)]
        (m := replaced (.old 4) (.old 6) 11 saddleRow) rfl ≫
      pairAct o g₀ (pairAt 11 saddleRow) ≫
      braidTo o [(10, true), (9, true), (8, true)]
        (m := replaced (.old 1) (.new 1 true) 4 (runLetterRow 2)) rfl ≫ q := by
  let row := replaced (.old 4) (.old 6) 11 (runLetterRow 1)
  have a₁ := braidTo_comp o (w := [(8, true), (7, true), (6, true)])
    (w' := [(9, true), (8, true), (7, true), (10, true), (9, true), (8, true)])
    (l := runStartRow) (m := replaced (.old 3) (.old 5) 5 turnedRow)
    (n := replaced (.old 4) (.old 6) 11 (runLetterRow 0))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have a₂ := (braidTo_comp o
    (w := [(9, true), (8, true), (7, true), (10, true), (9, true), (8, true)])
    (w' := [(6, true), (7, true)]) (l := turnedRow) (m := row)
    (n := replaced (.old 4) (.old 6) 11 saddleRow)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (braidTo_congr o flipDepth
        (w' := [(9, true), (8, true), (7, true), (6, true), (10, true), (9, true), (8, true),
          (7, true)]) (by decide +kernel) (by decide +kernel) _ (by decide +kernel))
  have a₃ := pairAct_braidTo o g₀ (w := [(6, true), (7, true)]) (l := pairAt 11 (runLetterRow 1))
    (m := pairAt 11 saddleRow) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have a₄ := pairAct_braidTo o g₁
    (w := [(8, true), (7, true), (6, true), (9, true), (8, true), (7, true)])
    (l := pairAt 5 turnedRow) (m := pairAt 5 row)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have word : ∀ {l m : List Strand} {w w' : List (ℕ × Bool)} (e : w = w') (h : braidList w l = m),
      braidTo o w h = braidTo o w' (e ▸ h) := by
    rintro l m w _ rfl h; rfl
  rw [word (w := expandWord (pairE (.old 4) (.old 6)) [(6, true), (7, true)]
      (pairAt 11 (runLetterRow 1))) (w' := [(6, true), (7, true)]) (by decide +kernel),
    word (w := expandWord (pairE (.new 0 false) (.new 0 true)) [(6, true), (7, true)]
      (pairAt 11 (runLetterRow 1))) (w' := [(6, true), (7, true)]) (by decide +kernel)] at a₃
  rw [word (w := expandWord (pairE (.old 3) (.old 5))
      [(8, true), (7, true), (6, true), (9, true), (8, true), (7, true)] (pairAt 5 turnedRow))
      (w' := [(9, true), (8, true), (7, true), (10, true), (9, true), (8, true)])
      (by decide +kernel),
    word (w := expandWord (pairE (.new 1 true) (.new 1 false))
      [(8, true), (7, true), (6, true), (9, true), (8, true), (7, true)] (pairAt 5 turnedRow))
      (w' := [(9, true), (8, true), (7, true), (10, true), (9, true), (8, true)])
      (by decide +kernel)] at a₄
  have a₅ := braidTo_comp o (w := [(6, true), (7, true)]) (w' := [(10, true), (9, true), (8, true)])
    (l := runLetterRow 1) (m := saddleRow)
    (n := replaced (.old 1) (.new 1 true) 4 (runLetterRow 2))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have flat : ∀ {A B : D} (f : A ⟶ B), 𝟙 A ≫ f ≫ 𝟙 B = f := by simp
  let pre : List Strand := [.rest 0 false, .rest 1 false, .rest 2 false, .old 0, .old 1]
  let mid : List Strand := [.old 7, .slot true, .slot false, .old 2]
  let post : List Strand := [.old 8, .old 9, .rest 0 true, .rest 1 true, .rest 2 true]
  have nat : ∀ {A B A' B' R R' : D} (f : A ⊗ B ⟶ A' ⊗ B') (g : R ⟶ R'),
      A ◁ B ◁ g ≫ couponFront f R' = couponFront f R ≫ A' ◁ B' ◁ g := by
    intro A B A' B' R R' f g
    simp only [couponFront, Category.assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    simp
  let R := listObj o (mid ++ .old 4 :: .old 6 :: post)
  let R' := listObj o (mid ++ .new 0 false :: .new 0 true :: post)
  let g : R ⟶ R' := listWhiskerLeft o mid (a := .old 4 :: .old 6 :: post)
    (b := .new 0 false :: .new 0 true :: post) (couponFront g₀ (listObj o post))
  have p₀ := (pairAct_map o g₀ (pre ++ .old 3 :: .old 5 :: mid) post rfl rfl).trans (flat _)
  have p₀' := (pairAct_map o g₀ (pre ++ .new 1 true :: .new 1 false :: mid) post rfl rfl).trans
    (flat _)
  have p₁ := (pairAct_map o g₁ pre (mid ++ .new 0 false :: .new 0 true :: post) rfl rfl).trans
    (flat _)
  have p₁' := (pairAct_map o g₁ pre (mid ++ .old 4 :: .old 6 :: post) rfl rfl).trans (flat _)
  let u : listObj o (.old 3 :: .old 5 :: mid ++ .old 4 :: .old 6 :: post) ⟶
      listObj o (.old 3 :: .old 5 :: mid ++ .new 0 false :: .new 0 true :: post) :=
    o (.old 3) ◁ o (.old 5) ◁ g
  let v : listObj o (.old 3 :: .old 5 :: mid ++ .new 0 false :: .new 0 true :: post) ⟶
      listObj o (.new 1 true :: .new 1 false :: mid ++ .new 0 false :: .new 0 true :: post) :=
    couponFront g₁ R'
  let u' : listObj o (.new 1 true :: .new 1 false :: mid ++ .old 4 :: .old 6 :: post) ⟶
      listObj o (.new 1 true :: .new 1 false :: mid ++ .new 0 false :: .new 0 true :: post) :=
    o (.new 1 true) ◁ o (.new 1 false) ◁ g
  let v' : listObj o (.old 3 :: .old 5 :: mid ++ .old 4 :: .old 6 :: post) ⟶
      listObj o (.new 1 true :: .new 1 false :: mid ++ .old 4 :: .old 6 :: post) :=
    couponFront g₁ R
  have w : listWhiskerLeft o pre u ≫ listWhiskerLeft o pre v =
      listWhiskerLeft o pre v' ≫ listWhiskerLeft o pre u' :=
    (listWhiskerLeft_comp o pre u v).symm.trans
      ((congrArg (listWhiskerLeft o pre) (nat g₁ g)).trans (listWhiskerLeft_comp o pre v' u'))
  have a₆ : pairAct o g₀ (pairAt 11 (runLetterRow 0)) ≫ pairAct o g₁ (pairAt 5 (runLetterRow 1)) =
      pairAct o g₁ (pairAt 5 row) ≫ pairAct o g₀ (pairAt 11 (runLetterRow 1)) :=
    ((congrArg₂ (· ≫ ·) p₀ p₁).trans w).trans (congrArg₂ (· ≫ ·) p₁'.symm p₀'.symm)
  have chain : ∀ {A A₁ B B₁ C₁ C₁' E₀ E₁ E₂ E₃ : D} (b₁ : A ⟶ A₁) (b₂ : A₁ ⟶ B) {ab : A ⟶ B}
      (f₀ : B ⟶ B₁) (f₁ : B₁ ⟶ E₁) (f₁' : B ⟶ C₁') (f₀' : C₁' ⟶ E₁) (h₁ : A₁ ⟶ C₁)
      (b₃ : C₁ ⟶ C₁') (b₄ : C₁' ⟶ E₀) {bc : C₁ ⟶ E₀} (b₅ : E₁ ⟶ E₂) (h₀ : E₀ ⟶ E₂)
      (b₆ : E₂ ⟶ E₃) {ce : E₁ ⟶ E₃} {X : D} (q : E₃ ⟶ X),
      b₁ ≫ b₂ = ab → b₃ ≫ b₄ = bc → b₅ ≫ b₆ = ce → f₀ ≫ f₁ = f₁' ≫ f₀' →
      h₁ ≫ b₃ = b₂ ≫ f₁' → f₀' ≫ b₅ = b₄ ≫ h₀ →
      ab ≫ f₀ ≫ 𝟙 _ ≫ f₁ ≫ ce ≫ q = b₁ ≫ h₁ ≫ bc ≫ h₀ ≫ b₆ ≫ q := by
    intro A A₁ B B₁ C₁ C₁' E₀ E₁ E₂ E₃ b₁ b₂ ab f₀ f₁ f₁' f₀' h₁ b₃ b₄ bc b₅ h₀ b₆ ce X q
      e₁ e₂ e₃ e₄ e₅ e₆
    rw [← e₁, ← e₂, ← e₃]
    simp only [Category.id_comp, Category.assoc]
    rw [reassoc_of% e₄, reassoc_of% e₆, reassoc_of% e₅]
  have nil : ∀ (l : List Strand), braidTo o [] (l := l) (m := l) rfl = 𝟙 _ := fun l =>
    Category.comp_id _
  refine Eq.trans ?_ (chain _ _ _ _ _ _ _ _ _ _ _ _ q a₁ a₂ a₅ a₆ a₄ a₃)
  exact congrArg (fun z => _ ≫ _ ≫ z ≫ _) (nil (runLetterRow 0))

/-- The programme of a letter run backwards as coupons and words of crossings. -/
def runProgrammeBack
    (g₀ : o (.old 4) ⊗ o (.old 6) ⟶ o (.new 0 false) ⊗ o (.new 0 true))
    (g₁ : o (.old 3) ⊗ o (.old 5) ⟶ o (.new 1 true) ⊗ o (.new 1 false))
    (g₂ : o (.old 1) ⊗ o (.new 1 true) ⟶ o (.new 2 true) ⊗ o (.new 2 false))
    (g₃ : o (.new 0 true) ⊗ o (.old 8) ⟶ o (.new 3 false) ⊗ o (.new 3 true))
    (g₄ : o (.new 0 false) ⊗ o (.new 1 false) ⟶ o (.new 4 true) ⊗ o (.new 4 false))
    (g₅ : o (.new 3 true) ⊗ o (.old 9) ⟶ o (.new 5 false) ⊗ o (.new 5 true))
    (g₆ : o (.new 4 false) ⊗ o (.new 5 false) ⟶ o (.new 6 true) ⊗ o (.new 6 false))
    (g₇ : o (.old 0) ⊗ o (.new 2 true) ⟶ o (.new 7 true) ⊗ o (.new 7 false))
    (g₈ : o (.new 7 false) ⊗ o (.new 4 true) ⟶ o (.new 8 false) ⊗ o (.new 8 true)) :
    listObj o runStartRow ⟶ listObj o (runLetterRow 8) :=
  braidTo o [(8, true), (7, true), (6, true)] (m := replaced (.old 3) (.old 5) 5 turnedRow)
      (by decide +kernel) ≫
  pairAct o g₁ (pairAt 5 turnedRow) ≫
    braidTo o [(9, true), (8, true), (7, true), (6, true), (10, true), (9, true), (8, true),
        (7, true)]
      (m := replaced (.old 4) (.old 6) 11 saddleRow) rfl ≫
  pairAct o g₀ (pairAt 11 saddleRow) ≫
    braidTo o [(10, true), (9, true), (8, true)]
      (m := replaced (.old 1) (.new 1 true) 4 (runLetterRow 2)) rfl ≫
  pairAct o g₂ (pairAt 4 (runLetterRow 2)) ≫
    braidTo o []
      (m := replaced (.new 0 true) (.old 8) 12 (runLetterRow 3)) rfl ≫
  pairAct o g₃ (pairAt 12 (runLetterRow 3)) ≫
    braidTo o []
      (m := replaced (.new 0 false) (.new 1 false) 8 (runLetterRow 4)) rfl ≫
  pairAct o g₄ (pairAt 8 (runLetterRow 4)) ≫
    braidTo o []
      (m := replaced (.new 3 true) (.old 9) 13 (runLetterRow 5)) rfl ≫
  pairAct o g₅ (pairAt 13 (runLetterRow 5)) ≫
    braidTo o [(12, true), (11, true), (10, true)]
      (m := replaced (.new 4 false) (.new 5 false) 9 (runLetterRow 6)) rfl ≫
  pairAct o g₆ (pairAt 9 (runLetterRow 6)) ≫
    braidTo o []
      (m := replaced (.old 0) (.new 2 true) 3 (runLetterRow 7)) rfl ≫
  pairAct o g₇ (pairAt 3 (runLetterRow 7)) ≫
    braidTo o [(4, true), (5, true), (6, true)]
      (m := replaced (.new 7 false) (.new 4 true) 7 (runLetterRow 8)) rfl ≫
  pairAct o g₈ (pairAt 7 (runLetterRow 8))

/-- The picture of a letter run backwards, carried to the order of the sweep. -/
theorem letterPictureBack_runProgrammeBack
    (g₀ : o (.old 4) ⊗ o (.old 6) ⟶ o (.new 0 false) ⊗ o (.new 0 true))
    (g₁ : o (.old 3) ⊗ o (.old 5) ⟶ o (.new 1 true) ⊗ o (.new 1 false))
    (g₂ : o (.old 1) ⊗ o (.new 1 true) ⟶ o (.new 2 true) ⊗ o (.new 2 false))
    (g₃ : o (.new 0 true) ⊗ o (.old 8) ⟶ o (.new 3 false) ⊗ o (.new 3 true))
    (g₄ : o (.new 0 false) ⊗ o (.new 1 false) ⟶ o (.new 4 true) ⊗ o (.new 4 false))
    (g₅ : o (.new 3 true) ⊗ o (.old 9) ⟶ o (.new 5 false) ⊗ o (.new 5 true))
    (g₆ : o (.new 4 false) ⊗ o (.new 5 false) ⟶ o (.new 6 true) ⊗ o (.new 6 false))
    (g₇ : o (.old 0) ⊗ o (.new 2 true) ⟶ o (.new 7 true) ⊗ o (.new 7 false))
    (g₈ : o (.new 7 false) ⊗ o (.new 4 true) ⟶ o (.new 8 false) ⊗ o (.new 8 true)) :
    letterPictureBack o g₀ g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈ ≫
        braidTo o (sortWord ((letterRow 8).idxOf ·) (letterRow 8) (runLetterRow 8))
          (braidList_sortWord (perm_runLetterRow 8)) =
      braidTo o (sortWord (startRow.idxOf ·) startRow runStartRow)
          (braidList_sortWord perm_runStartRow) ≫
        runProgrammeBack o g₀ g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈ := by
  have s₀ := pairAct_pairAt o saddleDepth g₀ 3 11 (l := letterRow 0) (m := runLetterRow 0)
    (perm_replaced_of_perm _ _ (perm_runLetterRow 0)) (by decide +kernel) (nodup_saddleDepth.2 0)
    (by decide +kernel) (by decide +kernel)
  have s₁ := pairAct_pairAt o saddleDepth g₁ 13 5 (l := letterRow 1) (m := runLetterRow 1)
    (perm_replaced_of_perm _ _ (perm_runLetterRow 1)) (by decide +kernel) (nodup_saddleDepth.2 1)
    (by decide +kernel) (by decide +kernel)
  have s₂ := pairAct_pairAt o flipDepth g₂ 13 4 (l := letterRow 2) (m := runLetterRow 2)
    (perm_replaced_of_perm _ _ (perm_runLetterRow 2)) (by decide +kernel) (nodup_flipDepth 2)
    (by decide +kernel) (by decide +kernel)
  have s₃ := pairAct_pairAt o flipDepth g₃ 3 12 (l := letterRow 3) (m := runLetterRow 3)
    (perm_replaced_of_perm _ _ (perm_runLetterRow 3)) (by decide +kernel) (nodup_flipDepth 3)
    (by decide +kernel) (by decide +kernel)
  have s₄ := pairAct_pairAt o flipDepth g₄ 8 8 (l := letterRow 4) (m := runLetterRow 4)
    (perm_replaced_of_perm _ _ (perm_runLetterRow 4)) (by decide +kernel) (nodup_flipDepth 4)
    (by decide +kernel) (by decide +kernel)
  have s₅ := pairAct_pairAt o flipDepth g₅ 15 13 (l := letterRow 5) (m := runLetterRow 5)
    (perm_replaced_of_perm _ _ (perm_runLetterRow 5)) (by decide +kernel) (nodup_flipDepth 5)
    (by decide +kernel) (by decide +kernel)
  have s₆ := pairAct_pairAt o flipDepth g₆ 14 9 (l := letterRow 6) (m := runLetterRow 6)
    (perm_replaced_of_perm _ _ (perm_runLetterRow 6)) (by decide +kernel) (nodup_flipDepth 6)
    (by decide +kernel) (by decide +kernel)
  have s₇ := pairAct_pairAt o flipDepth g₇ 1 3 (l := letterRow 7) (m := runLetterRow 7)
    (perm_replaced_of_perm _ _ (perm_runLetterRow 7)) (by decide +kernel) (nodup_flipDepth 7)
    (by decide +kernel) (by decide +kernel)
  have s₈ := pairAct_pairAt o flipDepth g₈ 2 7 (l := letterRow 8) (m := runLetterRow 8)
    (perm_replaced_of_perm _ _ (perm_runLetterRow 8)) (by decide +kernel) (nodup_flipDepth 8)
    (by decide +kernel) (by decide +kernel)
  have t₁ := braidTo_square_of_perm o saddleDepth
    (w := [(3, false), (4, false), (5, false), (6, true), (7, true)])
    (w' := []) (l := letterRow 0)
    (l₁ := replaced (.old 3) (.old 5) 13 (letterRow 1)) (l₁' := runLetterRow 0)
    (m := replaced (.old 3) (.old 5) 5 (runLetterRow 1)) (by decide +kernel) (by decide +kernel)
    (perm_runLetterRow 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have P₂ := (braidTo_comp_of_isLayered o saddleDepth
    (w₁ := [(13, false), (12, false), (11, false), (10, true), (9, true), (8, true)])
    (w₂ := [(8, false), (9, false), (10, false), (11, true), (12, true), (13, true)]) (w := [])
    (l := letterRow 1) (l₁ := replaced (.old 1) (.new 1 true) 13 (letterRow 2)) (m := letterRow 1)
    rfl rfl rfl (by decide +kernel) (by decide +kernel) rfl).trans (Category.comp_id _)
  have W₂ := (braidTo_comp_of_isLayered o flipDepth
    (w₁ := [(8, false), (9, false), (10, false), (7, false), (6, false)])
    (w₂ := [(6, true), (7, true), (10, true), (9, true), (8, true)]) (w := [])
    (l := replaced (.old 1) (.new 1 true) 4 (runLetterRow 2)) (l₁ := runLetterRow 1)
    (m := replaced (.old 1) (.new 1 true) 4 (runLetterRow 2))
    rfl rfl rfl (by decide +kernel) (by decide +kernel) rfl).trans (Category.comp_id _)
  have t₂ := undo_square (braid_turn o) P₂ W₂
  have t₃ := braidTo_square_of_perm o flipDepth
    (w := [(12, false), (11, true), (10, true), (9, true), (8, true), (7, true)])
    (w' := []) (l := letterRow 2)
    (l₁ := replaced (.new 0 true) (.old 8) 3 (letterRow 3)) (l₁' := runLetterRow 2)
    (m := replaced (.new 0 true) (.old 8) 12 (runLetterRow 3)) (by decide +kernel)
    (by decide +kernel)
    (perm_runLetterRow 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have t₄ := braidTo_square_of_perm o flipDepth
    (w := [(4, false), (5, true), (6, true), (7, true), (8, true), (9, true), (10, true),
      (7, true), (8, true), (7, true), (9, true), (8, true), (7, true)])
    (w' := []) (l := letterRow 3)
    (l₁ := replaced (.new 0 false) (.new 1 false) 8 (letterRow 4)) (l₁' := runLetterRow 3)
    (m := replaced (.new 0 false) (.new 1 false) 8 (runLetterRow 4)) (by decide +kernel)
    (by decide +kernel)
    (perm_runLetterRow 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have t₅ := braidTo_square_of_perm o flipDepth
    (w := [(11, false), (12, true), (13, true), (14, true)])
    (w' := []) (l := letterRow 4)
    (l₁ := replaced (.new 3 true) (.old 9) 15 (letterRow 5)) (l₁' := runLetterRow 4)
    (m := replaced (.new 3 true) (.old 9) 13 (runLetterRow 5)) (by decide +kernel)
    (by decide +kernel)
    (perm_runLetterRow 4) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have t₆ := braidTo_square_of_perm o flipDepth
    (w := [(9, false), (10, false), (11, true), (12, true), (13, true)])
    (w' := [(12, true), (11, true), (10, true)]) (l := letterRow 5)
    (l₁ := replaced (.new 4 false) (.new 5 false) 14 (letterRow 6)) (l₁' := runLetterRow 5)
    (m := replaced (.new 4 false) (.new 5 false) 9 (runLetterRow 6)) (by decide +kernel)
    (by decide +kernel)
    (perm_runLetterRow 5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have t₇ := braidTo_square_of_perm o flipDepth (w := [(5, false), (4, true), (3, true), (2, true)])
    (w' := []) (l := letterRow 6)
    (l₁ := replaced (.old 0) (.new 2 true) 1 (letterRow 7)) (l₁' := runLetterRow 6)
    (m := replaced (.old 0) (.new 2 true) 3 (runLetterRow 7)) (by decide +kernel)
    (by decide +kernel)
    (perm_runLetterRow 6) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have t₈ := braidTo_square_of_perm o flipDepth
    (w := [(7, false), (6, false), (5, true), (4, true), (3, true)])
    (w' := [(4, true), (5, true), (6, true)]) (l := letterRow 7)
    (l₁ := replaced (.new 7 false) (.new 4 true) 2 (letterRow 8)) (l₁' := runLetterRow 7)
    (m := replaced (.new 7 false) (.new 4 true) 7 (runLetterRow 8)) (by decide +kernel)
    (by decide +kernel)
    (perm_runLetterRow 7) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p : (replaced (.old 4) (.old 6) 3 (letterRow 0)).Perm
      (replaced (.old 4) (.old 6) 11 (runLetterRow 0)) :=
    perm_replaced_of_perm _ _ (perm_runLetterRow 0)
  have e₀ := braidTo_comp_of_isLayered o saddleDepth
    (w₁ := sortWord (startRow.idxOf ·) startRow runStartRow)
    (w₂ := [(8, true), (7, true), (6, true), (9, true), (8, true), (7, true), (10, true),
      (9, true), (8, true)]) (w := sortWord saddleDepth startRow
        (replaced (.old 4) (.old 6) 11 (runLetterRow 0)))
    (l₁ := runStartRow) (m := replaced (.old 4) (.old 6) 11 (runLetterRow 0))
    (braidList_sortWord perm_runStartRow) rfl (braidList_sortWord p) (by decide +kernel)
    (by decide +kernel) (isLayered_sortWord p nodup_saddleDepth.1)
  refine Eq.trans (congrArg (_ ≫ ·) (braidTo_congr o flipDepth
    (w' := sortWord flipDepth (letterRow 8) (runLetterRow 8)) (m := runLetterRow 8)
    (by decide +kernel) (isLayered_sortWord (perm_runLetterRow 8) (nodup_flipDepth 8)) _
    (braidList_sortWord (perm_runLetterRow 8)))) ?_
  refine Eq.trans (paste_square s₀ (paste_square t₁ (paste_square s₁ (paste_square t₂
    (paste_square s₂ (paste_square t₃ (paste_square s₃ (paste_square t₄ (paste_square s₄
    (paste_square t₅ (paste_square s₅ (paste_square t₆ (paste_square s₆ (paste_square t₇
    (paste_square s₇ (paste_square t₈ s₈)))))))))))))))) ?_
  exact ((congrArg (· ≫ _) e₀.symm).trans (Category.assoc _ _ _)).trans
    (congrArg (_ ≫ ·) (saddlesBack_eq o g₀ g₁ _))

/-- **The composite of coupons and crossings is the programme of the window run backwards.** -/
theorem runProgrammeBack_eq
    (g₀ : o (.old 4) ⊗ o (.old 6) ⟶ o (.new 0 false) ⊗ o (.new 0 true))
    (g₁ : o (.old 3) ⊗ o (.old 5) ⟶ o (.new 1 true) ⊗ o (.new 1 false))
    (g₂ : o (.old 1) ⊗ o (.new 1 true) ⟶ o (.new 2 true) ⊗ o (.new 2 false))
    (g₃ : o (.new 0 true) ⊗ o (.old 8) ⟶ o (.new 3 false) ⊗ o (.new 3 true))
    (g₄ : o (.new 0 false) ⊗ o (.new 1 false) ⟶ o (.new 4 true) ⊗ o (.new 4 false))
    (g₅ : o (.new 3 true) ⊗ o (.old 9) ⟶ o (.new 5 false) ⊗ o (.new 5 true))
    (g₆ : o (.new 4 false) ⊗ o (.new 5 false) ⟶ o (.new 6 true) ⊗ o (.new 6 false))
    (g₇ : o (.old 0) ⊗ o (.new 2 true) ⟶ o (.new 7 true) ⊗ o (.new 7 false))
    (g₈ : o (.new 7 false) ⊗ o (.new 4 true) ⟶ o (.new 8 false) ⊗ o (.new 8 true)) :
    runProgrammeBack o g₀ g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈ =
      o (.rest 0 false) ◁ o (.rest 1 false) ◁ o (.rest 2 false) ◁
          (saddleProgrammeBack (NeutralBraiding.ofBraided D) g₀ g₁ trivial trivial trivial trivial
              (listObj o [.rest 0 true, .rest 1 true, .rest 2 true]) ≫
            flipProgrammeBack (NeutralBraiding.ofBraided D) g₂ g₃ g₄ g₅ g₆ g₇ g₈ trivial trivial
              trivial trivial (listObj o [.rest 0 true, .rest 1 true, .rest 2 true])) := by
  have coupon : ∀ {a b a' b' : Strand} (f : o a ⊗ o b ⟶ o a' ⊗ o b') (pre post : List Strand)
      (h : flatMap' (pairE a b) (pre.map some ++ none :: post.map some) = pre ++ a :: b :: post)
      (h' : pre ++ a' :: b' :: post =
        flatMap' (pairE a' b') (pre.map some ++ none :: post.map some)),
      pairAct o f (pre.map some ++ none :: post.map some) =
        (castIso o h).hom ≫ listWhiskerLeft o pre (a := a :: b :: post) (b := a' :: b' :: post)
          (couponFront f (listObj o post)) ≫ (castIso o h').hom :=
    fun f pre post h h' => pairAct_map o f pre post h h'
  have c₁ := coupon g₁
    [.rest 0 false, .rest 1 false, .rest 2 false, .old 0, .old 1]
    [.slot false, .old 2, .old 4, .old 7, .slot true, .old 6, .old 8, .old 9,
      .rest 0 true, .rest 1 true, .rest 2 true] rfl rfl
  have c₀ := coupon g₀
    [.rest 0 false, .rest 1 false, .rest 2 false, .old 0, .old 1, .new 1 true, .old 7,
      .slot true, .new 1 false, .slot false, .old 2]
    [.old 8, .old 9, .rest 0 true, .rest 1 true, .rest 2 true] rfl rfl
  have c₂ := coupon g₂
    [.rest 0 false, .rest 1 false, .rest 2 false, .old 0]
    [.old 7, .slot true, .new 0 false, .new 1 false, .slot false, .old 2, .new 0 true,
      .old 8, .old 9,
      .rest 0 true, .rest 1 true, .rest 2 true] rfl rfl
  have c₃ := coupon g₃
    [.rest 0 false, .rest 1 false, .rest 2 false, .old 0, .new 2 true, .new 2 false, .old 7,
      .slot true, .new 0 false, .new 1 false, .slot false, .old 2]
    [.old 9, .rest 0 true, .rest 1 true, .rest 2 true] rfl rfl
  have c₄ := coupon g₄
    [.rest 0 false, .rest 1 false, .rest 2 false, .old 0, .new 2 true, .new 2 false, .old 7,
      .slot true]
    [.slot false, .old 2, .new 3 false, .new 3 true, .old 9,
      .rest 0 true, .rest 1 true, .rest 2 true] rfl rfl
  have c₅ := coupon g₅
    [.rest 0 false, .rest 1 false, .rest 2 false, .old 0, .new 2 true, .new 2 false, .old 7,
      .slot true, .new 4 true, .new 4 false, .slot false, .old 2, .new 3 false]
    [.rest 0 true, .rest 1 true, .rest 2 true] rfl rfl
  have c₆ := coupon g₆
    [.rest 0 false, .rest 1 false, .rest 2 false, .old 0, .new 2 true, .new 2 false, .old 7,
      .slot true, .new 4 true]
    [.slot false, .old 2, .new 3 false, .new 5 true,
      .rest 0 true, .rest 1 true, .rest 2 true] rfl rfl
  have c₇ := coupon g₇
    [.rest 0 false, .rest 1 false, .rest 2 false]
    [.new 2 false, .old 7, .slot true, .new 4 true, .new 6 true, .new 6 false, .slot false,
      .old 2, .new 3 false, .new 5 true,
      .rest 0 true, .rest 1 true, .rest 2 true] rfl rfl
  have c₈ := coupon g₈
    [.rest 0 false, .rest 1 false, .rest 2 false, .new 7 true, .new 2 false, .old 7, .slot true]
    [.new 6 true, .new 6 false, .slot false, .old 2, .new 3 false, .new 5 true,
      .rest 0 true, .rest 1 true, .rest 2 true] rfl rfl
  have step : ∀ {A B X : D} {p q : A ⟶ B} {Y Y' : B ⟶ X},
      p = 𝟙 A ≫ q ≫ 𝟙 B → Y = Y' → p ≫ Y = q ≫ Y' := by
    rintro A B X p q Y Y' rfl rfl; simp
  have seg : ∀ {A B B₂ B₃ X : D} {a : A ⟶ B} {b : B ⟶ B₂} {c : B₂ ⟶ B₃} {Y Y' : B₃ ⟶ X},
      Y = Y' → ((a ≫ b ≫ c ≫ 𝟙 B₃) ≫ 𝟙 B₃) ≫ Y = a ≫ b ≫ c ≫ Y' := by
    rintro A B B₂ B₃ X a b c Y Y' rfl; simp
  have nil : ∀ {A X : D} {Y Y' : A ⟶ X}, Y = Y' → (𝟙 A ≫ 𝟙 A) ≫ Y = Y' := by
    rintro A X Y Y' rfl; simp
  have long : ∀ {A B₁ B₂ B₃ B₄ B₅ B₆ B₇ B X : D} {a₁ : A ⟶ B₁} {a₂ : B₁ ⟶ B₂} {a₃ : B₂ ⟶ B₃}
      {a₄ : B₃ ⟶ B₄} {a₅ : B₄ ⟶ B₅} {a₆ : B₅ ⟶ B₆} {a₇ : B₆ ⟶ B₇} {a₈ : B₇ ⟶ B}
      {Y Y' : B ⟶ X}, Y = Y' →
      ((a₁ ≫ a₂ ≫ a₃ ≫ a₄ ≫ a₅ ≫ a₆ ≫ a₇ ≫ a₈ ≫ 𝟙 B) ≫ 𝟙 B) ≫ Y =
        a₁ ≫ a₂ ≫ a₃ ≫ a₄ ≫ a₅ ≫ a₆ ≫ a₇ ≫ a₈ ≫ Y' := by
    intros _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e; subst e; simp
  have last : ∀ {A B : D} {p q : A ⟶ B}, p = 𝟙 A ≫ q ≫ 𝟙 B → p = q := by
    rintro A B p q rfl; simp
  refine Eq.trans (seg (step c₁ (long (step c₀ (seg (step c₂ (nil (step c₃ (nil (step c₄ (nil
    (step c₅ (seg (step c₆ (nil (step c₇ (seg (last c₈)))))))))))))))))) ?_
  simp only [flipProgrammeBack, saddleProgrammeBack, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rfl

/-- **The picture of a letter run backwards is the programme of the window run backwards**,
between the layered braids to the order of the sweep. -/
theorem letterPictureBack_programme
    (g₀ : o (.old 4) ⊗ o (.old 6) ⟶ o (.new 0 false) ⊗ o (.new 0 true))
    (g₁ : o (.old 3) ⊗ o (.old 5) ⟶ o (.new 1 true) ⊗ o (.new 1 false))
    (g₂ : o (.old 1) ⊗ o (.new 1 true) ⟶ o (.new 2 true) ⊗ o (.new 2 false))
    (g₃ : o (.new 0 true) ⊗ o (.old 8) ⟶ o (.new 3 false) ⊗ o (.new 3 true))
    (g₄ : o (.new 0 false) ⊗ o (.new 1 false) ⟶ o (.new 4 true) ⊗ o (.new 4 false))
    (g₅ : o (.new 3 true) ⊗ o (.old 9) ⟶ o (.new 5 false) ⊗ o (.new 5 true))
    (g₆ : o (.new 4 false) ⊗ o (.new 5 false) ⟶ o (.new 6 true) ⊗ o (.new 6 false))
    (g₇ : o (.old 0) ⊗ o (.new 2 true) ⟶ o (.new 7 true) ⊗ o (.new 7 false))
    (g₈ : o (.new 7 false) ⊗ o (.new 4 true) ⟶ o (.new 8 false) ⊗ o (.new 8 true)) :
    letterPictureBack o g₀ g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈ ≫
        braidTo o (sortWord ((letterRow 8).idxOf ·) (letterRow 8) (runLetterRow 8))
          (braidList_sortWord (perm_runLetterRow 8)) =
      braidTo o (sortWord (startRow.idxOf ·) startRow runStartRow)
          (braidList_sortWord perm_runStartRow) ≫
        o (.rest 0 false) ◁ o (.rest 1 false) ◁ o (.rest 2 false) ◁
          (saddleProgrammeBack (NeutralBraiding.ofBraided D) g₀ g₁ trivial trivial trivial trivial
              (listObj o [.rest 0 true, .rest 1 true, .rest 2 true]) ≫
            flipProgrammeBack (NeutralBraiding.ofBraided D) g₂ g₃ g₄ g₅ g₆ g₇ g₈ trivial trivial
              trivial trivial (listObj o [.rest 0 true, .rest 1 true, .rest 2 true])) :=
  (letterPictureBack_runProgrammeBack o g₀ g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈).trans
    (congrArg (_ ≫ ·) (runProgrammeBack_eq o g₀ g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈))

end DefectTQFT.BookPicture

end
