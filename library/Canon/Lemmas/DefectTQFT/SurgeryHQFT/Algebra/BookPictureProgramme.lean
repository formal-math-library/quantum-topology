/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookPictureRun

/-!
# The picture of a letter and the programme of the window

The coupons and crossings of a letter in the order of the sweep differ from the programme of the
window only in the order of the two saddles, whose coupons lie at separate places.

## Main results

* `DefectTQFT.BookPicture.saddles_eq`: the two saddles commute.
* `DefectTQFT.BookPicture.runProgramme_eq`: the composite is the programme of the window.
* `DefectTQFT.BookPicture.letterPicture_programme`: so is the picture, between layered braids.
-/

open CategoryTheory MonoidalCategory Autonomous
open DefectTQFT.BookCells (flipProgramme saddleProgramme couponFront)

noncomputable section

universe v u

namespace DefectTQFT.BookPicture

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D] (o : Strand → D)


/-- The row between the saddles, that of `0` next. -/
def saddleRow : List Strand :=
  runRow [.old 0, .old 1, .new 1 true, .old 7, .slot true, .new 1 false, .slot false, .old 2,
    .new 0 false, .new 0 true, .old 8, .old 9]

/-- The row between the saddles, that of `0` done. -/
def turnedRow : List Strand :=
  runRow [.old 0, .old 1, .new 1 true, .new 1 false, .slot false, .old 2, .old 4, .old 7,
    .slot true, .old 6, .old 8, .old 9]
/-- The saddles of the programme, the one of `0` first. -/
theorem saddles_eq (f₀ : o (.new 0 false) ⊗ o (.new 0 true) ⟶ o (.old 4) ⊗ o (.old 6))
    (f₁ : o (.new 1 true) ⊗ o (.new 1 false) ⟶ o (.old 3) ⊗ o (.old 5)) :
    braidTo o [(8, false), (9, false), (10, false), (7, false), (6, false)]
        (l := replaced (.old 1) (.new 1 true) 4 (runLetterRow 2)) (m := runLetterRow 1)
        (by decide +kernel) ≫
      pairAct o f₁ (pairAt 5 (runLetterRow 1)) ≫
      braidTo o [] (m := runLetterRow 0) rfl ≫
      pairAct o f₀ (pairAt 11 (runLetterRow 0)) ≫
      braidTo o [(8, false), (9, false), (10, false), (7, false), (8, false), (9, false),
          (6, false), (7, false), (8, false)] (m := runStartRow) rfl =
    braidTo o [(8, false), (9, false), (10, false)] (m := saddleRow) (by decide +kernel) ≫
      pairAct o f₀ (pairAt 11 saddleRow) ≫
      braidTo o [(7, false), (8, false), (9, false), (10, false), (6, false), (7, false), (8,
        false),
          (9, false)] (m := turnedRow) rfl ≫
      pairAct o f₁ (pairAt 5 turnedRow) ≫
      braidTo o [(6, false), (7, false), (8, false)] (m := runStartRow) (by decide +kernel) := by
  let row := replaced (.old 4) (.old 6) 11 (runLetterRow 1)
  have a₁ := braidTo_comp o (w := [(8, false), (9, false), (10, false)])
    (w' := [(7, false), (6, false)]) (l := replaced (.old 1) (.new 1 true) 4 (runLetterRow 2))
    (m := saddleRow) (n := runLetterRow 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have a₂ := (braidTo_comp o (w := [(7, false), (6, false)])
    (w' := [(8, false), (9, false), (10, false), (7, false), (8, false), (9, false)])
    (l := replaced (.old 4) (.old 6) 11 saddleRow) (m := row) (n := turnedRow)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (braidTo_congr o flipDepth (w' := [(7, false), (8, false), (9, false), (10, false),
        (6, false), (7, false), (8, false), (9, false)]) (by decide +kernel) (by decide +kernel) _
        (by decide +kernel))
  have a₃ := pairAct_braidTo o f₀ (w := [(7, false), (6, false)]) (l := pairAt 11 saddleRow)
    (m := pairAt 11 (runLetterRow 1)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have a₄ := pairAct_braidTo o f₁
    (w := [(7, false), (8, false), (9, false), (6, false), (7, false), (8, false)])
    (l := pairAt 5 row) (m := pairAt 5 turnedRow)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have word : ∀ {l m : List Strand} {w w' : List (ℕ × Bool)} (e : w = w') (h : braidList w l = m),
      braidTo o w h = braidTo o w' (e ▸ h) := by
    rintro l m w _ rfl h; rfl
  rw [word (w := expandWord (pairE (.new 0 false) (.new 0 true)) [(7, false), (6, false)]
      (pairAt 11 saddleRow)) (w' := [(7, false), (6, false)]) (by decide +kernel),
    word (w := expandWord (pairE (.old 4) (.old 6)) [(7, false), (6, false)]
      (pairAt 11 saddleRow)) (w' := [(7, false), (6, false)]) (by decide +kernel)] at a₃
  rw [word (w := expandWord (pairE (.new 1 true) (.new 1 false))
      [(7, false), (8, false), (9, false), (6, false), (7, false), (8, false)] (pairAt 5 row))
      (w' := [(8, false), (9, false), (10, false), (7, false), (8, false), (9, false)])
      (by decide +kernel),
    word (w := expandWord (pairE (.old 3) (.old 5))
      [(7, false), (8, false), (9, false), (6, false), (7, false), (8, false)] (pairAt 5 row))
      (w' := [(8, false), (9, false), (10, false), (7, false), (8, false), (9, false)])
      (by decide +kernel)] at a₄
  have a₅ := braidTo_comp o
    (w := [(8, false), (9, false), (10, false), (7, false), (8, false), (9, false)])
    (w' := [(6, false), (7, false), (8, false)]) (l := replaced (.old 4) (.old 6) 11
      (runLetterRow 0)) (m := replaced (.old 3) (.old 5) 5 turnedRow) (n := runStartRow)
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
  let g : listObj o (mid ++ .new 0 false :: .new 0 true :: post) ⟶
      listObj o (mid ++ .old 4 :: .old 6 :: post) :=
    listWhiskerLeft o mid (a := .new 0 false :: .new 0 true :: post)
      (b := .old 4 :: .old 6 :: post) (couponFront f₀ (listObj o post))
  have p₀ := (pairAct_map o f₀ (pre ++ .new 1 true :: .new 1 false :: mid) post rfl rfl).trans
    (flat _)
  have p₀' := (pairAct_map o f₀ (pre ++ .old 3 :: .old 5 :: mid) post rfl rfl).trans (flat _)
  have p₁ := (pairAct_map o f₁ pre (mid ++ .new 0 false :: .new 0 true :: post) rfl rfl).trans
    (flat _)
  have p₁' := (pairAct_map o f₁ pre (mid ++ .old 4 :: .old 6 :: post) rfl rfl).trans (flat _)
  let R := listObj o (mid ++ .new 0 false :: .new 0 true :: post)
  let R' := listObj o (mid ++ .old 4 :: .old 6 :: post)
  let u : listObj o (.new 1 true :: .new 1 false :: mid ++ .new 0 false :: .new 0 true :: post) ⟶
      listObj o (.new 1 true :: .new 1 false :: mid ++ .old 4 :: .old 6 :: post) :=
    o (.new 1 true) ◁ o (.new 1 false) ◁ g
  let v : listObj o (.new 1 true :: .new 1 false :: mid ++ .old 4 :: .old 6 :: post) ⟶
      listObj o (.old 3 :: .old 5 :: mid ++ .old 4 :: .old 6 :: post) := couponFront f₁ R'
  let u' : listObj o (.old 3 :: .old 5 :: mid ++ .new 0 false :: .new 0 true :: post) ⟶
      listObj o (.old 3 :: .old 5 :: mid ++ .old 4 :: .old 6 :: post) :=
    o (.old 3) ◁ o (.old 5) ◁ g
  let v' : listObj o (.new 1 true :: .new 1 false :: mid ++ .new 0 false :: .new 0 true :: post) ⟶
      listObj o (.old 3 :: .old 5 :: mid ++ .new 0 false :: .new 0 true :: post) := couponFront f₁ R
  have w : listWhiskerLeft o pre u ≫ listWhiskerLeft o pre v =
      listWhiskerLeft o pre v' ≫ listWhiskerLeft o pre u' :=
    (listWhiskerLeft_comp o pre u v).symm.trans
      ((congrArg (listWhiskerLeft o pre) (nat f₁ g)).trans (listWhiskerLeft_comp o pre v' u'))
  have a₆ : pairAct o f₀ (pairAt 11 (runLetterRow 1)) ≫ pairAct o f₁ (pairAt 5 row) =
      pairAct o f₁ (pairAt 5 (runLetterRow 1)) ≫ pairAct o f₀ (pairAt 11 (runLetterRow 0)) :=
    ((congrArg₂ (· ≫ ·) p₀ p₁').trans w).trans (congrArg₂ (· ≫ ·) p₁.symm p₀'.symm)
  have chain : ∀ {A B B₂ C₀ X X' X₂ X₂' T E : D} (b₁ : A ⟶ B) (b₂ : B ⟶ B₂) {ab : A ⟶ B₂}
      (f : B ⟶ C₀) (f' : B₂ ⟶ X) (b₃ : C₀ ⟶ X) (b₄ : X ⟶ X₂) {bc : C₀ ⟶ X₂} (h : X₂ ⟶ T)
      (h' : X ⟶ X') (b₅ : X' ⟶ T) (b₆ : T ⟶ E) {ce : X' ⟶ E} (u : B₂ ⟶ X₂') (u' : X₂' ⟶ X'),
      b₁ ≫ b₂ = ab → b₃ ≫ b₄ = bc → f ≫ b₃ = b₂ ≫ f' → b₄ ≫ h = h' ≫ b₅ → b₅ ≫ b₆ = ce →
      f' ≫ h' = u ≫ u' → ab ≫ u ≫ 𝟙 _ ≫ u' ≫ ce = b₁ ≫ f ≫ bc ≫ h ≫ b₆ := by
    intro A B B₂ C₀ X X' X₂ X₂' T E b₁ b₂ ab f f' b₃ b₄ bc h h' b₅ b₆ ce u u' e₁ e₂ e₃ e₄ e₅ e₆
    rw [← e₁, ← e₂, ← e₅]
    simp only [Category.id_comp, Category.assoc]
    rw [reassoc_of% e₃, reassoc_of% e₄, reassoc_of% e₆]
  have nil : ∀ (l : List Strand), braidTo o [] (l := l) (m := l) rfl = 𝟙 _ := fun l =>
    Category.comp_id _
  refine Eq.trans ?_ (chain _ _ _ _ _ _ _ _ _ _ _ _ a₁ a₂ a₃ a₄.symm a₅ a₆)
  exact congrArg (fun z => _ ≫ _ ≫ z ≫ _) (nil (runLetterRow 0))

/-- **The composite of coupons and crossings is the programme of the window.** -/
theorem runProgramme_eq
    (f₀ : o (.new 0 false) ⊗ o (.new 0 true) ⟶ o (.old 4) ⊗ o (.old 6))
    (f₁ : o (.new 1 true) ⊗ o (.new 1 false) ⟶ o (.old 3) ⊗ o (.old 5))
    (f₂ : o (.new 2 true) ⊗ o (.new 2 false) ⟶ o (.old 1) ⊗ o (.new 1 true))
    (f₃ : o (.new 3 false) ⊗ o (.new 3 true) ⟶ o (.new 0 true) ⊗ o (.old 8))
    (f₄ : o (.new 4 true) ⊗ o (.new 4 false) ⟶ o (.new 0 false) ⊗ o (.new 1 false))
    (f₅ : o (.new 5 false) ⊗ o (.new 5 true) ⟶ o (.new 3 true) ⊗ o (.old 9))
    (f₆ : o (.new 6 true) ⊗ o (.new 6 false) ⟶ o (.new 4 false) ⊗ o (.new 5 false))
    (f₇ : o (.new 7 true) ⊗ o (.new 7 false) ⟶ o (.old 0) ⊗ o (.new 2 true))
    (f₈ : o (.new 8 false) ⊗ o (.new 8 true) ⟶ o (.new 7 false) ⊗ o (.new 4 true)) :
    runProgramme o f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ =
      o (.rest 0 false) ◁ o (.rest 1 false) ◁ o (.rest 2 false) ◁
        (flipProgramme (NeutralBraiding.ofBraided D) f₂ f₃ f₄ f₅ f₆ f₇ f₈ trivial trivial trivial
            trivial (listObj o [.rest 0 true, .rest 1 true, .rest 2 true]) ≫
          saddleProgramme (NeutralBraiding.ofBraided D) f₀ f₁ trivial trivial trivial trivial
            (listObj o [.rest 0 true, .rest 1 true, .rest 2 true])) := by
  have coupon : ∀ {a b a' b' : Strand} (f : o a ⊗ o b ⟶ o a' ⊗ o b') (pre post : List Strand)
      (h : flatMap' (pairE a b) (pre.map some ++ none :: post.map some) = pre ++ a :: b :: post)
      (h' : pre ++ a' :: b' :: post =
        flatMap' (pairE a' b') (pre.map some ++ none :: post.map some)),
      pairAct o f (pre.map some ++ none :: post.map some) =
        (castIso o h).hom ≫ listWhiskerLeft o pre (a := a :: b :: post) (b := a' :: b' :: post)
          (couponFront f (listObj o post)) ≫ (castIso o h').hom :=
    fun f pre post h h' => pairAct_map o f pre post h h'
  have c₈ := coupon f₈
    [.rest 0 false, .rest 1 false, .rest 2 false, .new 7 true, .new 2 false, .old 7, .slot true]
    [.new 6 true, .new 6 false, .slot false, .old 2, .new 3 false, .new 5 true, .rest 0 true,
      .rest 1 true, .rest 2 true] rfl rfl
  have c₇ := coupon f₇
    [.rest 0 false, .rest 1 false, .rest 2 false]
    [.new 2 false, .old 7, .slot true, .new 4 true, .new 6 true, .new 6 false, .slot false,
      .old 2, .new 3 false, .new 5 true, .rest 0 true, .rest 1 true, .rest 2 true] rfl rfl
  have c₆ := coupon f₆
    [.rest 0 false, .rest 1 false, .rest 2 false, .old 0, .new 2 true, .new 2 false, .old 7,
      .slot true, .new 4 true]
    [.slot false, .old 2, .new 3 false, .new 5 true, .rest 0 true, .rest 1 true,
      .rest 2 true] rfl rfl
  have c₅ := coupon f₅
    [.rest 0 false, .rest 1 false, .rest 2 false, .old 0, .new 2 true, .new 2 false, .old 7,
      .slot true, .new 4 true, .new 4 false, .slot false, .old 2, .new 3 false]
    [.rest 0 true, .rest 1 true, .rest 2 true] rfl rfl
  have c₄ := coupon f₄
    [.rest 0 false, .rest 1 false, .rest 2 false, .old 0, .new 2 true, .new 2 false, .old 7,
      .slot true]
    [.slot false, .old 2, .new 3 false, .new 3 true, .old 9, .rest 0 true, .rest 1 true,
      .rest 2 true] rfl rfl
  have c₃ := coupon f₃
    [.rest 0 false, .rest 1 false, .rest 2 false, .old 0, .new 2 true, .new 2 false, .old 7,
      .slot true, .new 0 false, .new 1 false, .slot false, .old 2]
    [.old 9, .rest 0 true, .rest 1 true, .rest 2 true] rfl rfl
  have c₂ := coupon f₂
    [.rest 0 false, .rest 1 false, .rest 2 false, .old 0]
    [.old 7, .slot true, .new 0 false, .new 1 false, .slot false, .old 2, .new 0 true, .old 8,
      .old 9, .rest 0 true, .rest 1 true, .rest 2 true] rfl rfl
  have c₀ := coupon f₀
    [.rest 0 false, .rest 1 false, .rest 2 false, .old 0, .old 1, .new 1 true, .old 7,
      .slot true, .new 1 false, .slot false, .old 2]
    [.old 8, .old 9, .rest 0 true, .rest 1 true, .rest 2 true] rfl rfl
  have c₁ := coupon f₁
    [.rest 0 false, .rest 1 false, .rest 2 false, .old 0, .old 1]
    [.slot false, .old 2, .old 4, .old 7, .slot true, .old 6, .old 8, .old 9, .rest 0 true,
      .rest 1 true, .rest 2 true] rfl rfl
  have step : ∀ {A B X : D} {p q : A ⟶ B} {Y Y' : B ⟶ X},
      p = 𝟙 A ≫ q ≫ 𝟙 B → Y = Y' → p ≫ Y = q ≫ Y' := by
    rintro A B X p q Y Y' rfl rfl; simp
  have seg : ∀ {A B B₂ B₃ X : D} {a : A ⟶ B} {b : B ⟶ B₂} {c : B₂ ⟶ B₃} {Y Y' : B₃ ⟶ X},
      Y = Y' → ((a ≫ b ≫ c ≫ 𝟙 B₃) ≫ 𝟙 B₃) ≫ Y = a ≫ b ≫ c ≫ Y' := by
    rintro A B B₂ B₃ X a b c Y Y' rfl; simp
  have nil : ∀ {A X : D} {Y Y' : A ⟶ X}, Y = Y' → (𝟙 A ≫ 𝟙 A) ≫ Y = Y' := by
    rintro A X Y Y' rfl; simp
  have last : ∀ {A B B₂ B₃ : D} {a : A ⟶ B} {b : B ⟶ B₂} {c : B₂ ⟶ B₃},
      (a ≫ b ≫ c ≫ 𝟙 B₃) ≫ 𝟙 B₃ = a ≫ b ≫ c := by simp
  have long : ∀ {A B₁ B₂ B₃ B₄ B₅ B₆ B₇ B X : D} {a₁ : A ⟶ B₁} {a₂ : B₁ ⟶ B₂} {a₃ : B₂ ⟶ B₃}
      {a₄ : B₃ ⟶ B₄} {a₅ : B₄ ⟶ B₅} {a₆ : B₅ ⟶ B₆} {a₇ : B₆ ⟶ B₇} {a₈ : B₇ ⟶ B}
      {Y Y' : B ⟶ X}, Y = Y' →
      ((a₁ ≫ a₂ ≫ a₃ ≫ a₄ ≫ a₅ ≫ a₆ ≫ a₇ ≫ a₈ ≫ 𝟙 B) ≫ 𝟙 B) ≫ Y =
        a₁ ≫ a₂ ≫ a₃ ≫ a₄ ≫ a₅ ≫ a₆ ≫ a₇ ≫ a₈ ≫ Y' := by
    intros _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e; subst e; simp
  refine Eq.trans (b := pairAct o f₈ (pairAt 7 (runLetterRow 8)) ≫
    braidTo o [(6, false), (5, false), (4, false)] (m := runLetterRow 7) rfl ≫
    pairAct o f₇ (pairAt 3 (runLetterRow 7)) ≫ braidTo o [] (m := runLetterRow 6) rfl ≫
    pairAct o f₆ (pairAt 9 (runLetterRow 6)) ≫
    braidTo o [(10, false), (11, false), (12, false)] (m := runLetterRow 5) rfl ≫
    pairAct o f₅ (pairAt 13 (runLetterRow 5)) ≫ braidTo o [] (m := runLetterRow 4) rfl ≫
    pairAct o f₄ (pairAt 8 (runLetterRow 4)) ≫ braidTo o [] (m := runLetterRow 3) rfl ≫
    pairAct o f₃ (pairAt 12 (runLetterRow 3)) ≫ braidTo o [] (m := runLetterRow 2) rfl ≫
    pairAct o f₂ (pairAt 4 (runLetterRow 2)) ≫
    (braidTo o [(8, false), (9, false), (10, false)] (m := saddleRow) (by decide +kernel) ≫
      pairAct o f₀ (pairAt 11 saddleRow) ≫
      braidTo o [(7, false), (8, false), (9, false), (10, false), (6, false), (7, false), (8,
        false),
          (9, false)] (m := turnedRow) rfl ≫
      pairAct o f₁ (pairAt 5 turnedRow) ≫
      braidTo o [(6, false), (7, false), (8, false)] (m := runStartRow) (by decide +kernel))) ?_ ?_
  · exact congrArg (fun z => _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ z)
      (saddles_eq o f₀ f₁)
  refine Eq.trans (step c₈ (seg (step c₇ (nil (step c₆ (seg (step c₅ (nil (step c₄ (nil
    (step c₃ (nil (step c₂ (seg (step c₀ (long (step c₁ last))))))))))))))))) ?_
  simp only [flipProgramme, saddleProgramme, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rfl

/-- **The picture of a letter is the programme of the window**, between the layered braids to the
order of the sweep. -/
theorem letterPicture_programme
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
        braidTo o (sortWord (startRow.idxOf ·) startRow runStartRow) (m := runStartRow)
          (by decide +kernel) =
      braidTo o (sortWord ((letterRow 8).idxOf ·) (letterRow 8) (runLetterRow 8))
          (m := runLetterRow 8) (by decide +kernel) ≫
        o (.rest 0 false) ◁ o (.rest 1 false) ◁ o (.rest 2 false) ◁
          (flipProgramme (NeutralBraiding.ofBraided D) f₂ f₃ f₄ f₅ f₆ f₇ f₈ trivial trivial trivial
              trivial (listObj o [.rest 0 true, .rest 1 true, .rest 2 true]) ≫
            saddleProgramme (NeutralBraiding.ofBraided D) f₀ f₁ trivial trivial trivial trivial
              (listObj o [.rest 0 true, .rest 1 true, .rest 2 true])) :=
  (letterPicture_runProgramme o f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈).trans
    (congrArg (_ ≫ ·) (runProgramme_eq o f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈))

end DefectTQFT.BookPicture

end
