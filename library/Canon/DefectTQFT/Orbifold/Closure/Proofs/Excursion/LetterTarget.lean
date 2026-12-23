/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.TargetAbsorb
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.NegativeAbsorb

/-!
# What a letter absorbs after it at the strands of its segments

The last flips of a letter with the left slit above make the lines of two contractions at each
segment of its window, and those of a letter with the left slit below the lines of the other two.
Each is absorbed by the flip that makes its lines, after moving through the flips behind it.

## Main results

* `FurtherProofs.Orbifold.turnedProgramme_absorb_leftTail`, `turnedProgramme_absorb_rightHead`,
  `turnedProgramme_absorb_leftOuter`, `turnedProgramme_absorb_rightSlit`: the left slit above.
* `FurtherProofs.Orbifold.turnedProgrammeBar_absorb_leftSlit`,
  `turnedProgrammeBar_absorb_rightOuter`, `turnedProgrammeBar_absorb_leftHead`,
  `turnedProgrammeBar_absorb_rightTail`: the left slit below.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj ComonObj DefectTQFT
open DefectTQFT.SpecialOrbifoldDatum DefectTQFT.BookCells
open FieldTheoryResults.Orbifold

universe w v u

noncomputable section

namespace FurtherProofs.Orbifold

section Flips

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ A₉ Aᵢ Aⱼ B₃ B₅ C₄ C₆ D₁ D₅ E₄ E₈ F₃ F₆ G₄ G₉ H₄ H₆ I₀ I₅ J₀ J₃
    I J : C}
  {n₂ : A₁ ⊗ B₅ ⟶ D₅ ⊗ D₁} {n₃ : C₄ ⊗ A₈ ⟶ E₈ ⊗ E₄} {n₄ : C₆ ⊗ B₃ ⟶ F₃ ⊗ F₆}
  {n₅ : E₄ ⊗ A₉ ⟶ G₄ ⊗ G₉} {n₆ : F₆ ⊗ G₄ ⟶ H₄ ⊗ H₆} {n₇ : A₀ ⊗ D₅ ⟶ I₅ ⊗ I₀}
  {n₈ : I₀ ⊗ F₃ ⟶ J₀ ⊗ J₃}
  {m₀ : C₆ ⊗ C₄ ⟶ A₄ ⊗ A₆} {m₁ : B₅ ⊗ B₃ ⟶ A₃ ⊗ A₅} {m₂ : D₅ ⊗ D₁ ⟶ A₁ ⊗ B₅}
  {m₃ : E₈ ⊗ E₄ ⟶ C₄ ⊗ A₈} {m₄ : F₃ ⊗ F₆ ⟶ C₆ ⊗ B₃} {m₅ : G₄ ⊗ G₉ ⟶ E₄ ⊗ A₉}
  {m₆ : H₄ ⊗ H₆ ⟶ F₆ ⊗ G₄} {m₇ : I₅ ⊗ I₀ ⟶ A₀ ⊗ D₅} {m₈ : J₀ ⊗ J₃ ⟶ I₀ ⊗ F₃}

/-- An endomorphism of an object and the fifth, one passage at a time. -/
theorem outerPast_eq (k : I ⊗ J ⟶ I ⊗ J) (D A B R : C) :
    outerPast k D A B R = passFront I D _ ≫ D ◁ (passFront I A _ ≫ A ◁ (passFront I B _ ≫
      B ◁ couponFront k R ≫ passFrontInv I B _) ≫ passFrontInv I A _) ≫ passFrontInv I D _ := by
  have hs : ∀ (X : C) {Y Z U : C} (t : Y ⟶ J ⊗ Z) (u : J ⊗ Z ⟶ U),
      passFront I X Y ≫ X ◁ (I ◁ t ≫ couponFront k Z ≫ I ◁ u) ≫ passFrontInv I X U =
        I ◁ (X ◁ t ≫ passFrontInv J X Z) ≫ couponFront k (X ⊗ Z) ≫
          I ◁ (passFront J X Z ≫ X ◁ u) := fun X Y Z U t u => by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [whisker_passFrontInv, ← whisker_passFront_assoc,
      reassoc_of% couponFront_passBetween k X Z]
  rw [couponFront_passBetween k B R, hs A, hs D]
  simp only [outerPast, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **The flips absorb behind the first two slots** what their last flip absorbs. -/
theorem flipProgrammeBack_absorb_eighth {k : J₀ ⊗ J₃ ⟶ J₀ ⊗ J₃} (hk : n₈ ≫ k = n₈) (R : C) :
    flipProgrammeBack (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (NeutralBraiding.ofBraided C)
          n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial trivial R ≫
        I₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ couponFront k _ =
      flipProgrammeBack (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (NeutralBraiding.ofBraided C)
          n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial trivial R := by
  rw [flipProgrammeBack_eq_tail]
  simp only [Category.assoc]
  rw [lastFlips_behind n₇, couponFront_comp, hk]

/-- **The flips absorb behind the middle gap** what their fifth flip absorbs. -/
theorem flipProgrammeBack_absorb_sixth {k : H₄ ⊗ H₆ ⟶ H₄ ⊗ H₆} (hk : n₆ ≫ k = n₆) (R : C) :
    flipProgrammeBack (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (NeutralBraiding.ofBraided C)
          n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial trivial R ≫
        I₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ J₀ ◁ J₃ ◁ couponFront k _ =
      flipProgrammeBack (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (NeutralBraiding.ofBraided C)
          n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial trivial R := by
  rw [flipProgrammeBack_eq_tail]
  simp only [Category.assoc]
  rw [lastFlips_behind n₇, ← whisker_couponFront n₈, lastFlips_front n₇]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
    Category.assoc, couponFront_comp, hk]

/-- **The flips absorb at the outer lines** what their sixth flip absorbs and carries there. -/
theorem flipProgrammeBack_absorb_outer {k : I₅ ⊗ I₀ ⟶ I₅ ⊗ I₀} {k' : I₅ ⊗ J₀ ⟶ I₅ ⊗ J₀}
    (hk : n₇ ≫ k = n₇)
    (h : ∀ R, couponFront k (F₃ ⊗ R) ≫ I₅ ◁ couponFront n₈ R =
      I₅ ◁ couponFront n₈ R ≫ couponFront k' (J₃ ⊗ R)) (R : C) :
    flipProgrammeBack (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (NeutralBraiding.ofBraided C)
          n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial trivial R ≫ outerPast k' D₁ A₇ Aⱼ _ =
      flipProgrammeBack (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (NeutralBraiding.ofBraided C)
          n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial trivial R := by
  rw [flipProgrammeBack_eq_tail]
  simp only [Category.assoc]
  have e := move_outer h D₁ A₇ Aⱼ (H₄ ⊗ (H₆ ⊗ (Aᵢ ⊗ (A₂ ⊗ (E₈ ⊗ (G₉ ⊗ R))))))
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at e ⊢
  rw [← e, couponFront_comp_assoc, hk]

/-- **The flips absorb round the second slot** what their fourth flip absorbs and carries there. -/
theorem flipProgrammeBack_absorb_slit {k : G₄ ⊗ G₉ ⟶ G₄ ⊗ G₉} {k' : H₆ ⊗ G₉ ⟶ H₆ ⊗ G₉}
    (hk : n₅ ≫ k = n₅)
    (h : ∀ R, F₆ ◁ couponFront k R ≫ couponFront n₆ (G₉ ⊗ R) =
      couponFront n₆ (G₉ ⊗ R) ≫ H₄ ◁ couponFront k' R) (R : C) :
    flipProgrammeBack (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (NeutralBraiding.ofBraided C)
          n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial trivial R ≫
        I₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ J₀ ◁ J₃ ◁ H₄ ◁ endPast k' Aᵢ A₂ E₈ R =
      flipProgrammeBack (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (NeutralBraiding.ofBraided C)
          n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial trivial R := by
  rw [flipProgrammeBack_eq_tail]
  simp only [Category.assoc]
  rw [lastFlips_behind n₇, ← whisker_couponFront n₈, lastFlips_front n₇]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  have e : F₆ ◁ (Aᵢ ◁ A₂ ◁ (E₈ ◁ couponFront n₅ R ≫ passFront E₈ G₄ (G₉ ⊗ R)) ≫
          pullTwo Aᵢ A₂ G₄ (E₈ ⊗ (G₉ ⊗ R))) ≫
        couponFront n₆ (Aᵢ ⊗ (A₂ ⊗ (E₈ ⊗ (G₉ ⊗ R)))) ≫ H₄ ◁ endPast k' Aᵢ A₂ E₈ R =
      F₆ ◁ (Aᵢ ◁ A₂ ◁ (E₈ ◁ couponFront n₅ R ≫ passFront E₈ G₄ (G₉ ⊗ R)) ≫
          pullTwo Aᵢ A₂ G₄ (E₈ ⊗ (G₉ ⊗ R))) ≫
        couponFront n₆ (Aᵢ ⊗ (A₂ ⊗ (E₈ ⊗ (G₉ ⊗ R)))) := by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← move_lastSlit h]
    simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
      couponFront_comp, hk]
  rw [e]

/-- What the last flip absorbs, the flips absorb. -/
theorem flipProgramme_absorb_front {k : A₁ ⊗ B₅ ⟶ A₁ ⊗ B₅} (hk : m₂ ≫ k = m₂) (R : C) :
    flipProgramme (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (NeutralBraiding.ofBraided C)
          m₂ m₃ m₄ m₅ m₆ m₇ m₈ trivial trivial trivial trivial R ≫ A₀ ◁ couponFront k _ =
      flipProgramme (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (NeutralBraiding.ofBraided C)
          m₂ m₃ m₄ m₅ m₆ m₇ m₈ trivial trivial trivial trivial R := by
  simp only [flipProgramme, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, couponFront_comp,
    hk]

/-- What the last flip but one absorbs, the flips absorb. -/
theorem flipProgramme_absorb_back {k : C₄ ⊗ A₈ ⟶ C₄ ⊗ A₈} (hk : m₃ ≫ k = m₃) (R : C) :
    flipProgramme (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (NeutralBraiding.ofBraided C)
          m₂ m₃ m₄ m₅ m₆ m₇ m₈ trivial trivial trivial trivial R ≫
        A₀ ◁ A₁ ◁ B₅ ◁ A₇ ◁ Aⱼ ◁ C₆ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront k _ =
      flipProgramme (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (NeutralBraiding.ofBraided C)
          m₂ m₃ m₄ m₅ m₆ m₇ m₈ trivial trivial trivial trivial R := by
  simp only [flipProgramme, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← whisker_couponFront m₂]
  simp only [MonoidalCategory.whiskerLeft_comp]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
    couponFront_comp, hk]

/-- **The saddles absorb round the left slot** what the second saddle absorbs. -/
theorem saddleProgramme_absorb_slit {k : A₃ ⊗ A₅ ⟶ A₃ ⊗ A₅} (hk : m₁ ≫ k = m₁) (R : C) :
    saddleProgramme (A₀ := A₀) (A₁ := A₁) (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (A₈ := A₈)
          (A₉ := A₉) (NeutralBraiding.ofBraided C) m₀ m₁ trivial trivial trivial trivial R ≫
        A₀ ◁ A₁ ◁ endPast k Aᵢ A₂ A₄ _ =
      saddleProgramme (A₀ := A₀) (A₁ := A₁) (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (A₈ := A₈)
          (A₉ := A₉) (NeutralBraiding.ofBraided C) m₀ m₁ trivial trivial trivial trivial R := by
  simp only [saddleProgramme, endPast, slitFlip, pullTwo, pullTwoInv,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
    passFrontInv_passFront, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, couponFront_comp_assoc, hk]

/-- What stands behind passes three objects put back. -/
theorem whisker_passFrontInv_pullTwoInv {B I M X Y Y' : C} (t : Y ⟶ Y') :
    X ◁ B ◁ I ◁ M ◁ t ≫ passFrontInv B X _ ≫ B ◁ pullTwoInv I M X Y' =
      passFrontInv B X _ ≫ B ◁ pullTwoInv I M X Y ≫ B ◁ I ◁ M ◁ X ◁ t := by
  rw [whisker_passFrontInv_assoc, ← MonoidalCategory.whiskerLeft_comp, whisker_pullTwoInv,
    MonoidalCategory.whiskerLeft_comp]

/-- The two saddles with the passages in front of each grouped. -/
theorem saddleProgramme_eq_nested (R : C) :
    saddleProgramme (A₀ := A₀) (A₁ := A₁) (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (A₈ := A₈)
        (A₉ := A₉) (NeutralBraiding.ofBraided C) m₀ m₁ trivial trivial trivial trivial R =
      A₀ ◁ A₁ ◁ (B₅ ◁ (A₇ ◁ (Aⱼ ◁ (passFrontInv B₃ C₆ _ ≫ B₃ ◁ pullTwoInv Aᵢ A₂ C₆ _ ≫
              B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront m₀ _) ≫
            passFrontInv B₃ Aⱼ _ ≫ B₃ ◁ pullTwoInv Aᵢ A₂ Aⱼ _ ≫
              B₃ ◁ Aᵢ ◁ A₂ ◁ passFrontInv A₄ Aⱼ _) ≫
          passFrontInv B₃ A₇ _ ≫ B₃ ◁ pullTwoInv Aᵢ A₂ A₇ _ ≫
            B₃ ◁ Aᵢ ◁ A₂ ◁ passFrontInv A₄ A₇ _) ≫
        couponFront m₁ _ ≫
          A₃ ◁ (pullTwoInv Aᵢ A₂ A₅ _ ≫ Aᵢ ◁ A₂ ◁ passFrontInv A₄ A₅ _)) := by
  simp only [saddleProgramme, pullTwoInv, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **The saddles absorb round the middle gap** what the first saddle absorbs. -/
theorem saddleProgramme_absorb_outer {k : A₄ ⊗ A₆ ⟶ A₄ ⊗ A₆} (hk : m₀ ≫ k = m₀) (R : C) :
    saddleProgramme (A₀ := A₀) (A₁ := A₁) (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (A₈ := A₈)
          (A₉ := A₉) (NeutralBraiding.ofBraided C) m₀ m₁ trivial trivial trivial trivial R ≫
        A₀ ◁ A₁ ◁ A₃ ◁ Aᵢ ◁ A₂ ◁ outerPast k A₅ A₇ Aⱼ _ =
      saddleProgramme (A₀ := A₀) (A₁ := A₁) (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (A₈ := A₈)
          (A₉ := A₉) (NeutralBraiding.ofBraided C) m₀ m₁ trivial trivial trivial trivial R := by
  have step : ∀ (X : C) {W Y : C} (g : W ⟶ B₃ ⊗ (Aᵢ ⊗ (A₂ ⊗ (A₄ ⊗ Y))))
      (t : A₄ ⊗ Y ⟶ A₄ ⊗ Y), g ≫ B₃ ◁ Aᵢ ◁ A₂ ◁ t = g →
      (X ◁ g ≫ passFrontInv B₃ X _ ≫ B₃ ◁ pullTwoInv Aᵢ A₂ X _ ≫
            B₃ ◁ Aᵢ ◁ A₂ ◁ passFrontInv A₄ X Y) ≫
          B₃ ◁ Aᵢ ◁ A₂ ◁ (passFront A₄ X Y ≫ X ◁ t ≫ passFrontInv A₄ X Y) =
        X ◁ g ≫ passFrontInv B₃ X _ ≫ B₃ ◁ pullTwoInv Aᵢ A₂ X _ ≫
          B₃ ◁ Aᵢ ◁ A₂ ◁ passFrontInv A₄ X Y := fun X W Y g t hg => by
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, passFrontInv_passFront_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp]
    rw [← reassoc_of% whisker_passFrontInv_pullTwoInv t, ← MonoidalCategory.whiskerLeft_comp_assoc,
      hg]
  have turn : ∀ {W Y : C} (g : W ⟶ B₃ ⊗ (Aᵢ ⊗ (A₂ ⊗ (A₄ ⊗ Y)))) (t : A₄ ⊗ Y ⟶ A₄ ⊗ Y),
      g ≫ B₃ ◁ Aᵢ ◁ A₂ ◁ t = g →
      (B₅ ◁ g ≫ couponFront m₁ _ ≫
            A₃ ◁ (pullTwoInv Aᵢ A₂ A₅ _ ≫ Aᵢ ◁ A₂ ◁ passFrontInv A₄ A₅ Y)) ≫
          A₃ ◁ Aᵢ ◁ A₂ ◁ (passFront A₄ A₅ Y ≫ A₅ ◁ t ≫ passFrontInv A₄ A₅ Y) =
        B₅ ◁ g ≫ couponFront m₁ _ ≫
          A₃ ◁ (pullTwoInv Aᵢ A₂ A₅ _ ≫ Aᵢ ◁ A₂ ◁ passFrontInv A₄ A₅ Y) :=
      fun {W Y} g t hg => by
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, passFrontInv_passFront_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc A₃ (pullTwoInv _ _ _ _), ← whisker_pullTwoInv,
      MonoidalCategory.whiskerLeft_comp_assoc, ← whisker_couponFront_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc B₅, hg]
  rw [saddleProgramme_eq_nested, outerPast_eq]
  simp only [← MonoidalCategory.whiskerLeft_comp A₀, ← MonoidalCategory.whiskerLeft_comp A₁]
  refine congrArg (A₀ ◁ A₁ ◁ ·) (turn _ _ (step A₇ _ _ (step Aⱼ _ _ ?_)))
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, couponFront_comp, hk]

/-- **An endomorphism at the first slot moves past the saddles** as past the second saddle. -/
theorem saddleProgramme_move_head {k : A₁ ⊗ A₃ ⟶ A₁ ⊗ A₃} {k' : A₁ ⊗ B₅ ⟶ A₁ ⊗ B₅}
    (h : ∀ R, A₁ ◁ couponFront m₁ R ≫ couponFront k (A₅ ⊗ R) =
      couponFront k' (B₃ ⊗ R) ≫ A₁ ◁ couponFront m₁ R) (R : C) :
    saddleProgramme (A₀ := A₀) (A₁ := A₁) (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (A₈ := A₈)
          (A₉ := A₉) (NeutralBraiding.ofBraided C) m₀ m₁ trivial trivial trivial trivial R ≫
        A₀ ◁ couponFront k _ =
      A₀ ◁ couponFront k' _ ≫
        saddleProgramme (A₀ := A₀) (A₁ := A₁) (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂)
          (A₈ := A₈) (A₉ := A₉) (NeutralBraiding.ofBraided C) m₀ m₁ trivial trivial trivial trivial
          R := by
  simp only [saddleProgramme, Category.assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp A₀]
  refine congrArg (A₀ ◁ ·) ?_
  simp only [whisker_couponFront, whisker_couponFront_assoc]
  rw [reassoc_of% h]
  simp only [whisker_couponFront_assoc]

/-- **An endomorphism at the last gap moves past the saddles** as past the first saddle. -/
theorem saddleProgramme_move_tail {k : A₆ ⊗ A₈ ⟶ A₆ ⊗ A₈} {k' : C₄ ⊗ A₈ ⟶ C₄ ⊗ A₈}
    (h : ∀ R, couponFront m₀ (A₈ ⊗ R) ≫ A₄ ◁ couponFront k R =
      C₆ ◁ couponFront k' R ≫ couponFront m₀ (A₈ ⊗ R)) (R : C) :
    saddleProgramme (A₀ := A₀) (A₁ := A₁) (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (A₈ := A₈)
          (A₉ := A₉) (NeutralBraiding.ofBraided C) m₀ m₁ trivial trivial trivial trivial R ≫
        A₀ ◁ A₁ ◁ A₃ ◁ Aᵢ ◁ A₂ ◁ A₄ ◁ A₅ ◁ A₇ ◁ Aⱼ ◁ couponFront k _ =
      A₀ ◁ A₁ ◁ B₅ ◁ A₇ ◁ Aⱼ ◁ C₆ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront k' _ ≫
        saddleProgramme (A₀ := A₀) (A₁ := A₁) (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂)
          (A₈ := A₈) (A₉ := A₉) (NeutralBraiding.ofBraided C) m₀ m₁ trivial trivial trivial trivial
          R := by
  have step : ∀ (X : C) {W W' Y : C} (g : W ⟶ B₃ ⊗ (Aᵢ ⊗ (A₂ ⊗ (A₄ ⊗ Y))))
      (t : Y ⟶ Y) (g' : W ⟶ W') (g'' : W' ⟶ B₃ ⊗ (Aᵢ ⊗ (A₂ ⊗ (A₄ ⊗ Y)))),
      g ≫ B₃ ◁ Aᵢ ◁ A₂ ◁ A₄ ◁ t = g' ≫ g'' →
      (X ◁ g ≫ passFrontInv B₃ X _ ≫ B₃ ◁ pullTwoInv Aᵢ A₂ X _ ≫
            B₃ ◁ Aᵢ ◁ A₂ ◁ passFrontInv A₄ X Y) ≫ B₃ ◁ Aᵢ ◁ A₂ ◁ A₄ ◁ X ◁ t =
        X ◁ g' ≫ X ◁ g'' ≫ passFrontInv B₃ X _ ≫ B₃ ◁ pullTwoInv Aᵢ A₂ X _ ≫
          B₃ ◁ Aᵢ ◁ A₂ ◁ passFrontInv A₄ X Y := fun X W W' Y g t g' g'' hg => by
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← whisker_passFrontInv]
    simp only [MonoidalCategory.whiskerLeft_comp]
    rw [← reassoc_of% whisker_passFrontInv_pullTwoInv (A₄ ◁ t),
      ← MonoidalCategory.whiskerLeft_comp_assoc, hg, MonoidalCategory.whiskerLeft_comp_assoc]
  have turn : ∀ {W W' Y : C} (g : W ⟶ B₃ ⊗ (Aᵢ ⊗ (A₂ ⊗ (A₄ ⊗ Y)))) (t : Y ⟶ Y) (g' : W ⟶ W')
      (g'' : W' ⟶ B₃ ⊗ (Aᵢ ⊗ (A₂ ⊗ (A₄ ⊗ Y)))),
      g ≫ B₃ ◁ Aᵢ ◁ A₂ ◁ A₄ ◁ t = g' ≫ g'' →
      (B₅ ◁ g ≫ couponFront m₁ _ ≫
            A₃ ◁ (pullTwoInv Aᵢ A₂ A₅ _ ≫ Aᵢ ◁ A₂ ◁ passFrontInv A₄ A₅ Y)) ≫
          A₃ ◁ Aᵢ ◁ A₂ ◁ A₄ ◁ A₅ ◁ t =
        B₅ ◁ g' ≫ B₅ ◁ g'' ≫ couponFront m₁ _ ≫
          A₃ ◁ (pullTwoInv Aᵢ A₂ A₅ _ ≫ Aᵢ ◁ A₂ ◁ passFrontInv A₄ A₅ Y) :=
      fun {W W' Y} g t g' g'' hg => by
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← whisker_passFrontInv]
    simp only [MonoidalCategory.whiskerLeft_comp]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc A₃ (pullTwoInv _ _ _ _), ← whisker_pullTwoInv,
      MonoidalCategory.whiskerLeft_comp_assoc, ← whisker_couponFront_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc B₅, hg, MonoidalCategory.whiskerLeft_comp_assoc]
  rw [saddleProgramme_eq_nested]
  simp only [← MonoidalCategory.whiskerLeft_comp A₀, ← MonoidalCategory.whiskerLeft_comp A₁]
  refine congrArg (A₀ ◁ A₁ ◁ ·) ?_
  refine (turn _ _ _ _ (step A₇ _ _ _ _ (step Aⱼ _ _ (C₆ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront k' _)
    (passFrontInv B₃ C₆ _ ≫ B₃ ◁ pullTwoInv Aᵢ A₂ C₆ _ ≫
      B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront m₀ _) ?_))).trans ?_
  · simp only [Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp B₃, ← MonoidalCategory.whiskerLeft_comp Aᵢ,
      ← MonoidalCategory.whiskerLeft_comp A₂, h]
    simp only [MonoidalCategory.whiskerLeft_comp]
    rw [← reassoc_of% whisker_passFrontInv_pullTwoInv (couponFront k' (A₉ ⊗ R))]
  · simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

end Flips

section Turns

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {A T : C}

/-- A crossed cup is balanced at its source for an action that its coupon moves from the first
input in front to the last output. -/
theorem crossedCup_balanced (hθ : TensorCat.IsRibbon θ) {r : T ⊗ A ⟶ T} {f : T ⊗ T ⟶ T ⊗ T}
    (hf : actFirstRight true r T ≫ f = f ▷ A ≫ actSecondRight r T) :
    IsBalancedPairing r (dualActRight θ r) (crossedCup θ f) := by
  let S : C := (Tᘁ : C)
  let d : A ⊗ S ⟶ S := dualActRight θ r
  let ev : T ⊗ S ⟶ 𝟙_ C := evaluationTwisted θ T
  let η' : 𝟙_ C ⟶ T ⊗ S := η_ T (Tᘁ : C)
  have hd : T ◁ d ≫ ev = (α_ T A S).inv ≫ r ▷ S ≫ ev := dualActRight_evaluationTwisted hθ r
  have hη : η' ▷ A ≫ (β_ A (T ⊗ S)).inv = (λ_ A).hom ≫ (ρ_ A).inv ≫ A ◁ η' := by
    rw [braiding_inv_naturality_left, braiding_inv_tensorUnit_right]; simp
  have hcup : crossedCup θ f = T ◁ ((λ_ S).inv ≫ η' ▷ S) ⊗≫ (T ⊗ T) ◁ (β_ S S).inv ⊗≫
      f ▷ (S ⊗ S) ⊗≫ T ◁ ev ▷ S ⊗≫ 𝟙 (T ⊗ S) := rfl
  show r ▷ S ≫ crossedCup θ f = (α_ T A S).hom ≫ T ◁ d ≫ crossedCup θ f
  rw [hcup]
  symm
  calc
    _ = 𝟙 _ ⊗≫ T ◁ (𝟙_ C ◁ d ≫ η' ▷ S) ⊗≫ (T ⊗ T) ◁ (β_ S S).inv ⊗≫ f ▷ (S ⊗ S) ⊗≫
        T ◁ ev ▷ S ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (η' ▷ (A ⊗ S)) ⊗≫ (T ⊗ T) ◁ (S ◁ d ≫ (β_ S S).inv) ⊗≫ f ▷ (S ⊗ S) ⊗≫
        T ◁ ev ▷ S ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (η' ▷ (A ⊗ S)) ⊗≫ (T ⊗ T) ◁ (β_ (A ⊗ S) S).inv ⊗≫
        ((T ⊗ T) ◁ (d ▷ S) ≫ f ▷ (S ⊗ S)) ⊗≫ T ◁ ev ▷ S ⊗≫ 𝟙 _ := by
      rw [braiding_inv_naturality_right]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (η' ▷ (A ⊗ S)) ⊗≫ (T ⊗ T) ◁ (β_ (A ⊗ S) S).inv ⊗≫ f ▷ ((A ⊗ S) ⊗ S) ⊗≫
        T ◁ (T ◁ d ≫ ev) ▷ S ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (η' ▷ (A ⊗ S)) ⊗≫ (T ⊗ T) ◁ (β_ (A ⊗ S) S).inv ⊗≫
        (f ▷ A ≫ actSecondRight r T) ▷ (S ⊗ S) ⊗≫ T ◁ ev ▷ S ⊗≫ 𝟙 _ := by
      rw [hd]; simp only [actSecondRight]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (η' ▷ A ≫ (α_ T S A).hom ≫ T ◁ (β_ A S).inv ≫ (α_ T A S).inv ≫
          (β_ A T).inv ▷ S) ▷ S ⊗≫
        ((T ⊗ A) ◁ T ◁ (β_ S S).inv ≫ r ▷ (T ⊗ (S ⊗ S))) ⊗≫ f ▷ (S ⊗ S) ⊗≫
          T ◁ ev ▷ S ⊗≫ 𝟙 _ := by
      rw [← hf, BraidedCategory.braiding_tensor_left_inv]
      simp only [actFirstRight, crossLeftwards, Iso.symm_hom]
      calc
        _ = 𝟙 _ ⊗≫ T ◁ (η' ▷ (A ⊗ S)) ⊗≫ (T ⊗ T) ◁ (β_ A S).inv ▷ S ⊗≫
            T ◁ ((T ⊗ A) ◁ (β_ S S).inv ≫ (β_ A T).inv ▷ (S ⊗ S)) ⊗≫
              r ▷ T ▷ (S ⊗ S) ⊗≫ f ▷ (S ⊗ S) ⊗≫ T ◁ ev ▷ S ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (η' ▷ A ≫ (β_ A (T ⊗ S)).inv) ▷ S ⊗≫
        r ▷ (T ⊗ (S ⊗ S)) ⊗≫ T ◁ T ◁ (β_ S S).inv ⊗≫ f ▷ (S ⊗ S) ⊗≫ T ◁ ev ▷ S ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, BraidedCategory.braiding_tensor_right_inv]; monoidal
    _ = 𝟙 _ ⊗≫ ((T ⊗ A) ◁ (η' ▷ S) ≫ r ▷ ((T ⊗ S) ⊗ S)) ⊗≫ T ◁ T ◁ (β_ S S).inv ⊗≫
        f ▷ (S ⊗ S) ⊗≫ T ◁ ev ▷ S ⊗≫ 𝟙 _ := by
      rw [hη]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- A crossed cup is left linear as its coupon. -/
theorem crossedCup_left {l : A ⊗ T ⟶ T} {f : T ⊗ T ⟶ T ⊗ T}
    (hf : actFirstLeft l T ≫ f = A ◁ f ≫ actFirstLeft l T) :
    actFirstLeft l (Tᘁ : C) ≫ crossedCup θ f =
      A ◁ crossedCup θ f ≫ actFirstLeft l (Tᘁ : C) := by
  let S : C := (Tᘁ : C)
  let η' : 𝟙_ C ⟶ T ⊗ S := η_ T (Tᘁ : C)
  let ev : T ⊗ S ⟶ 𝟙_ C := evaluationTwisted θ T
  have hcup : crossedCup θ f = T ◁ ((λ_ S).inv ≫ η' ▷ S) ⊗≫ (T ⊗ T) ◁ (β_ S S).inv ⊗≫
      f ▷ (S ⊗ S) ⊗≫ T ◁ ev ▷ S ⊗≫ 𝟙 (T ⊗ S) := rfl
  rw [hcup]
  calc
    _ = 𝟙 _ ⊗≫ (l ▷ (𝟙_ C ⊗ S) ≫ T ◁ (η' ▷ S)) ⊗≫ T ◁ T ◁ (β_ S S).inv ⊗≫
        f ▷ (S ⊗ S) ⊗≫ T ◁ ev ▷ S ⊗≫ 𝟙 _ := by simp only [actFirstLeft, S]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ T) ◁ (η' ▷ S) ⊗≫ (l ▷ (T ⊗ (S ⊗ S)) ≫ T ◁ T ◁ (β_ S S).inv) ⊗≫
        f ▷ (S ⊗ S) ⊗≫ T ◁ ev ▷ S ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ T) ◁ (η' ▷ S) ⊗≫ (A ⊗ T) ◁ T ◁ (β_ S S).inv ⊗≫
        (actFirstLeft l T ≫ f) ▷ (S ⊗ S) ⊗≫ T ◁ ev ▷ S ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; simp only [actFirstLeft]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ T) ◁ (η' ▷ S) ⊗≫ (A ⊗ T) ◁ T ◁ (β_ S S).inv ⊗≫
        A ◁ f ▷ (S ⊗ S) ⊗≫ (l ▷ (T ⊗ S ⊗ S) ≫ T ◁ (T ◁ 𝟙 _)) ⊗≫ T ◁ ev ▷ S ⊗≫ 𝟙 _ := by
      rw [hf]; simp only [actFirstLeft]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ T) ◁ (η' ▷ S) ⊗≫ (A ⊗ T) ◁ T ◁ (β_ S S).inv ⊗≫
        A ◁ f ▷ (S ⊗ S) ⊗≫ (l ▷ ((T ⊗ S) ⊗ S) ≫ T ◁ (ev ▷ S)) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [actFirstLeft, S]; monoidal

end Turns

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The crossed coupon back takes the second sheet of its first input in front to that of its
second output. -/
theorem crossVertexBar_firstSecond :
    actFirstRight true (D.actAt 1) D.T ≫ crossVertexBar D =
      crossVertexBar D ▷ D.A ≫ actSecondRight (D.actAt 1) D.T := by
  have e : actFirstRight true (D.actAt 1) D.T ≫ D.alphaBar =
      D.alphaBar ▷ D.A ≫ actSecondRight (D.actAt 1) D.T := D.alphaBar_right_third
  simp only [crossVertexBar, comp_whiskerRight, Category.assoc]
  rw [actSecondRight_natural_fst, ← reassoc_of% e,
    reassoc_of% actFirstRight_natural_fst _ (D.actAt_sheetWeight 1 1)]

/-- The crossed coupon back is left linear. -/
theorem crossVertexBar_left :
    actFirstLeft D.bimodule.actLeft D.T ≫ crossVertexBar D =
      D.A ◁ crossVertexBar D ≫ actFirstLeft D.bimodule.actLeft D.T := by
  simp only [crossVertexBar, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [actFirstLeft_natural_fst (D.actLeft_sheetWeight 0), ← reassoc_of% D.alphaBar_left,
    reassoc_of% actFirstLeft_natural_fst (D.actLeft_sheetWeight 1)]

/-- The saddle of a letter back absorbs the contraction of its lines on the second sheet. -/
theorem contraction_crossedCup :
    contraction (D.actAt 1) (dualActRight θ (D.actAt 1)) ≫ crossedCup θ (crossVertexBar D) =
      crossedCup θ (crossVertexBar D) :=
  contraction_comp D.comul_mul (D.actAt_one 1) (D.actAt_mul 1)
    (crossedCup_balanced D.isRibbon (crossVertexBar_firstSecond D))

/-- The saddle of a letter back absorbs behind it the contraction on the first sheet. -/
theorem saddleTurn_absorb_target :
    saddleTurn θ D.T (crossVertexBar D) ≫ contraction (D.actAt 0) (dualActRight θ (D.actAt 0)) =
      saddleTurn θ D.T (crossVertexBar D) := by
  have h : saddleTurn θ D.T (crossVertexBar D) = crossedCup θ (crossVertexBar D) :=
    saddleTurn_eq_crossedCup _
  have h' : saddleTurnBack θ D.T (crossVertex D) = crossedCap θ (crossVertex D) :=
    saddleTurnBack_eq_crossedCap _
  have e := saddleTurn_saddleTurnBack D
  have key : ∀ (m n : D.T ⊗ (D.Tᘁ : C) ⟶ D.T ⊗ (D.Tᘁ : C)) (K K' : _),
      n ≫ m = K → m ≫ n = K' → K' ≫ m = m → m ≫ K = m := by
    rintro m n K K' rfl rfl hm
    rw [← Category.assoc]; exact hm
  refine key _ (saddleTurnBack θ D.T (crossVertex D)) _ _ ?_ e ?_
  · exact (congrArg₂ (· ≫ ·) h' h).trans (crossedCap_crossedCup D)
  · exact (congrArg (_ ≫ ·) h).trans ((contraction_crossedCup D).trans h.symm)

attribute [local instance] linePairing

/-- A contraction of a line and its dual is its own half turn. -/
theorem mixedHalfTurn_contraction (j : Fin 2) :
    mixedHalfTurn θ (contraction (D.actAt j) (dualActRight θ (D.actAt j))) =
      contraction (D.actAt j) (dualActRight θ (D.actAt j)) := by
  conv_lhs => rw [← rightMate_contraction_line D j]
  exact mixedHalfTurn_rightMate D.isRibbon _

/-- The crossed flip of a letter back absorbs behind it the contraction on the second sheet. -/
theorem crossTurn_absorb_target :
    crossTurn θ D.T (crossVertexBar D) ≫ contraction (D.actAt 1) (dualActRight θ (D.actAt 1)) =
      crossTurn θ D.T (crossVertexBar D) := by
  have h := crossTurn_eq_mixedHalfTurn D.isRibbon (T := D.T) (crossVertexBar D)
  refine (congrArg₂ (· ≫ ·) h (mixedHalfTurn_contraction D 1).symm).trans ?_
  exact ((mixedHalfTurn_comp D.isRibbon _ _).symm.trans
    (congrArg (mixedHalfTurn θ) (contraction_crossedCup D))).trans h.symm

/-- The saddle of a letter back is left linear. -/
theorem saddleTurn_left :
    actFirstLeft D.bimodule.actLeft (D.Tᘁ : C) ≫ saddleTurn θ D.T (crossVertexBar D) =
      D.A ◁ saddleTurn θ D.T (crossVertexBar D) ≫
        actFirstLeft D.bimodule.actLeft (D.Tᘁ : C) := by
  have key : ∀ m : D.T ⊗ (D.Tᘁ : C) ⟶ D.T ⊗ (D.Tᘁ : C), m = crossedCup θ (crossVertexBar D) →
      actFirstLeft D.bimodule.actLeft (D.Tᘁ : C) ≫ m =
        D.A ◁ m ≫ actFirstLeft D.bimodule.actLeft (D.Tᘁ : C) := by
    rintro m rfl; exact crossedCup_left (crossVertexBar_left D)
  exact key _ (saddleTurn_eq_crossedCup _)

/-- The crossed flip of a letter back keeps the dual action at its last line. -/
theorem crossTurn_right_dual :
    actSecondRight (dualActLeft D.bimodule.actLeft) D.T ≫ crossTurn θ D.T (crossVertexBar D) =
      crossTurn θ D.T (crossVertexBar D) ▷ D.A ≫
        actSecondRight (dualActLeft D.bimodule.actLeft) D.T := by
  let R := actSecondRight (dualActLeft D.bimodule.actLeft) D.T
  let K := fun j => contraction (D.actAt j) (dualActRight θ (D.actAt j))
  have hK : ∀ j, K j ▷ D.A ≫ R = R ≫ K j := fun j =>
    contraction_actSecondRight_comm (D.sheetBimodule j) (dualBimodule D (D.sheetBimodule j))
  have key : ∀ (m n : D.T ⊗ (D.Tᘁ : C) ⟶ D.T ⊗ (D.Tᘁ : C)),
      m ≫ n = K 0 → n ≫ m = K 1 → m ≫ K 1 = m → R ≫ n = n ▷ D.A ≫ R →
      R ≫ m = m ▷ D.A ≫ R := by
    intro m n h₀ h₁ hm hn
    calc
      R ≫ m = R ≫ K 0 ≫ m := by rw [← h₀, Category.assoc, h₁, hm]
      _ = m ▷ D.A ≫ (n ▷ D.A ≫ R) ≫ m := by
        rw [← reassoc_of% hK 0, ← h₀, comp_whiskerRight]; simp only [Category.assoc]
      _ = m ▷ D.A ≫ R ≫ K 1 := by rw [← hn, Category.assoc, h₁]
      _ = _ := by rw [← hK 1, ← comp_whiskerRight_assoc, hm]
  refine key _ (crossTurnBack θ D.T (crossVertex D)) (crossTurn_crossTurnBack D) ?_
    (crossTurn_absorb_target D) (crossTurnBack_right_dual (crossVertex_left D))
  refine (congrArg₂ (· ≫ ·) (crossTurnBack_eq_mixedHalfTurn D.isRibbon _)
    (crossTurn_eq_mixedHalfTurn D.isRibbon _)).trans ?_
  refine (mixedHalfTurn_comp D.isRibbon _ _).symm.trans ?_
  exact (congrArg (mixedHalfTurn θ) ((congrArg₂ (· ≫ ·) (saddleTurn_eq_crossedCup _).symm
    (saddleTurnBack_eq_crossedCap _).symm).trans (saddleTurn_saddleTurnBack D))).trans
      (mixedHalfTurn_contraction D 1)

variable (S S' R : C)

/-- **A letter absorbs at its target the contraction behind its left slot.** -/
theorem turnedProgramme_absorb_leftTail :
    turnedProgramme D S S' R ≫ D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S' ◁
        couponFront (contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft) _ =
      turnedProgramme D S S' R := by
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact flipProgrammeBack_absorb_eighth (leftTurn_gap_contraction D) R

/-- **A letter absorbs at its target the contraction before its right slot.** -/
theorem turnedProgramme_absorb_rightHead :
    turnedProgramme D S S' R ≫ D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S' ◁ (D.Tᘁ : C) ◁ D.T ◁
        couponFront (contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft) _ =
      turnedProgramme D S S' R := by
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact flipProgrammeBack_absorb_sixth (leftTurn_gap_contraction D) R

/-- **A letter absorbs at its target the contraction of the outer lines of its left slot.** -/
theorem turnedProgramme_absorb_leftOuter :
    turnedProgramme D S S' R ≫
        outerPast (contraction (D.actAt 1) (dualActRight θ (D.actAt 1))) (D.Tᘁ : C) D.T S' _ =
      turnedProgramme D S S' R := by
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact flipProgrammeBack_absorb_outer (vertexBar_contraction D)
    (fun R => couponFront_contraction_first _ (isCrossingBar_gapFlip D).left R) R

/-- **A letter absorbs at its target the contraction round its right slot.** -/
theorem turnedProgramme_absorb_rightSlit :
    turnedProgramme D S S' R ≫ D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S' ◁ (D.Tᘁ : C) ◁ D.T ◁ (D.Tᘁ : C) ◁
        endPast (contraction (D.actAt 0) (dualActRight θ (D.actAt 0))) S (D.Tᘁ : C) D.T R =
      turnedProgramme D S S' R := by
  have e : halfTurn θ D.T D.vertexBar ≫
      contraction (dualActLeft D.bimodule.actLeft) (dualActRight θ (D.actAt 0)) =
        halfTurn θ D.T D.vertexBar := by
    rw [halfTurn_eq_transpose]
    have e := transpose_transpose_comp (contraction (D.actAt 0) D.bimodule.actLeft) D.vertexBar
    rw [contraction_vertexBar D, transpose_transpose_contraction D.isRibbon D.symmetric] at e
    exact e.symm
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact flipProgrammeBack_absorb_slit e
    (fun R => couponFront_contraction_second _ (isCrossingBar_gapFlip D).right R) R

/-- **A letter back absorbs at its target the contraction round its left slot.** -/
theorem turnedProgrammeBar_absorb_leftSlit :
    turnedProgrammeBar D S S' R ≫ D.T ◁ (D.Tᘁ : C) ◁
        endPast (contraction (D.actAt 0) (dualActRight θ (D.actAt 0))) S (D.Tᘁ : C) D.T _ =
      turnedProgrammeBar D S S' R := by
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact saddleProgramme_absorb_slit (saddleTurn_absorb_target D) R

/-- **A letter back absorbs at its target the contraction of the outer lines of its right
slot.** -/
theorem turnedProgrammeBar_absorb_rightOuter :
    turnedProgrammeBar D S S' R ≫ D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁
        outerPast (contraction (D.actAt 1) (dualActRight θ (D.actAt 1))) (D.Tᘁ : C) D.T S' _ =
      turnedProgrammeBar D S S' R := by
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact saddleProgramme_absorb_outer (crossTurn_absorb_target D) R

/-- **A letter back absorbs at its target the contraction before its left slot.** -/
theorem turnedProgrammeBar_absorb_leftHead :
    turnedProgrammeBar D S S' R ≫ D.T ◁
        couponFront (contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft) _ =
      turnedProgrammeBar D S S' R := by
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (saddleProgramme_move_head
    (k' := contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft)
    (fun R => (couponFront_contraction_first _ (saddleTurn_left D) R).symm) R)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (flipProgramme_absorb_front (leftTurn_gap_contraction D) R))

/-- **A letter back absorbs at its target the contraction behind its right slot.** -/
theorem turnedProgrammeBar_absorb_rightTail :
    turnedProgrammeBar D S S' R ≫ D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ D.T ◁ (D.Tᘁ : C) ◁
        D.T ◁ S' ◁
          couponFront (contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft) _ =
      turnedProgrammeBar D S S' R := by
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (saddleProgramme_move_tail
    (k' := contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft)
    (fun R => (couponFront_contraction_second _ (crossTurn_right_dual D) R).symm) R)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (flipProgramme_absorb_back (leftTurn_gap_contraction D) R))

end FurtherProofs.Orbifold

end
