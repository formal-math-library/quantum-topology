/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Passing

/-!
# A flip and its inverse moved along the other flips

When the two flips of one place of a letter and of the letter back give an endomorphism of the
two objects between them, it moves along the flips that follow: when a flip with the passage at it
carries such an endomorphism to another, so does the flip in a row, and a passage of a pair
carries it along.

## Main definitions

* `FieldTheoryResults.Orbifold.endPast`, `FieldTheoryResults.Orbifold.outerPast`: an endomorphism of two objects
  brought next to each other.

## Main results

* `FieldTheoryResults.Orbifold.move_firstGap`, `move_lastGap`, `move_lastSlit`, `move_outer`, `move_saddle`:
  the moves.
* `FieldTheoryResults.Orbifold.cross_absorbed`: the endomorphism at the crossing.
-/

open CategoryTheory MonoidalCategory BraidedCategory
open DefectTQFT DefectTQFT.BookCells

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {A₀ A₁ A₂ A₈ A₉ Aᵢ B₃ B₅ C₄ C₆ D₁ D₅ E₄ E₈ F F₃ F₆ G G₄ G₉ H H₄ H₆ I I₀ I₅ J J₀ J₃ : C}

/-- An endomorphism of the last object and one in front of the slit, the object passed between
them. -/
def endPast (k : H ⊗ G ⟶ H ⊗ G) (I M E R : C) :
    H ⊗ (I ⊗ (M ⊗ (E ⊗ (G ⊗ R)))) ⟶ H ⊗ (I ⊗ (M ⊗ (E ⊗ (G ⊗ R)))) :=
  H ◁ I ◁ M ◁ passFront E G R ≫ slitFlip k I M (E ⊗ R) ≫ H ◁ I ◁ M ◁ passFrontInv E G R

/-- An endomorphism of an object and the fifth, which passes the three between them in front. -/
def outerPast (k : I ⊗ J ⟶ I ⊗ J) (D A B R : C) :
    I ⊗ (D ⊗ (A ⊗ (B ⊗ (J ⊗ R)))) ⟶ I ⊗ (D ⊗ (A ⊗ (B ⊗ (J ⊗ R)))) :=
  I ◁ (D ◁ (A ◁ passFrontInv J B R ≫ passFrontInv J A _) ≫ passFrontInv J D _) ≫
    couponFront k _ ≫
      I ◁ (passFront J D _ ≫ D ◁ (passFront J A _ ≫ A ◁ passFront J B R))

/-- **An endomorphism at the first gap moves past the flip in front and the passage behind.** -/
theorem move_firstGap {k : D₅ ⊗ D₁ ⟶ D₅ ⊗ D₁} {k' : I₅ ⊗ D₁ ⟶ I₅ ⊗ D₁}
    {n : A₀ ⊗ D₅ ⟶ I₅ ⊗ I₀}
    (h : ∀ R, A₀ ◁ couponFront k R ≫ couponFront (n ≫ (β_ I₀ I₅).inv) (D₁ ⊗ R) =
      couponFront (n ≫ (β_ I₀ I₅).inv) (D₁ ⊗ R) ≫ I₀ ◁ couponFront k' R) (R : C) :
    A₀ ◁ couponFront k R ≫ couponFront n (D₁ ⊗ R) ≫ I₅ ◁ passFront I₀ D₁ R =
      couponFront n (D₁ ⊗ R) ≫ I₅ ◁ passFront I₀ D₁ R ≫ couponFront k' (I₀ ⊗ R) := by
  have e : ∀ R, couponFront n R = couponFront (n ≫ (β_ I₀ I₅).inv) R ≫ passFront I₀ I₅ R :=
    fun R => by
      rw [passFront_eq, couponFront_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [e, Category.assoc]
  rw [reassoc_of% h, passFront_couponFront]

/-- **An endomorphism beside the passed object moves past the flip and the passage.** -/
theorem move_lastGap {k : E₈ ⊗ E₄ ⟶ E₈ ⊗ E₄} {k' : E₈ ⊗ G₉ ⟶ E₈ ⊗ G₉}
    {n : E₄ ⊗ A₉ ⟶ G₄ ⊗ G₉}
    (h : ∀ R, couponFront k (A₉ ⊗ R) ≫ E₈ ◁ couponFront (n ≫ (β_ G₉ G₄).inv) R =
      E₈ ◁ couponFront (n ≫ (β_ G₉ G₄).inv) R ≫ couponFront k' (G₄ ⊗ R)) (R : C) :
    couponFront k (A₉ ⊗ R) ≫ E₈ ◁ couponFront n R ≫ passFront E₈ G₄ (G₉ ⊗ R) =
      E₈ ◁ couponFront n R ≫ passFront E₈ G₄ (G₉ ⊗ R) ≫ G₄ ◁ couponFront k' R := by
  have e : couponFront n R = couponFront (n ≫ (β_ G₉ G₄).inv) R ≫ passFront G₉ G₄ R := by
    rw [passFront_eq, couponFront_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [e, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% h, couponFront_passFront]

/-- A coupon of an object and the second behind it, the one between passed. -/
theorem passFront_between (k : G₄ ⊗ G₉ ⟶ G₄ ⊗ G₉) (E R : C) :
    E ◁ couponFront k R ≫ passFront E G₄ (G₉ ⊗ R) =
      passFront E G₄ (G₉ ⊗ R) ≫ G₄ ◁ passFront E G₉ R ≫ couponFront k (E ⊗ R) ≫
        G₄ ◁ passFrontInv E G₉ R := by
  have e := passFront_couponFront k E R
  rw [← reassoc_of% e, ← MonoidalCategory.whiskerLeft_comp, passFront_inv,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- **An endomorphism moves to the last object and the one in front of the slit.** -/
theorem move_lastSlit {k : G₄ ⊗ G₉ ⟶ G₄ ⊗ G₉} {k' : H₆ ⊗ G₉ ⟶ H₆ ⊗ G₉}
    {n : F₆ ⊗ G₄ ⟶ H₄ ⊗ H₆}
    (h : ∀ R, F₆ ◁ couponFront k R ≫ couponFront n (G₉ ⊗ R) =
      couponFront n (G₉ ⊗ R) ≫ H₄ ◁ couponFront k' R) (I M E R : C) :
    F₆ ◁ I ◁ M ◁ (E ◁ couponFront k R ≫ passFront E G₄ (G₉ ⊗ R)) ≫
        F₆ ◁ pullTwo I M G₄ (E ⊗ (G₉ ⊗ R)) ≫ couponFront n _ =
      F₆ ◁ I ◁ M ◁ passFront E G₄ (G₉ ⊗ R) ≫ F₆ ◁ pullTwo I M G₄ (E ⊗ (G₉ ⊗ R)) ≫
        couponFront n _ ≫ H₄ ◁ endPast k' I M E R := by
  have slit : F₆ ◁ I ◁ M ◁ couponFront k (E ⊗ R) ≫ F₆ ◁ pullTwo I M G₄ (G₉ ⊗ (E ⊗ R)) ≫
      couponFront n _ =
      F₆ ◁ pullTwo I M G₄ (G₉ ⊗ (E ⊗ R)) ≫ couponFront n _ ≫
        H₄ ◁ slitFlip k' I M (E ⊗ R) := by
    have e : I ◁ M ◁ couponFront k (E ⊗ R) ≫ pullTwo I M G₄ (G₉ ⊗ (E ⊗ R)) =
        pullTwo I M G₄ (G₉ ⊗ (E ⊗ R)) ≫ G₄ ◁ pullTwo I M G₉ (E ⊗ R) ≫ couponFront k _ ≫
          G₄ ◁ pullTwoInv I M G₉ (E ⊗ R) := by
      rw [← pullTwo_pair_assoc, ← MonoidalCategory.whiskerLeft_comp, pullTwo_inv,
        MonoidalCategory.whiskerLeft_id, Category.comp_id]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc F₆, e]
    simp only [slitFlip, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [whisker_couponFront, reassoc_of% h, ← whisker_couponFront_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc F₆ (I ◁ M ◁ E ◁ _),
    ← MonoidalCategory.whiskerLeft_comp I, ← MonoidalCategory.whiskerLeft_comp M, passFront_between]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc F₆ (I ◁ M ◁ G₄ ◁ passFrontInv E G₉ R),
    whisker_pullTwo, MonoidalCategory.whiskerLeft_comp_assoc, whisker_couponFront,
    reassoc_of% slit, ← MonoidalCategory.whiskerLeft_comp_assoc F₆ (I ◁ M ◁ G₄ ◁ passFront E G₉ R),
    whisker_pullTwo, MonoidalCategory.whiskerLeft_comp_assoc, whisker_couponFront_assoc]
  simp only [endPast, MonoidalCategory.whiskerLeft_comp]

/-- A coupon and passages on both sides of it. -/
theorem couponFront_passBetween (f : I ⊗ F ⟶ J ⊗ H) (X R : C) :
    passFront I X (F ⊗ R) ≫ X ◁ couponFront f R ≫ passFrontInv J X (H ⊗ R) =
      I ◁ passFrontInv F X R ≫ couponFront f (X ⊗ R) ≫ J ◁ passFront H X R := by
  have e := congrArg (fun t => I ◁ passFrontInv F X R ≫ t ≫ passFrontInv J X (H ⊗ R))
    (couponFront_passFront f X R)
  simp only [Category.assoc, passFront_inv, Category.comp_id] at e
  rw [e, ← MonoidalCategory.whiskerLeft_comp_assoc, passFrontInv_passFront,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- **An endomorphism moves to the outer line and the object that has passed.** -/
theorem move_outer {k : I₅ ⊗ I₀ ⟶ I₅ ⊗ I₀} {k' : I₅ ⊗ J₀ ⟶ I₅ ⊗ J₀}
    {n : I₀ ⊗ F₃ ⟶ J₀ ⊗ J₃}
    (h : ∀ R, couponFront k (F₃ ⊗ R) ≫ I₅ ◁ couponFront n R =
      I₅ ◁ couponFront n R ≫ couponFront k' (J₃ ⊗ R)) (D A B R : C) :
    couponFront k (D ⊗ (A ⊗ (B ⊗ (F₃ ⊗ R)))) ≫
        I₅ ◁ (passFront I₀ D _ ≫ D ◁ (passFront I₀ A _ ≫ A ◁ (passFront I₀ B _ ≫
          B ◁ couponFront n R))) =
      I₅ ◁ (passFront I₀ D _ ≫ D ◁ (passFront I₀ A _ ≫ A ◁ (passFront I₀ B _ ≫
          B ◁ couponFront n R))) ≫ outerPast k' D A B (J₃ ⊗ R) := by
  let W := D ◁ (A ◁ passFrontInv J₀ B (J₃ ⊗ R) ≫ passFrontInv J₀ A _) ≫ passFrontInv J₀ D _
  let S := passFront I₀ D _ ≫ D ◁ (passFront I₀ A _ ≫ A ◁ (passFront I₀ B _ ≫
    B ◁ couponFront n R))
  let Q := D ◁ (A ◁ passFrontInv F₃ B R ≫ passFrontInv F₃ A _) ≫ passFrontInv F₃ D _
  let P := passFront J₃ D (A ⊗ (B ⊗ R)) ≫ D ◁ (passFront J₃ A _ ≫ A ◁ passFront J₃ B R)
  have e : S ≫ W = I₀ ◁ Q ≫ couponFront n (D ⊗ (A ⊗ (B ⊗ R))) ≫ J₀ ◁ P := by
    have hs : ∀ (X : C) {Y Z : C} (t : Y ⟶ F₃ ⊗ Z) {U : C} (u : J₃ ⊗ Z ⟶ U),
        passFront I₀ X Y ≫ X ◁ (I₀ ◁ t ≫ couponFront n Z ≫ J₀ ◁ u) ≫ passFrontInv J₀ X U =
          I₀ ◁ (X ◁ t ≫ passFrontInv F₃ X Z) ≫ couponFront n (X ⊗ Z) ≫
            J₀ ◁ (passFront J₃ X Z ≫ X ◁ u) := fun X Y Z t U u => by
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [whisker_passFrontInv, ← whisker_passFront_assoc,
        reassoc_of% couponFront_passBetween n X Z]
    have h₁ := hs A (passFrontInv F₃ B R) (passFront J₃ B R)
    have h₂ := hs D (A ◁ passFrontInv F₃ B R ≫ passFrontInv F₃ A (B ⊗ R))
      (passFront J₃ A (B ⊗ R) ≫ A ◁ passFront J₃ B R)
    rw [← h₁, ← couponFront_passBetween n B R] at h₂
    simp only [S, W, Q, P, MonoidalCategory.whiskerLeft_comp, Category.assoc] at h₂ ⊢
    exact h₂
  have comm : couponFront k _ ≫ I₅ ◁ (S ≫ W) = I₅ ◁ (S ≫ W) ≫ couponFront k' _ := by
    rw [e]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← whisker_couponFront_assoc, reassoc_of% h, ← whisker_couponFront]
  have cancel : W ≫ (passFront J₀ D _ ≫ D ◁ (passFront J₀ A _ ≫ A ◁ passFront J₀ B (J₃ ⊗ R))) =
      𝟙 _ := by
    simp only [W, Category.assoc, passFrontInv_passFront_assoc, MonoidalCategory.whiskerLeft_comp]
    simp only [← MonoidalCategory.whiskerLeft_comp, passFrontInv_passFront_assoc,
      passFrontInv_passFront, MonoidalCategory.whiskerLeft_id]
  calc
    _ = couponFront k _ ≫ I₅ ◁ (S ≫ W) ≫
        I₅ ◁ (passFront J₀ D _ ≫ D ◁ (passFront J₀ A _ ≫ A ◁ passFront J₀ B (J₃ ⊗ R))) := by
      rw [← MonoidalCategory.whiskerLeft_comp, Category.assoc, cancel, Category.comp_id]
    _ = _ := by
      rw [reassoc_of% comm]
      simp only [outerPast, S, W, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **An endomorphism at the saddle moves past the two flips in front to the third object.** -/
theorem move_saddle {k : B₅ ⊗ B₃ ⟶ B₅ ⊗ B₃} {k₁ : D₅ ⊗ B₃ ⟶ D₅ ⊗ B₃} {k₂ : I₀ ⊗ B₃ ⟶ I₀ ⊗ B₃}
    {n₂ : A₁ ⊗ B₅ ⟶ D₅ ⊗ D₁} {n₇ : A₀ ⊗ D₅ ⟶ I₅ ⊗ I₀}
    (h₂ : ∀ R, A₁ ◁ couponFront k R ≫ couponFront (n₂ ≫ (β_ D₅ D₁).hom) (B₃ ⊗ R) =
      couponFront (n₂ ≫ (β_ D₅ D₁).hom) (B₃ ⊗ R) ≫ D₁ ◁ couponFront k₁ R)
    (h₇ : ∀ R, A₀ ◁ couponFront k₁ R ≫ couponFront n₇ (B₃ ⊗ R) =
      couponFront n₇ (B₃ ⊗ R) ≫ I₅ ◁ couponFront k₂ R) (R : C) :
    A₀ ◁ A₁ ◁ couponFront k R ≫ A₀ ◁ couponFront n₂ _ ≫ couponFront n₇ _ ≫
        I₅ ◁ passFront I₀ D₁ (B₃ ⊗ R) =
      A₀ ◁ couponFront n₂ _ ≫ couponFront n₇ _ ≫ I₅ ◁ passFront I₀ D₁ (B₃ ⊗ R) ≫
        I₅ ◁ D₁ ◁ couponFront k₂ R := by
  have e : ∀ X, A₀ ◁ couponFront n₂ X ≫ couponFront n₇ (D₁ ⊗ X) ≫ I₅ ◁ passFront I₀ D₁ X =
      A₀ ◁ couponFront (n₂ ≫ (β_ D₅ D₁).hom) X ≫ passFront A₀ D₁ (D₅ ⊗ X) ≫
        D₁ ◁ couponFront n₇ X ≫ passFrontInv I₅ D₁ (I₀ ⊗ X) := fun X => by
    rw [← couponFront_comp, ← passFront_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      ← couponFront_passFront_assoc, passFront_inv, Category.comp_id]
  rw [e, reassoc_of% e, ← MonoidalCategory.whiskerLeft_comp_assoc A₀, h₂,
    MonoidalCategory.whiskerLeft_comp_assoc, whisker_passFront_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc D₁, h₇, MonoidalCategory.whiskerLeft_comp_assoc,
    whisker_passFrontInv]

/-- An endomorphism of a pair passes an object pulled left behind four, the pair in front. -/
theorem move_passage (k : I₀ ⊗ B₃ ⟶ I₀ ⊗ B₃) (I M D X R : C) :
    couponFront k (I ⊗ (M ⊗ (D ⊗ (X ⊗ R)))) ≫ I₀ ◁ pullFour B₃ I M D X R ≫
        passFront I₀ X _ =
      I₀ ◁ pullFour B₃ I M D X R ≫ passFront I₀ X _ ≫ X ◁ couponFront k _ := by
  simp only [pullFour, pullThree, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← whisker_couponFront_assoc, ← whisker_couponFront_assoc, couponFront_passFront]

/-- **An endomorphism at the crossing is absorbed by the four flips that follow at the slit.** -/
theorem cross_absorbed {k : C₆ ⊗ C₄ ⟶ C₆ ⊗ C₄} {k₁ : C₆ ⊗ E₄ ⟶ C₆ ⊗ E₄}
    {k₂ : C₆ ⊗ G₄ ⟶ C₆ ⊗ G₄} {k₃ : F₆ ⊗ G₄ ⟶ F₆ ⊗ G₄} {n₃ : C₄ ⊗ A₈ ⟶ E₈ ⊗ E₄}
    {n₄ : C₆ ⊗ B₃ ⟶ F₃ ⊗ F₆} {n₅ : E₄ ⊗ A₉ ⟶ G₄ ⊗ G₉} {n₆ : F₆ ⊗ G₄ ⟶ H₄ ⊗ H₆}
    (h₃ : ∀ R, couponFront k (A₈ ⊗ R) ≫ C₆ ◁ couponFront (n₃ ≫ (β_ E₈ E₄).hom) R =
      C₆ ◁ couponFront (n₃ ≫ (β_ E₈ E₄).hom) R ≫ couponFront k₁ (E₈ ⊗ R))
    (h₅ : ∀ R, couponFront k₁ (A₉ ⊗ R) ≫ C₆ ◁ couponFront n₅ R =
      C₆ ◁ couponFront n₅ R ≫ couponFront k₂ (G₉ ⊗ R))
    (h₄ : ∀ R, B₃ ◁ couponFront k₂ R ≫ couponFront ((β_ B₃ C₆).hom ≫ n₄) (G₄ ⊗ R) =
      couponFront ((β_ B₃ C₆).hom ≫ n₄) (G₄ ⊗ R) ≫ F₃ ◁ couponFront k₃ R)
    (h₆ : ∀ R, couponFront k₃ R ≫ couponFront n₆ R = couponFront n₆ R) (R : C) :
    B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront k (A₈ ⊗ (A₉ ⊗ R)) ≫ pullThree B₃ Aᵢ A₂ C₆ _ ≫
        C₆ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront n₃ _ ≫ couponFront n₄ _ ≫
        F₃ ◁ (F₆ ◁ Aᵢ ◁ A₂ ◁ (E₈ ◁ couponFront n₅ R ≫ passFront E₈ G₄ _) ≫
          F₆ ◁ pullTwo Aᵢ A₂ G₄ _ ≫ couponFront n₆ _) =
      pullThree B₃ Aᵢ A₂ C₆ _ ≫
        C₆ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront n₃ _ ≫ couponFront n₄ _ ≫
        F₃ ◁ (F₆ ◁ Aᵢ ◁ A₂ ◁ (E₈ ◁ couponFront n₅ R ≫ passFront E₈ G₄ _) ≫
          F₆ ◁ pullTwo Aᵢ A₂ G₄ _ ≫ couponFront n₆ _) := by
  let Q := couponFront n₃ (A₉ ⊗ R) ≫ E₈ ◁ couponFront n₅ R ≫ passFront E₈ G₄ (G₉ ⊗ R)
  let X := E₈ ⊗ (G₉ ⊗ R)
  have hQ : couponFront k _ ≫ C₆ ◁ Q = C₆ ◁ Q ≫ couponFront k₂ X := by
    have e : Q = couponFront (n₃ ≫ (β_ E₈ E₄).hom) (A₉ ⊗ R) ≫ E₄ ◁ passFront E₈ A₉ R ≫
        couponFront n₅ (E₈ ⊗ R) ≫ G₄ ◁ passFrontInv E₈ G₉ R := by
      have p := congrArg (fun t => t ≫ G₄ ◁ passFrontInv E₈ G₉ R)
        (passFront_couponFront n₅ E₈ R)
      simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, passFront_inv,
        MonoidalCategory.whiskerLeft_id, Category.comp_id] at p
      simp only [Q, p, ← couponFront_comp, ← passFront_eq, Category.assoc]
    rw [e]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% h₃, ← whisker_couponFront_assoc, reassoc_of% h₅, ← whisker_couponFront]
  have whole : pullThree B₃ Aᵢ A₂ C₆ _ ≫
        C₆ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront n₃ _ ≫ couponFront n₄ _ ≫
        F₃ ◁ (F₆ ◁ Aᵢ ◁ A₂ ◁ (E₈ ◁ couponFront n₅ R ≫ passFront E₈ G₄ _) ≫
          F₆ ◁ pullTwo Aᵢ A₂ G₄ _ ≫ couponFront n₆ _) =
      B₃ ◁ Aᵢ ◁ A₂ ◁ C₆ ◁ Q ≫
        B₃ ◁ (pullTwo Aᵢ A₂ C₆ _ ≫ C₆ ◁ pullTwo Aᵢ A₂ G₄ X) ≫
          couponFront ((β_ B₃ C₆).hom ≫ n₄) _ ≫ F₃ ◁ couponFront n₆ _ := by
    have q : pullThree B₃ Aᵢ A₂ C₆ _ ≫ C₆ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ Q =
        B₃ ◁ Aᵢ ◁ A₂ ◁ C₆ ◁ Q ≫ pullThree B₃ Aᵢ A₂ C₆ _ := (whisker_pullThree Q).symm
    simp only [Q, MonoidalCategory.whiskerLeft_comp, Category.assoc] at q ⊢
    simp only [← whisker_couponFront_assoc n₄]
    rw [reassoc_of% q]
    simp only [pullThree, ← couponFront_comp, ← passFront_eq, Category.assoc]
    rw [whisker_passFront_assoc]
  rw [whole, ← MonoidalCategory.whiskerLeft_comp_assoc B₃ (Aᵢ ◁ _),
    ← MonoidalCategory.whiskerLeft_comp Aᵢ, ← MonoidalCategory.whiskerLeft_comp A₂, hQ]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc B₃ (Aᵢ ◁ A₂ ◁ couponFront k₂ X),
    ← MonoidalCategory.whiskerLeft_comp_assoc B₃ (Aᵢ ◁ A₂ ◁ couponFront k₂ X ≫ _),
    Category.assoc, pullTwo_pair]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% h₄, ← MonoidalCategory.whiskerLeft_comp F₃, h₆]

end FieldTheoryResults.Orbifold

end
