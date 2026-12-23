/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.LetterReduction
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Strands

/-!
# The four flips of a window as two crossing strips

The four flips with the passages between them are done strand by strand: each strand of the left
strip crosses all strands of the right one before the next does.  So they are the crossing of two
strips of three groups of strands each.

## Main results

* `FieldTheoryResults.Orbifold.windowCross_eq_strips`: the four flips as two crossing strips.
-/

open CategoryTheory MonoidalCategory BraidedCategory
open DefectTQFT DefectTQFT.BookCells

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {G H I M E G' U V W E' P R : C}

/-- An object pulled left behind three is one braiding. -/
theorem pullThree_eq_braiding (H I M X R : C) :
    pullThree H I M X R = 𝟙 _ ⊗≫ (β_ ((H ⊗ I) ⊗ M) X).hom ▷ R ⊗≫ 𝟙 _ := by
  simp only [pullThree, pullTwo, passFront_eq, couponFront, BraidedCategory.braiding_tensor_left_hom]
  monoidal

/-- A strand crosses a strip: two flips at the outer lines, passages at the others. -/
theorem strand_passages (fA : E ⊗ G' ⟶ G' ⊗ E) (fB : E ⊗ E' ⟶ E' ⊗ E) :
    couponFront fA (U ⊗ (V ⊗ (W ⊗ (E' ⊗ R)))) ≫
        G' ◁ (passFront E U _ ≫ U ◁ (passFront E V _ ≫ V ◁ (passFront E W _ ≫
          W ◁ couponFront fB R))) =
      𝟙 _ ⊗≫ crossPairBar (crossPairBar fA (β_ E ((U ⊗ V) ⊗ W)).hom) fB ▷ R ⊗≫ 𝟙 _ := by
  simp only [passFront_eq, couponFront, crossPairBar, BraidedCategory.braiding_tensor_right_hom]
  monoidal

/-- Three strands cross a strip by passages. -/
theorem three_passages :
    pullThree H I M G' (U ⊗ (V ⊗ (W ⊗ (E' ⊗ R)))) ≫
        G' ◁ (pullThree H I M U _ ≫ U ◁ (pullThree H I M V _ ≫
          V ◁ (pullThree H I M W _ ≫ W ◁ pullThree H I M E' R))) =
      𝟙 _ ⊗≫ crossPairBar (crossPairBar (β_ ((H ⊗ I) ⊗ M) G').hom
        (β_ ((H ⊗ I) ⊗ M) ((U ⊗ V) ⊗ W)).hom) (β_ ((H ⊗ I) ⊗ M) E').hom ▷ R ⊗≫ 𝟙 _ := by
  simp only [pullThree_eq_braiding, crossPairBar]
  rw [BraidedCategory.braiding_tensor_right_hom ((H ⊗ I) ⊗ M) (U ⊗ V) W,
    BraidedCategory.braiding_tensor_right_hom ((H ⊗ I) ⊗ M) U V]
  monoidal

/-- Crossings of three groups of strands are done object by object. -/
theorem crossings_succ {X Y Y' Z Z' : C} (f : E ⊗ X ⟶ X ⊗ E) (g : G ⊗ X ⟶ X ⊗ G)
    (z : E ⊗ Y ⟶ Y') (i : H ⊗ (I ⊗ (M ⊗ Y')) ⟶ Z) (t : G ⊗ Z ⟶ Z') :
    G ◁ (H ◁ I ◁ M ◁ (couponFront f Y ≫ X ◁ z) ≫ pullThree H I M X Y' ≫ X ◁ i) ≫
        couponFront g Z ≫ X ◁ t =
      G ◁ (H ◁ I ◁ M ◁ couponFront f Y ≫ pullThree H I M X _) ≫ couponFront g _ ≫
        X ◁ (G ◁ (H ◁ I ◁ M ◁ z ≫ i) ≫ t) := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc G (H ◁ I ◁ M ◁ X ◁ z), whisker_pullThree,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_couponFront_assoc,
    whisker_couponFront_assoc]

/-- **The four flips of a window are two crossing strips.** -/
theorem windowCross_eq_strips (fA : E ⊗ G' ⟶ G' ⊗ E) (fL : G ⊗ G' ⟶ G' ⊗ G)
    (fB : E ⊗ E' ⟶ E' ⊗ E) (fC : G ⊗ E' ⟶ E' ⊗ G) (P H I M U V W R : C) :
    windowCross fA fL fB fC P H I M U V W R =
      P ◁ (𝟙 _ ⊗≫ crossPair (crossPair
          (crossPairBar (crossPairBar fL (β_ G ((U ⊗ V) ⊗ W)).hom) fC)
          (crossPairBar (crossPairBar (β_ ((H ⊗ I) ⊗ M) G').hom
            (β_ ((H ⊗ I) ⊗ M) ((U ⊗ V) ⊗ W)).hom) (β_ ((H ⊗ I) ⊗ M) E').hom))
          (crossPairBar (crossPairBar fA (β_ E ((U ⊗ V) ⊗ W)).hom) fB) ▷ R ⊗≫ 𝟙 _) := by
  have order : windowCross fA fL fB fC P H I M U V W R =
      P ◁ (G ◁ H ◁ I ◁ M ◁ (couponFront fA _ ≫
          G' ◁ (passFront E U _ ≫ U ◁ (passFront E V _ ≫ V ◁ (passFront E W _ ≫
            W ◁ couponFront fB R)))) ≫
        G ◁ (pullThree H I M G' _ ≫ G' ◁ (pullThree H I M U _ ≫ U ◁ (pullThree H I M V _ ≫
          V ◁ (pullThree H I M W _ ≫ W ◁ pullThree H I M E' (E ⊗ R))))) ≫
        (couponFront fL _ ≫ G' ◁ (passFront G U _ ≫ U ◁ (passFront G V _ ≫ V ◁ (passFront G W _ ≫
          W ◁ couponFront fC _))))) := by
    simp only [windowCross, pullFour, passFront_eq, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    simp only [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp_assoc]
    refine congrArg (P ◁ ·) ?_
    rw [crossings_succ, crossings_succ, crossings_succ, crossings_succ]
  rw [order, strand_passages, three_passages, strand_passages]
  refine congrArg (P ◁ ·) ?_
  simp only [crossPair]
  monoidal

end FieldTheoryResults.Orbifold

end
