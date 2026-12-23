/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookPathRules
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookPicture
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.FlipSaddleNeg
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.NeutralMoves
import Canon.Lemmas.TensorCat.PivotalRotation

/-!
# The saddles as slabs

The picture of a flip draws a saddle with one leg turned over a crossing.  The saddle turned half
round, of a coupon turned half round, is the coupon with its left leg turned, the crossing and one
more turn; a saddle is the coupon with a cup beside it and the crossing moved above the coupon.

In a pivotal category a coupon turned twice to the right is the coupon turned twice to the left:
both are its mate.

## Main results

* `DefectTQFT.BookPicture.saddleTurned_turnLeft_turnLeft`,
  `DefectTQFT.BookPicture.saddleTurned_turnRight_turnRight`: the saddle turned half round.
* `DefectTQFT.BookPicture.saddleTurned_eq_turnRight`, `saddleTurned_eq_turnRight_crossMap`: the
  same from the other side, the coupon turned to the right.
* `DefectTQFT.BookPicture.saddle_eq_cup`, with `saddle_eq_cup_crossMap`, `saddle_eq_cup_β` and
  `saddle_eq_cup_β_inv`: the saddle.
-/

open CategoryTheory MonoidalCategory Autonomous
open CategoryTheory.PivotalCategoryB (leftDualPairing)
open DefectTQFT.NeutralBraiding (leftEv)

universe v u

namespace DefectTQFT.BookPicture

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The saddle turned half round of a coupon turned twice to the left: the second turn is
straightened against the closing of the saddle. -/
theorem saddleTurned_turnLeft_turnLeft {a a' b b' c c' d d' d₂ : C} (t : a ⊗ b ⟶ c ⊗ d)
    (σ : d' ⊗ b ⟶ b ⊗ d') (cva : 𝟙_ C ⟶ a' ⊗ a) (evd : d ⊗ d' ⟶ 𝟙_ C)
    (cvb : 𝟙_ C ⟶ b' ⊗ b) (evc : c ⊗ c' ⟶ 𝟙_ C) (cv : 𝟙_ C ⟶ d₂ ⊗ d')
    (ev : b ⊗ b' ⟶ 𝟙_ C) (z : 𝟙 b ⊗≫ b ◁ cvb ⊗≫ ev ▷ b ⊗≫ 𝟙 b = 𝟙 b) :
    saddleTurned (turnLeft (turnLeft t cva evd) cvb evc) σ cv ev =
      turnLeft (σ ≫ turnLeft t cva evd) cv evc := by
  let U := turnLeft t cva evd
  let X : b ⊗ (d' ⊗ c') ⟶ a' := 𝟙 _ ⊗≫ U ▷ c' ⊗≫ a' ◁ evc ⊗≫ 𝟙 a'
  calc _ = 𝟙 _ ⊗≫ cv ▷ (b ⊗ c') ⊗≫ d₂ ◁ σ ▷ c' ⊗≫ d₂ ◁ ((b ◁ cvb) ▷ (d' ⊗ c')) ⊗≫
        d₂ ◁ ((b ⊗ b') ◁ X ≫ ev ▷ a') ⊗≫ 𝟙 _ := by
        simp only [saddleTurned, turnLeft, U, X]; monoidal
    _ = 𝟙 _ ⊗≫ cv ▷ (b ⊗ c') ⊗≫ d₂ ◁ σ ▷ c' ⊗≫
        d₂ ◁ ((𝟙 b ⊗≫ b ◁ cvb ⊗≫ ev ▷ b ⊗≫ 𝟙 b) ▷ (d' ⊗ c')) ⊗≫ d₂ ◁ X ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by rw [z]; simp only [turnLeft, U, X]; monoidal

/-- The saddle turned half round of a coupon turned twice to the right is the coupon turned to
the right, a crossing and one more turn, when the crossings carry the cup and the cap across. -/
theorem saddleTurned_eq_turnRight {a a' b b' c c' d d' : C} (t : a ⊗ b ⟶ c ⊗ d)
    (σ : d ⊗ b' ⟶ b' ⊗ d) (σ' : d' ⊗ b ⟶ b ⊗ d') (μ : b ⊗ d ⟶ d ⊗ b)
    (cva : 𝟙_ C ⟶ a ⊗ a') (cvb : 𝟙_ C ⟶ b ⊗ b') (cv : 𝟙_ C ⟶ d ⊗ d')
    (evc : c' ⊗ c ⟶ 𝟙_ C) (evd : d' ⊗ d ⟶ 𝟙_ C) (ev : b ⊗ b' ⟶ 𝟙_ C)
    (z : 𝟙 d ⊗≫ cv ▷ d ⊗≫ d ◁ evd ⊗≫ 𝟙 d = 𝟙 d)
    (hcv : 𝟙 b ⊗≫ cv ▷ b ⊗≫ d ◁ σ' ⊗≫ 𝟙 (d ⊗ (b ⊗ d')) =
      𝟙 b ⊗≫ b ◁ cv ⊗≫ μ ▷ d' ⊗≫ 𝟙 (d ⊗ (b ⊗ d')))
    (hev : b ◁ σ ⊗≫ ev ▷ d ⊗≫ 𝟙 d = 𝟙 (b ⊗ (d ⊗ b')) ⊗≫ μ ▷ b' ⊗≫ d ◁ ev ⊗≫ 𝟙 d) :
    saddleTurned (turnRight (turnRight t cvb evc) cva evd) σ' cv ev =
      turnRight (turnRight t cvb evc ≫ σ) cva ev := by
  let U := turnRight t cvb evc
  let T : d' ⊗ c' ⟶ b' ⊗ a' := turnRight U cva evd
  let R : c' ⟶ (d ⊗ b') ⊗ a' := 𝟙 _ ⊗≫ c' ◁ cva ⊗≫ U ▷ a'
  calc _ = 𝟙 _ ⊗≫ (𝟙 b ⊗≫ cv ▷ b ⊗≫ d ◁ σ' ⊗≫ 𝟙 (d ⊗ (b ⊗ d'))) ▷ c' ⊗≫
        (d ⊗ b) ◁ T ⊗≫ d ◁ ev ▷ a' ⊗≫ 𝟙 _ := by
        simp only [saddleTurned, T, U]; monoidal
    _ = 𝟙 _ ⊗≫ b ◁ cv ▷ c' ⊗≫ (μ ▷ (d' ⊗ c') ≫ (d ⊗ b) ◁ T) ⊗≫ d ◁ ev ▷ a' ⊗≫ 𝟙 _ := by
        rw [hcv]; monoidal
    _ = 𝟙 _ ⊗≫ b ◁ (cv ▷ c' ≫ (d ⊗ d') ◁ R) ⊗≫
        b ◁ d ◁ evd ▷ (b' ⊗ a') ⊗≫ μ ▷ (b' ⊗ a') ⊗≫ d ◁ ev ▷ a' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; simp only [T, R, turnRight]; monoidal
    _ = 𝟙 _ ⊗≫ b ◁ R ⊗≫ b ◁ (𝟙 d ⊗≫ cv ▷ d ⊗≫ d ◁ evd ⊗≫ 𝟙 d) ▷ (b' ⊗ a') ⊗≫
        (𝟙 (b ⊗ (d ⊗ b')) ⊗≫ μ ▷ b' ⊗≫ d ◁ ev ⊗≫ 𝟙 d) ▷ a' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [z, ← hev]; simp only [turnRight, U, R]; monoidal

/-- The back form of the saddle turned half round, with crossings of one kind. -/
theorem saddleTurned_eq_turnRight_crossMap [BraidedCategory C] (p : Bool) {a a' b b' c c' d d' : C}
    (t : a ⊗ b ⟶ c ⊗ d) (cva : 𝟙_ C ⟶ a ⊗ a') (cvb : 𝟙_ C ⟶ b ⊗ b') (cv : 𝟙_ C ⟶ d ⊗ d')
    (evc : c' ⊗ c ⟶ 𝟙_ C) (evd : d' ⊗ d ⟶ 𝟙_ C) (ev : b ⊗ b' ⟶ 𝟙_ C)
    (z : 𝟙 d ⊗≫ cv ▷ d ⊗≫ d ◁ evd ⊗≫ 𝟙 d = 𝟙 d) :
    saddleTurned (turnRight (turnRight t cvb evc) cva evd) (crossMap p d' b) cv ev =
      turnRight (turnRight t cvb evc ≫ crossMap p d b') cva ev := by
  have hi : ∀ X Y : C, crossMap (!p) X Y ≫ crossMap p Y X = 𝟙 _ := by
    intro X Y; cases p <;> simp [crossMap]
  have hu : crossMap (!p) (𝟙_ C) d = (λ_ d).hom ≫ (ρ_ d).inv := by
    cases p
    · exact braiding_tensorUnit_left d
    · exact braiding_inv_tensorUnit_right d
  have hT : crossMap (!p) (b ⊗ b') d = (α_ b b' d).hom ≫ b ◁ crossMap (!p) b' d ≫
      (α_ b d b').inv ≫ crossMap (!p) b d ▷ b' ≫ (α_ d b b').hom := by
    cases p
    · exact BraidedCategory.braiding_tensor_left_hom b b' d
    · exact BraidedCategory.braiding_tensor_right_inv d b b'
  have hN : crossMap (!p) (b ⊗ b') d ≫ d ◁ ev = ev ▷ d ≫ crossMap (!p) (𝟙_ C) d := by
    cases p
    · exact (BraidedCategory.braiding_naturality_left ev d).symm
    · exact (BraidedCategory.braiding_inv_naturality_left ev d).symm
  have hi' : ∀ X Y : C, crossMap p X Y ≫ crossMap (!p) Y X = 𝟙 _ := by
    intro X Y; cases p <;> simp [crossMap]
  refine saddleTurned_eq_turnRight t _ _ (crossMap (!p) b d) cva cvb cv evc evd ev z ?_ ?_
  · calc _ = 𝟙 b ⊗≫ (b ◁ cv ≫ crossMap (!p) b (d ⊗ d')) ⊗≫ d ◁ crossMap p d' b ⊗≫
          𝟙 (d ⊗ (b ⊗ d')) := by
          rw [crossMap_naturality_right, crossMap_unit_right]; monoidal
      _ = 𝟙 b ⊗≫ b ◁ cv ⊗≫ crossMap (!p) b d ▷ d' ⊗≫
          d ◁ (crossMap (!p) b d' ≫ crossMap p d' b) ⊗≫ 𝟙 (d ⊗ (b ⊗ d')) := by
          rw [crossMap_tensor_right]; monoidal
      _ = _ := by rw [hi]; monoidal
  · calc _ = b ◁ crossMap p d b' ⊗≫ (ev ▷ d ≫ crossMap (!p) (𝟙_ C) d) ⊗≫ 𝟙 d := by
          rw [hu]; monoidal
      _ = 𝟙 _ ⊗≫ b ◁ (crossMap p d b' ≫ crossMap (!p) b' d) ⊗≫
          crossMap (!p) b d ▷ b' ⊗≫ d ◁ ev ⊗≫ 𝟙 d := by
          rw [← hN, hT]; monoidal
      _ = _ := by rw [hi']; monoidal

/-- A mate read with renamed duals. -/
theorem mate_rename {X X₁ X₂ Y Y₁ Y₂ : C} (f : X ⟶ Y) (i : X₁ ⟶ X₂) (j : Y₂ ⟶ Y₁)
    (cv : 𝟙_ C ⟶ X ⊗ X₁) (ev : Y₁ ⊗ Y ⟶ 𝟙_ C) :
    (𝟙 _ ⊗≫ Y₂ ◁ (cv ≫ X ◁ i) ⊗≫ Y₂ ◁ f ▷ X₂ ⊗≫ (j ▷ Y ≫ ev) ▷ X₂ ⊗≫ 𝟙 X₂ : Y₂ ⟶ X₂) =
      j ≫ (𝟙 Y₁ ⊗≫ Y₁ ◁ cv ⊗≫ Y₁ ◁ f ▷ X₁ ⊗≫ ev ▷ X₁ ⊗≫ 𝟙 X₁) ≫ i := by
  calc _ = 𝟙 _ ⊗≫ Y₂ ◁ cv ⊗≫ ((Y₂ ⊗ X) ◁ i ≫ (Y₂ ◁ f ≫ j ▷ Y ≫ ev) ▷ X₂) ⊗≫ 𝟙 X₂ := by
        monoidal
    _ = 𝟙 _ ⊗≫ Y₂ ◁ cv ⊗≫ (Y₂ ◁ f ≫ j ▷ Y) ▷ X₁ ⊗≫ ev ▷ X₁ ⊗≫ i := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Y₂ ◁ cv ≫ j ▷ (X ⊗ X₁)) ⊗≫ Y₁ ◁ f ▷ X₁ ⊗≫ ev ▷ X₁ ⊗≫ i := by
        rw [whisker_exchange]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- A mate on the other side read with renamed duals. -/
theorem leftMate_rename {X X₁ X₂ Y Y₁ Y₂ : C} (f : X ⟶ Y) (i : X₁ ⟶ X₂) (j : Y₂ ⟶ Y₁)
    (cv : 𝟙_ C ⟶ X₁ ⊗ X) (ev : Y ⊗ Y₁ ⟶ 𝟙_ C) :
    (𝟙 _ ⊗≫ (cv ≫ i ▷ X) ▷ Y₂ ⊗≫ X₂ ◁ f ▷ Y₂ ⊗≫ X₂ ◁ (Y ◁ j ≫ ev) ⊗≫ 𝟙 X₂ : Y₂ ⟶ X₂) =
      j ≫ (𝟙 Y₁ ⊗≫ cv ▷ Y₁ ⊗≫ X₁ ◁ f ▷ Y₁ ⊗≫ X₁ ◁ ev ⊗≫ 𝟙 X₁) ≫ i := by
  calc _ = 𝟙 _ ⊗≫ cv ▷ Y₂ ⊗≫ (i ▷ (X ⊗ Y₂) ≫ X₂ ◁ (f ▷ Y₂ ≫ Y ◁ j ≫ ev)) ⊗≫ 𝟙 X₂ := by
        monoidal
    _ = 𝟙 _ ⊗≫ cv ▷ Y₂ ⊗≫ X₁ ◁ (f ▷ Y₂ ≫ Y ◁ j) ⊗≫ X₁ ◁ ev ⊗≫ i := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (cv ▷ Y₂ ≫ (X₁ ⊗ X) ◁ j) ⊗≫ X₁ ◁ f ▷ Y₁ ⊗≫ X₁ ◁ ev ⊗≫ i := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

section Pivotal

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- In a pivotal category a coupon turned twice to the right is the coupon turned twice to the
left. -/
theorem turnRight_turnRight_eq_turnLeft_turnLeft {a b c d : C} (t : a ⊗ b ⟶ c ⊗ d) :
    turnRight (turnRight t (η_ b (bᘁ : C)) (ε_ c (cᘁ : C))) (η_ a (aᘁ : C)) (ε_ d (dᘁ : C)) =
      turnLeft (turnLeft t (@ExactPairing.coevaluation C _ _ (aᘁ : C) a (leftDualPairing a))
          (leftEv d))
        (@ExactPairing.coevaluation C _ _ (bᘁ : C) b (leftDualPairing b)) (leftEv c) := by
  let i := rightDualTensorIso a b
  let j := rightDualTensorIso c d
  let pab := leftDualPairing (a ⊗ b)
  let pcd := leftDualPairing (c ⊗ d)
  have hη : η_ (a ⊗ b) ((a ⊗ b)ᘁ : C) ≫ (a ⊗ b) ◁ i.hom =
      η_ a (aᘁ : C) ⊗≫ (a ◁ η_ b (bᘁ : C)) ▷ (aᘁ : C) ⊗≫ 𝟙 _ := by
    rw [PivotalCategoryB.coevaluation_tensor_eq, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  have hε := rightDualTensorIso_inv_whiskerRight_evaluation c d
  have hηL := PivotalCategoryB.leftDualPairing_tensor_coevaluation a b
  have hεL := PivotalCategoryB.leftDualPairing_tensor_evaluation c d
  let pa := leftDualPairing a
  let pb := leftDualPairing b
  let pc := leftDualPairing c
  let pd := leftDualPairing d
  rw [ExactPairing.tensor_coevaluation] at hηL
  rw [ExactPairing.tensor_evaluation] at hεL
  have hR : turnRight (turnRight t (η_ b (bᘁ : C)) (ε_ c (cᘁ : C))) (η_ a (aᘁ : C))
      (ε_ d (dᘁ : C)) = j.inv ≫ tᘁ ≫ i.hom := by
    refine Eq.trans ?_ ((mate_rename t i.hom j.inv (η_ (a ⊗ b) ((a ⊗ b)ᘁ : C))
      (ε_ (c ⊗ d) ((c ⊗ d)ᘁ : C))).trans ?_)
    · rw [hη, hε]; simp only [turnRight]; monoidal
    · dsimp only [rightAdjointMate]; monoidal
  have hL : turnLeft (turnLeft t (@ExactPairing.coevaluation C _ _ (aᘁ : C) a (leftDualPairing a))
      (leftEv d)) (@ExactPairing.coevaluation C _ _ (bᘁ : C) b (leftDualPairing b)) (leftEv c) =
      j.inv ≫ @Pivotal.leftMate C _ _ (a ⊗ b) ((a ⊗ b)ᘁ : C) (c ⊗ d) ((c ⊗ d)ᘁ : C) pab pcd t ≫
        i.hom := by
    refine Eq.trans ?_ ((leftMate_rename t i.hom j.inv
      (@ExactPairing.coevaluation C _ _ ((a ⊗ b)ᘁ : C) (a ⊗ b) pab)
      (@ExactPairing.evaluation C _ _ ((c ⊗ d)ᘁ : C) (c ⊗ d) pcd)).trans ?_)
    · rw [hηL, hεL]; simp only [turnLeft, leftEv]; monoidal
    · dsimp only [Pivotal.leftMate]; monoidal
  rw [hR, hL]
  exact congrArg (j.inv ≫ · ≫ i.hom) (PivotalCategoryB.matesAgree t)

/-- **The saddle turned half round as a slab**: of a coupon turned twice to the right it is the
coupon with its left leg turned, the crossing below it, and one more turn. -/
theorem saddleTurned_turnRight_turnRight {a b c d : C} (t : a ⊗ b ⟶ c ⊗ d)
    (σ : (dᘁ : C) ⊗ b ⟶ b ⊗ (dᘁ : C)) :
    saddleTurned
        (turnRight (turnRight t (η_ b (bᘁ : C)) (ε_ c (cᘁ : C))) (η_ a (aᘁ : C))
          (ε_ d (dᘁ : C))) σ (η_ d (dᘁ : C)) (leftEv b) =
      turnLeft (σ ≫ turnLeft t (@ExactPairing.coevaluation C _ _ (aᘁ : C) a (leftDualPairing a))
        (leftEv d)) (η_ d (dᘁ : C)) (leftEv c) := by
  rw [turnRight_turnRight_eq_turnLeft_turnLeft]
  refine saddleTurned_turnLeft_turnLeft t σ _ _ _ _ _ _ ?_
  let p := leftDualPairing b
  calc _ = 𝟙 _ ⊗≫ (b ◁ @ExactPairing.coevaluation C _ _ (bᘁ : C) b p ⊗≫
        @ExactPairing.evaluation C _ _ (bᘁ : C) b p ▷ b) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [@ExactPairing.coevaluation_evaluation'' C _ _ _ _ p]; monoidal

end Pivotal

/-! ### The saddle -/

section Saddle

variable {a b b' c d d' : C}

/-- **The saddle as a slab**: when the crossings carry the cup and the cap across, the crossing
goes above the coupon and the cup stands beside it. -/
theorem saddle_eq_cup (t : a ⊗ b ⟶ c ⊗ d) (σ : d' ⊗ b ⟶ b ⊗ d') (τ : d' ⊗ b' ⟶ b' ⊗ d')
    (σ' : d ⊗ b' ⟶ b' ⊗ d) (cv : 𝟙_ C ⟶ b ⊗ b') (ev : d ⊗ d' ⟶ 𝟙_ C)
    (hcv : 𝟙 d' ⊗≫ d' ◁ cv ⊗≫ σ ▷ b' ⊗≫ b ◁ τ =
      𝟙 d' ⊗≫ cv ▷ d' ⊗≫ 𝟙 (b ⊗ (b' ⊗ d')))
    (hev : d ◁ τ ⊗≫ σ' ▷ d' ⊗≫ b' ◁ ev ⊗≫ 𝟙 b' =
      𝟙 (d ⊗ (d' ⊗ b')) ⊗≫ ev ▷ b' ⊗≫ 𝟙 b') :
    saddle t σ cv ev =
      𝟙 _ ⊗≫ a ◁ cv ▷ d' ⊗≫ t ▷ (b' ⊗ d') ⊗≫ c ◁ σ' ▷ d' ⊗≫ (c ⊗ b') ◁ ev ⊗≫ 𝟙 _ := by
  symm
  calc _ = 𝟙 _ ⊗≫ a ◁ (𝟙 d' ⊗≫ cv ▷ d' ⊗≫ 𝟙 (b ⊗ (b' ⊗ d'))) ⊗≫ t ▷ (b' ⊗ d') ⊗≫
        c ◁ σ' ▷ d' ⊗≫ (c ⊗ b') ◁ ev ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (a ⊗ d') ◁ cv ⊗≫ a ◁ σ ▷ b' ⊗≫ ((a ⊗ b) ◁ τ ≫ t ▷ (b' ⊗ d')) ⊗≫
        c ◁ σ' ▷ d' ⊗≫ (c ⊗ b') ◁ ev ⊗≫ 𝟙 _ := by rw [← hcv]; monoidal
    _ = 𝟙 _ ⊗≫ (a ⊗ d') ◁ cv ⊗≫ a ◁ σ ▷ b' ⊗≫ t ▷ (d' ⊗ b') ⊗≫
        c ◁ (d ◁ τ ⊗≫ σ' ▷ d' ⊗≫ b' ◁ ev ⊗≫ 𝟙 b') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by rw [hev]; simp only [saddle]; monoidal

/-- The saddle as a slab, with crossings of one kind in a braided category. -/
theorem saddle_eq_cup_crossMap [BraidedCategory C] (p : Bool) (t : a ⊗ b ⟶ c ⊗ d)
    (cv : 𝟙_ C ⟶ b ⊗ b') (ev : d ⊗ d' ⟶ 𝟙_ C) :
    saddle t (crossMap p d' b) cv ev =
      𝟙 _ ⊗≫ a ◁ cv ▷ d' ⊗≫ t ▷ (b' ⊗ d') ⊗≫ c ◁ crossMap p d b' ▷ d' ⊗≫
        (c ⊗ b') ◁ ev ⊗≫ 𝟙 _ := by
  have hu : crossMap p (𝟙_ C) b' = (λ_ b').hom ≫ (ρ_ b').inv := by
    cases p
    · exact braiding_inv_tensorUnit_right b'
    · exact braiding_tensorUnit_left b'
  have hT : crossMap p (d ⊗ d') b' = (α_ d d' b').hom ≫ d ◁ crossMap p d' b' ≫
      (α_ d b' d').inv ≫ crossMap p d b' ▷ d' ≫ (α_ b' d d').hom := by
    cases p
    · exact BraidedCategory.braiding_tensor_right_inv b' d d'
    · exact BraidedCategory.braiding_tensor_left_hom d d' b'
  have hN : crossMap p (d ⊗ d') b' ≫ b' ◁ ev = ev ▷ b' ≫ crossMap p (𝟙_ C) b' := by
    cases p
    · exact (BraidedCategory.braiding_inv_naturality_left ev b').symm
    · exact (BraidedCategory.braiding_naturality_left ev b').symm
  refine saddle_eq_cup t _ (crossMap p d' b') _ cv ev ?_ ?_
  · calc _ = 𝟙 d' ⊗≫ (d' ◁ cv ≫ crossMap p d' (b ⊗ b')) ⊗≫ 𝟙 (b ⊗ (b' ⊗ d')) := by
          rw [crossMap_tensor_right]; monoidal
      _ = _ := by rw [crossMap_naturality_right, crossMap_unit_right]; monoidal
  · calc _ = 𝟙 (d ⊗ (d' ⊗ b')) ⊗≫ (crossMap p (d ⊗ d') b' ≫ b' ◁ ev) ⊗≫ 𝟙 b' := by
          rw [hT]; monoidal
      _ = _ := by rw [hN, hu]; monoidal

variable (N : NeutralBraiding C)

/-- The saddle as a slab, the moving leg a member in front. -/
theorem saddle_eq_cup_β (t : a ⊗ b ⟶ c ⊗ d) (h1 : N.mem (𝟙_ C)) (hd : N.mem d)
    (h' : N.mem d') (cv : 𝟙_ C ⟶ b ⊗ b') (ev : d ⊗ d' ⟶ 𝟙_ C) :
    saddle t (N.β d' h' b).hom cv ev =
      𝟙 _ ⊗≫ a ◁ cv ▷ d' ⊗≫ t ▷ (b' ⊗ d') ⊗≫ c ◁ (N.β d hd b').hom ▷ d' ⊗≫
        (c ⊗ b') ◁ ev ⊗≫ 𝟙 _ := by
  refine saddle_eq_cup t _ (N.β d' h' b').hom _ cv ev ?_ ?_
  · calc _ = 𝟙 d' ⊗≫ (d' ◁ cv ≫ (N.β d' h' (b ⊗ b')).hom) ⊗≫ 𝟙 (b ⊗ (b' ⊗ d')) := by
          rw [N.β_tensor_right]; monoidal
      _ = _ := by rw [N.natural_right, N.β_unit_right d' h']; monoidal
  · calc _ = 𝟙 (d ⊗ (d' ⊗ b')) ⊗≫ ((N.β (d ⊗ d') (N.tensor_mem hd h') b').hom ≫ b' ◁ ev) ⊗≫
          𝟙 b' := by
          rw [N.β_tensor_left d d' hd h']; monoidal
      _ = _ := by rw [← N.natural_left _ h1, N.β_unit h1]; monoidal

/-- The saddle as a slab, the two legs of the cup members in front. -/
theorem saddle_eq_cup_β_inv (t : a ⊗ b ⟶ c ⊗ d) (h1 : N.mem (𝟙_ C)) (h : N.mem b)
    (hb : N.mem b') (cv : 𝟙_ C ⟶ b ⊗ b') (ev : d ⊗ d' ⟶ 𝟙_ C) :
    saddle t (N.β b h d').inv cv ev =
      𝟙 _ ⊗≫ a ◁ cv ▷ d' ⊗≫ t ▷ (b' ⊗ d') ⊗≫ c ◁ (N.β b' hb d).inv ▷ d' ⊗≫
        (c ⊗ b') ◁ ev ⊗≫ 𝟙 _ := by
  have hbb := N.tensor_mem h hb
  have e : (N.β (b ⊗ b') hbb d').inv = (α_ d' b b').inv ≫ (N.β b h d').inv ▷ b' ≫
      (α_ b d' b').hom ≫ b ◁ (N.β b' hb d').inv ≫ (α_ b b' d').inv := by
    rw [← cancel_epi (N.β (b ⊗ b') hbb d').hom, Iso.hom_inv_id, N.β_tensor_left b b' h hb]
    simp
  have e1 : (N.β (𝟙_ C) h1 d').inv = (ρ_ d').hom ≫ (λ_ d').inv := by
    rw [← cancel_epi (N.β (𝟙_ C) h1 d').hom, Iso.hom_inv_id, N.β_unit h1]
    simp
  refine saddle_eq_cup t _ (N.β b' hb d').inv _ cv ev ?_ ?_
  · calc _ = 𝟙 d' ⊗≫ (d' ◁ cv ≫ (N.β (b ⊗ b') hbb d').inv) ⊗≫ 𝟙 (b ⊗ (b' ⊗ d')) := by
          rw [e]; monoidal
      _ = _ := by rw [N.β_inv_natural_left h1 hbb cv d', e1]; monoidal
  · calc _ = 𝟙 (d ⊗ (d' ⊗ b')) ⊗≫ ((N.β b' hb (d ⊗ d')).inv ≫ b' ◁ ev) ⊗≫ 𝟙 b' := by
          rw [BookCells.β_inv_tensor_right]; monoidal
      _ = _ := by rw [← N.β_inv_natural_right, BookCells.β_inv_unit N hb]; monoidal

end Saddle

end DefectTQFT.BookPicture
