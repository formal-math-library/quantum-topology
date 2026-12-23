/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookPicture
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.TurnPatterns
import Canon.Lemmas.Pivotal.Ribbon
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Turned coupons in a category with a twist

A coupon turned twice is turned half round, whichever way; a turned braiding is a braiding of the
other kind; what acts on a leg that is not turned stays there.

## Main results

* `FieldTheoryResults.Orbifold.turnRight_turnRight`: two turns either way.
* `FieldTheoryResults.Orbifold.turnLeft_braiding`, `turnLeft_braiding_inv`: braidings turned.
* `FieldTheoryResults.Orbifold.turnLeft_inner`: the legs that are not turned.
-/

open CategoryTheory MonoidalCategory
open DefectTQFT DefectTQFT.SurgeryHQFT
open TangleB.RibbonCat

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- **A coupon turned twice to the right is the coupon turned twice to the left**: both are its
mate, as the twist is natural and balanced. -/
theorem turnRight_turnRight {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θ) {a b c d : C} (t : a ⊗ b ⟶ c ⊗ d) :
    BookPicture.turnRight (BookPicture.turnRight t (η_ b (bᘁ : C)) (ε_ c (cᘁ : C))) (η_ a (aᘁ : C)) (ε_ d (dᘁ : C)) =
      BookPicture.turnLeft (BookPicture.turnLeft t (cupPair θ a false) (capPair θ d false))
        (cupPair θ b false) (capPair θ c false) := by
  let pab : ExactPairing (a ⊗ b) ((bᘁ : C) ⊗ (aᘁ : C)) := ExactPairing.tensor
  let pcd : ExactPairing (c ⊗ d) ((dᘁ : C) ⊗ (cᘁ : C)) := ExactPairing.tensor
  let qa := TensorCat.twistedPairing θ a
  let qb := TensorCat.twistedPairing θ b
  let qc := TensorCat.twistedPairing θ c
  let qd := TensorCat.twistedPairing θ d
  let qab : ExactPairing ((bᘁ : C) ⊗ (aᘁ : C)) (a ⊗ b) := ExactPairing.tensor
  let qcd : ExactPairing ((dᘁ : C) ⊗ (cᘁ : C)) (c ⊗ d) := ExactPairing.tensor
  let sab := @Pivotal.twistedSwap C _ _ _ (a ⊗ b) ((bᘁ : C) ⊗ (aᘁ : C)) pab (θ.app (a ⊗ b))
  let scd := @Pivotal.twistedSwap C _ _ _ (c ⊗ d) ((dᘁ : C) ⊗ (cᘁ : C)) pcd (θ.app (c ⊗ d))
  have hR : BookPicture.turnRight (BookPicture.turnRight t (η_ b (bᘁ : C)) (ε_ c (cᘁ : C)))
      (η_ a (aᘁ : C)) (ε_ d (dᘁ : C)) = @Pivotal.rightMate C _ _ _ _ _ _ pab pcd t := by
    simp only [BookPicture.turnRight, Pivotal.rightMate, pab, pcd, ExactPairing.tensor_coevaluation,
      ExactPairing.tensor_evaluation]
    monoidal
  have hL : BookPicture.turnLeft (BookPicture.turnLeft t (cupPair θ a false) (capPair θ d false))
      (cupPair θ b false) (capPair θ c false) = @Pivotal.leftMate C _ _ _ _ _ _ qab qcd t := by
    simp only [BookPicture.turnLeft, Pivotal.leftMate, qab, qcd, ExactPairing.tensor_coevaluation,
      ExactPairing.tensor_evaluation]
    monoidal
  have hev : ∀ x y : C,
      @ExactPairing.evaluation C _ _ ((yᘁ : C) ⊗ (xᘁ : C)) (x ⊗ y)
          (@Pivotal.twistedSwap C _ _ _ (x ⊗ y) ((yᘁ : C) ⊗ (xᘁ : C)) ExactPairing.tensor (θ.app (x ⊗ y))) =
        @ExactPairing.evaluation C _ _ ((yᘁ : C) ⊗ (xᘁ : C)) (x ⊗ y)
          (@ExactPairing.tensor C _ _ _ _ _ _ (TensorCat.twistedPairing θ y) (TensorCat.twistedPairing θ x)) := by
    intro x y
    let p : ExactPairing (x ⊗ y) ((yᘁ : C) ⊗ (xᘁ : C)) := ExactPairing.tensor
    let s := @Pivotal.twistedSwap C _ _ _ (x ⊗ y) ((yᘁ : C) ⊗ (xᘁ : C)) p (θ.app (x ⊗ y))
    let q := @ExactPairing.tensor C _ _ _ _ _ _ (TensorCat.twistedPairing θ y) (TensorCat.twistedPairing θ x)
    have h := @Pivotal.matesAgree_twistedSwap_tensor C _ _ _ x (xᘁ : C) y (yᘁ : C)
      ((yᘁ : C) ⊗ (xᘁ : C)) _ _ p (θ.app x) (θ.app y) (θ.app (x ⊗ y))
      (by simpa [Pivotal.monodromy] using hθ x y)
    have e := @Pivotal.leftMate_evaluation C _ _ (x ⊗ y) ((yᘁ : C) ⊗ (xᘁ : C)) (x ⊗ y)
      ((yᘁ : C) ⊗ (xᘁ : C)) s q (𝟙 _)
    have h1 : @Pivotal.rightMate C _ _ (x ⊗ y) ((yᘁ : C) ⊗ (xᘁ : C)) (x ⊗ y)
        ((yᘁ : C) ⊗ (xᘁ : C)) p p (𝟙 _) = 𝟙 _ := by
      simp only [Pivotal.rightMate, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
        Category.id_comp]
      rw [@ExactPairing.coevaluation_evaluation_assoc C _ _ _ _ p]
      simp
    rw [← h, h1] at e
    simpa using e
  have hS : @Pivotal.leftMate C _ _ _ _ _ _ sab scd t = @Pivotal.leftMate C _ _ _ _ _ _ qab qcd t := by
    apply @Pivotal.eq_of_whiskerLeft_comp_evaluation_eq C _ _ (a ⊗ b) ((bᘁ : C) ⊗ (aᘁ : C)) _ sab
    rw [@Pivotal.leftMate_evaluation C _ _ _ _ _ _ sab scd t, hev a b, hev c d]
    exact (@Pivotal.leftMate_evaluation C _ _ _ _ _ _ qab qcd t).symm
  rw [hR, hL, ← hS]
  exact @Pivotal.matesAgree_twistedSwap C _ _ _ _ _ _ _ pab pcd (θ.app (a ⊗ b)) (θ.app (c ⊗ d)) t
    (θ.hom.naturality t).symm

omit [RightRigidCategory C] in
/-- A turned braiding is an inverse braiding: the strand bent round keeps its side. -/
theorem turnLeft_braiding {a a' b : C} (cv : 𝟙_ C ⟶ a' ⊗ a) (ev : a ⊗ a' ⟶ 𝟙_ C)
    (z : cv ▷ a' ≫ (α_ a' a a').hom ≫ a' ◁ ev = (λ_ a').hom ≫ (ρ_ a').inv) :
    BookPicture.turnLeft (β_ a b).hom cv ev = (β_ a' b).inv := by
  have h : cv ▷ b ≫ (α_ a' a b).hom ≫ a' ◁ (β_ a b).hom =
      (λ_ b).hom ≫ (ρ_ b).inv ≫ b ◁ cv ≫ (α_ b a' a).inv ≫ (β_ a' b).inv ▷ a ≫
        (α_ a' b a).hom := by
    have e := BraidedCategory.braiding_naturality_left cv b
    rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at e
    rw [← cancel_mono ((α_ a' b a).inv ≫ (β_ a' b).hom ▷ a ≫ (α_ b a' a).hom)]
    simpa using e
  calc
    _ = 𝟙 _ ⊗≫ (cv ▷ b ≫ (α_ a' a b).hom ≫ a' ◁ (β_ a b).hom) ▷ a' ⊗≫ (a' ⊗ b) ◁ ev ⊗≫
        𝟙 _ := by
      simp only [BookPicture.turnLeft]; monoidal
    _ = 𝟙 _ ⊗≫ b ◁ cv ▷ a' ⊗≫ ((β_ a' b).inv ▷ (a ⊗ a') ≫ (a' ⊗ b) ◁ ev) ⊗≫ 𝟙 _ := by
      rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ b ◁ (cv ▷ a' ≫ (α_ a' a a').hom ≫ a' ◁ ev) ⊗≫ (β_ a' b).inv ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [z]; monoidal

omit [RightRigidCategory C] in
/-- A turned inverse braiding is a braiding. -/
theorem turnLeft_braiding_inv {a a' b : C} (cv : 𝟙_ C ⟶ a' ⊗ a) (ev : a ⊗ a' ⟶ 𝟙_ C)
    (z : cv ▷ a' ≫ (α_ a' a a').hom ≫ a' ◁ ev = (λ_ a').hom ≫ (ρ_ a').inv) :
    BookPicture.turnLeft (β_ b a).inv cv ev = (β_ b a').hom := by
  have h : cv ▷ b ≫ (α_ a' a b).hom ≫ a' ◁ (β_ b a).inv =
      (λ_ b).hom ≫ (ρ_ b).inv ≫ b ◁ cv ≫ (α_ b a' a).inv ≫ (β_ b a').hom ▷ a ≫
        (α_ a' b a).hom := by
    have e := BraidedCategory.braiding_inv_naturality_left cv b
    rw [BraidedCategory.braiding_tensor_right_inv, braiding_inv_tensorUnit_right] at e
    rw [← cancel_mono ((α_ a' b a).inv ≫ (β_ b a').inv ▷ a ≫ (α_ b a' a).hom)]
    simpa using e
  calc
    _ = 𝟙 _ ⊗≫ (cv ▷ b ≫ (α_ a' a b).hom ≫ a' ◁ (β_ b a).inv) ▷ a' ⊗≫ (a' ⊗ b) ◁ ev ⊗≫
        𝟙 _ := by
      simp only [BookPicture.turnLeft]; monoidal
    _ = 𝟙 _ ⊗≫ b ◁ cv ▷ a' ⊗≫ ((β_ b a').hom ▷ (a ⊗ a') ≫ (a' ⊗ b) ◁ ev) ⊗≫ 𝟙 _ := by
      rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ b ◁ (cv ▷ a' ≫ (α_ a' a a').hom ≫ a' ◁ ev) ⊗≫ (β_ b a').hom ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [z]; monoidal

omit [BraidedCategory C] [RightRigidCategory C] in
/-- Endomorphisms of the two legs that are not turned stay on their legs. -/
theorem turnLeft_inner {a a' b b₁ c c₁ d d' : C} (g : b₁ ⟶ b) (t : a ⊗ b ⟶ c ⊗ d) (g' : c ⟶ c₁)
    (cv : 𝟙_ C ⟶ a' ⊗ a) (ev : d ⊗ d' ⟶ 𝟙_ C) :
    BookPicture.turnLeft (a ◁ g ≫ t ≫ g' ▷ d) cv ev =
      g ▷ d' ≫ BookPicture.turnLeft t cv ev ≫ a' ◁ g' := by
  simp only [BookPicture.turnLeft]
  calc
    _ = 𝟙 _ ⊗≫ (cv ▷ (b₁ ⊗ d') ≫ (a' ⊗ a) ◁ g ▷ d') ⊗≫ a' ◁ t ▷ d' ⊗≫
        a' ◁ (g' ▷ (d ⊗ d') ≫ c₁ ◁ ev) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ g ▷ d' ⊗≫ cv ▷ (b ⊗ d') ⊗≫ a' ◁ t ▷ d' ⊗≫ (a' ⊗ c) ◁ ev ⊗≫ a' ◁ g' ⊗≫
        𝟙 _ := by
      rw [← whisker_exchange, ← whisker_exchange]; monoidal
    _ = _ := by monoidal

end FieldTheoryResults.Orbifold

end
