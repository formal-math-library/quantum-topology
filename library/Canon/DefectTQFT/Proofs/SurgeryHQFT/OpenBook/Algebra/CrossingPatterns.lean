/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.PagePicture
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.SaddlePatterns

/-!
# The coupons of a crossing as patterns of strands

In the neutral component every coupon of a crossing of a page is the coupon of its tetrahedron on
strands running up, with legs turned by cups and caps of the pivotal twist and crossed by its
braiding: the patterns that the front picture shows at the flips.

## Main definitions

* `DefectTQFT.BookPage.face₀`, `face₁`, `face₂`, `face₃`: the colours of the faces of a
  tetrahedron.
* `DefectTQFT.BookPage.positiveHom`, `negativeHom`: its coupons.

## Main results

* `DefectTQFT.BookPage.positiveRight_eq_turn`, `positiveLeft_eq_turn`, `negativeRight_eq_turn`,
  `negativeLeft_eq_turn`, `positiveHalf_eq_turns`, `negativeHalf_eq_turns`: the turned coupons.
* `DefectTQFT.BookPage.positiveSaddle_eq_cross`, `negativeSaddle_eq_cross`,
  `positiveSaddleTurned_eq_turns`, `negativeSaddleTurned_eq_turns`: the saddles.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open DefectTQFT.SurgeryHQFT (cupPair capPair cupPair_false capPair_false)
open TangleB.RibbonCat (signedObj)

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

variable {k : Type w} [Field k] {G : Type w'} [Group G]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)
  (T : Tetra G) (h : T.g02 = T.g01 * T.g12) (h' : T.g03 = T.g02 * T.g23 ∧ T.g13 = T.g12 * T.g23)


/-- The colour of the face opposite the corner `0`. -/
abbrev face₀ : (S.grading.component 1).FullSubcategory := fallColour S c h'.2
/-- The colour of the face opposite the corner `1`. -/
abbrev face₁ : (S.grading.component 1).FullSubcategory := fallColour S c h'.1
/-- The colour of the face opposite the corner `2`. -/
abbrev face₂ : (S.grading.component 1).FullSubcategory := fallColour S c (g03_eq h h')
/-- The colour of the face opposite the corner `3`. -/
abbrev face₃ : (S.grading.component 1).FullSubcategory := fallColour S c h

/-- The coupon of a positive tetrahedron in the neutral component. -/
abbrev positiveHom : (face₂ S c T h h') ⊗ (face₀ S c T h') ⟶ (face₁ S c T h') ⊗ (face₃ S c T h) :=
  ObjectProperty.homMk (positive S c T h)

/-- The coupon of a negative tetrahedron in the neutral component. -/
abbrev negativeHom : (face₁ S c T h') ⊗ (face₃ S c T h) ⟶ (face₂ S c T h h') ⊗ (face₀ S c T h') :=
  ObjectProperty.homMk (negative S c T h)

/-- The positive coupon turned at the right. -/
theorem positiveRight_eq_turn :
    letI := GModular.neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    let θ₁ := pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso pivotalIso_naturality
    (BookPicture.turnRight (positiveHom S c T h h') (cupPair θ₁ (face₀ S c T h') true)
        (capPair θ₁ (face₁ S c T h') true)).hom =
      positiveRight S c T h := by
  intro θ₁
  rfl

/-- The positive coupon turned at the left. -/
theorem positiveLeft_eq_turn :
    letI := GModular.neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    let θ₁ := pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso pivotalIso_naturality
    (BookPicture.turnLeft (positiveHom S c T h h') (cupPair θ₁ (face₂ S c T h h') false)
        (capPair θ₁ (face₃ S c T h) false)).hom =
      positiveLeft S c T h := by
  intro θ₁
  let _ := GModular.neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  rw [cupPair_false, capPair_false]
  rfl

/-- The negative coupon turned at the right. -/
theorem negativeRight_eq_turn :
    letI := GModular.neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    let θ₁ := pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso pivotalIso_naturality
    (BookPicture.turnRight (negativeHom S c T h h') (cupPair θ₁ (face₃ S c T h) true)
        (capPair θ₁ (face₂ S c T h h') true)).hom =
      negativeRight S c T h := by
  intro θ₁
  rfl

/-- The negative coupon turned at the left. -/
theorem negativeLeft_eq_turn :
    letI := GModular.neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    let θ₁ := pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso pivotalIso_naturality
    (BookPicture.turnLeft (negativeHom S c T h h') (cupPair θ₁ (face₁ S c T h') false)
        (capPair θ₁ (face₀ S c T h') false)).hom =
      negativeLeft S c T h := by
  intro θ₁
  let _ := GModular.neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  rw [cupPair_false, capPair_false]
  rfl

/-- The positive coupon turned half round. -/
theorem positiveHalf_eq_turns :
    letI := GModular.neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    let θ₁ := pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso pivotalIso_naturality
    (BookPicture.turnRight
        (BookPicture.turnRight (positiveHom S c T h h') (cupPair θ₁ (face₀ S c T h') true)
        (capPair θ₁ (face₁ S c T h') true))
      (cupPair θ₁ (face₂ S c T h h') true) (capPair θ₁ (face₃ S c T h) true)).hom =
      positiveHalf S c T h := by
  intro θ₁
  rfl

/-- The negative coupon turned half round. -/
theorem negativeHalf_eq_turns :
    letI := GModular.neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    let θ₁ := pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso pivotalIso_naturality
    (BookPicture.turnRight
        (BookPicture.turnRight (negativeHom S c T h h') (cupPair θ₁ (face₃ S c T h) true)
        (capPair θ₁ (face₂ S c T h h') true))
      (cupPair θ₁ (face₁ S c T h') true) (capPair θ₁ (face₀ S c T h') true)).hom =
      negativeHalf S c T h := by
  intro θ₁
  rfl

/-- The saddle of a positive coupon. -/
theorem positiveSaddle_eq_cross :
    letI := GModular.neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    let θ₁ := pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso pivotalIso_naturality
    (BookPicture.saddle (positiveHom S c T h h')
      (Autonomous.crossMap true (signedObj (face₃ S c T h, false))
          (signedObj (face₀ S c T h', true))) (cupPair θ₁ (face₀ S c T h') true)
      (capPair θ₁ (face₃ S c T h) false)).hom =
      positiveSaddle S c T h := by
  intro θ₁
  let _ := GModular.neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  rw [capPair_false]
  rfl

/-- The saddle of a negative coupon. -/
theorem negativeSaddle_eq_cross :
    letI := GModular.neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    let θ₁ := pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso pivotalIso_naturality
    (BookPicture.saddle (negativeHom S c T h h')
      (Autonomous.crossMap false (signedObj (face₀ S c T h', false))
          (signedObj (face₃ S c T h, true))) (cupPair θ₁ (face₃ S c T h) true)
      (capPair θ₁ (face₀ S c T h') false)).hom =
      negativeSaddle S c T h := by
  intro θ₁
  let _ := GModular.neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  rw [capPair_false]
  rfl

/-- The saddle of a positive coupon turned half round. -/
theorem positiveSaddleTurned_eq_turns :
    letI := GModular.neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    let θ₁ := pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso pivotalIso_naturality
    (BookPicture.turnLeft
        (Autonomous.crossMap true (signedObj (face₃ S c T h, false))
        (signedObj (face₀ S c T h', true)) ≫
      BookPicture.turnLeft (positiveHom S c T h h') (cupPair θ₁ (face₂ S c T h h') false)
        (capPair θ₁ (face₃ S c T h) false))
      (cupPair θ₁ (face₃ S c T h) true) (capPair θ₁ (face₁ S c T h') false)).hom =
      positiveSaddleTurned S c T h := by
  intro θ₁
  let _ := GModular.neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  exact congrArg (fun f => f.hom)
    (DefectTQFT.SurgeryHQFT.saddleTurned_pairs (U := (face₂ S c T h h')) (B := (face₀ S c T h'))
        (T := (face₁ S c T h')) (V := (face₃ S c T h)) true
      (positiveHom S c T h h')).symm

/-- The saddle of a negative coupon turned half round. -/
theorem negativeSaddleTurned_eq_turns :
    letI := GModular.neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    let θ₁ := pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso pivotalIso_naturality
    (BookPicture.turnRight
        (BookPicture.turnRight (negativeHom S c T h h') (cupPair θ₁ (face₃ S c T h) true)
        (capPair θ₁ (face₂ S c T h h') true) ≫
      Autonomous.crossMap false (signedObj (face₀ S c T h', true))
          (signedObj (face₃ S c T h, false)))
      (cupPair θ₁ (face₁ S c T h') true) (capPair θ₁ (face₃ S c T h) false)).hom =
      negativeSaddleTurned S c T h := by
  intro θ₁
  let _ := GModular.neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  exact congrArg (fun f => f.hom)
    (DefectTQFT.SurgeryHQFT.saddleTurned_pairs_back (T := (face₁ S c T h')) (V := (face₃ S c T h))
        (U := (face₂ S c T h h')) (B := (face₀ S c T h')) false
      (negativeHom S c T h h')).symm

end DefectTQFT.BookPage

end
