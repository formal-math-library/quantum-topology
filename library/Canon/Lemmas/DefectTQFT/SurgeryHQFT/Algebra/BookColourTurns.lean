/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookColourSaddles
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.FlipTurnLeft
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.FlipTurnMiddle
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.FlipTurnRight

/-!
# The turned flips with colours

A coupon with one leg turned round by the pairings of the colours carries the cells of two
triangles of a quadrilateral, one of them reversed, to the other two, times a loop.

## Main results

* `DefectTQFT.BookCells.colour_turnRight`, `colour_turnLeftNeg`, `colour_turnRightNeg`,
  `colour_turnLeft`: the four turned flips.
-/

open CategoryTheory MonoidalCategory DefectTQFT.NeutralBraiding Autonomous
open CategoryTheory.PivotalCategoryB (leftDualPairing pivotalIso)

noncomputable section

universe w v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Morphisms on the outer legs of a coupon turned to the left may be applied after turning. -/
theorem BookPicture.turnLeft_comp {a a₁ a₂ b c d d₁ d₂ : C} (t : a ⊗ b ⟶ c ⊗ d) (φa : a₁ ⟶ a₂)
    (φd : d₂ ⟶ d₁) (cv : 𝟙_ C ⟶ a₁ ⊗ a) (ev : d ⊗ d₁ ⟶ 𝟙_ C) :
    turnLeft t (cv ≫ φa ▷ a) (d ◁ φd ≫ ev) = b ◁ φd ≫ turnLeft t cv ev ≫ φa ▷ c := by
  let G : a ⊗ (b ⊗ d₂) ⟶ c := 𝟙 _ ⊗≫ t ▷ d₂ ⊗≫ c ◁ d ◁ φd ⊗≫ c ◁ ev ⊗≫ 𝟙 c
  calc _ = 𝟙 _ ⊗≫ cv ▷ (b ⊗ d₂) ⊗≫ (φa ▷ (a ⊗ (b ⊗ d₂)) ≫ a₂ ◁ G) ⊗≫ 𝟙 _ := by
        simp only [turnLeft, G]; monoidal
    _ = 𝟙 _ ⊗≫ cv ▷ (b ⊗ d₂) ⊗≫ a₁ ◁ ((t ▷ d₂ ≫ (c ⊗ d) ◁ φd) ⊗≫ c ◁ ev ⊗≫ 𝟙 c) ⊗≫
          φa ▷ c := by
        rw [← whisker_exchange]; simp only [G]; monoidal
    _ = 𝟙 _ ⊗≫ (cv ▷ (b ⊗ d₂) ≫ (a₁ ⊗ a) ◁ (b ◁ φd)) ⊗≫
          a₁ ◁ (t ▷ d₁ ⊗≫ c ◁ ev ⊗≫ 𝟙 c) ⊗≫ φa ▷ c := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [turnLeft]; monoidal

namespace BookCells

variable (N : NeutralBraiding C)

/-- The edges of a path of length three, bracketed to the right. -/
def threeRight (a b c : C) : path [a, b, c] ≅ a ⊗ (b ⊗ c) :=
  whiskerLeftIso a (whiskerLeftIso b (ρ_ c))

/-- The edges of a path of length three, bracketed to the left. -/
def threeLeft (a b c : C) : path [a, b, c] ≅ (a ⊗ b) ⊗ c :=
  threeRight a b c ≪≫ (α_ a b c).symm

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- A fall before an edge, with the pairings of the edges. -/
theorem before_fallEdge (e a b c : C) (h : N.mem (triangle (eᘁ : C) a b)) :
    before N (fallEdge e a b) h [c] =
      (e ◁ (ρ_ c).hom) ▷ triangle (eᘁ : C) a b ≫
        (rightCell N (fallCell (leftEv e) (a ⊗ b)) h c ≫ (α_ a b c).hom) ≫
        (threeRight a b c).inv := by
  simp only [before, fallEdge, rightCell, path, threeRight, List.cons_append, List.nil_append,
    appIso_cons_hom, appIso_cons_inv, appIso_nil_hom, appIso_nil_inv, β_inv_tensor_right,
    β_inv_unit, whiskerLeftIso_inv]
  monoidal

/-- A rise before an edge, with the pairings of the edges. -/
theorem before_riseEdge (e a b c : C) (h' : N.mem ((triangle (eᘁ : C) a b)ᘁ : C))
    (hP : N.mem (((bᘁ : C) ⊗ (aᘁ : C)) ⊗ ((eᘁ : C)ᘁ : C))) :
    before N (riseEdge e a b) h' [c] =
      ((threeLeft a b c).hom ⊗ₘ (triangleDualIso (eᘁ : C) a b).hom) ≫
        rightCell N (riseCell (leftEv a) (leftEv b) (pivotalIso e).inv) hP c ≫
        e ◁ (ρ_ c).inv := by
  let T' : C := (triangle (eᘁ : C) a b)ᘁ
  let ψ := (triangleDualIso (eᘁ : C) a b).hom
  let R := riseCell (leftEv a) (leftEv b) (pivotalIso e).inv
  calc _ = (threeLeft a b c).hom ▷ T' ≫ rightCell N ((a ⊗ b) ◁ ψ ≫ R) h' c ≫
        e ◁ (ρ_ c).inv := by
        simp only [before, riseEdge, rightCell, path, threeLeft, threeRight, List.cons_append,
          List.nil_append, appIso_cons_hom, appIso_cons_inv, appIso_nil_hom, appIso_nil_inv,
          β_inv_tensor_right, β_inv_unit, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
          T', ψ, R]
        monoidal
    _ = _ := by
        rw [rightCell_comp N ψ R h' hP, tensorHom_def]
        simp only [Category.assoc, ψ, R, T']

/-- A fall behind an edge, with the pairings of the edges. -/
theorem behind_fallEdge (q e a b : C) :
    behind [q] (fallEdge e a b) =
      (q ◁ (ρ_ e).hom) ▷ triangle (eᘁ : C) a b ≫
        (leftCell (fallCell (leftEv e) (a ⊗ b)) q ≫ (α_ q a b).inv) ≫
        (threeLeft q a b).inv := by
  change (leftCell (fallEdge e a b) q :
    (q ⊗ path [e]) ⊗ triangle (eᘁ : C) a b ⟶ q ⊗ path [a, b]) = _
  simp only [leftCell, fallEdge, path, threeLeft, threeRight, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_inv]
  monoidal

/-- A rise behind an edge, with the pairings of the edges. -/
theorem behind_riseEdge (q e a b : C) :
    behind [q] (riseEdge e a b) =
      ((threeRight q a b).hom ⊗ₘ (triangleDualIso (eᘁ : C) a b).hom) ≫
        leftCell (riseCell (leftEv a) (leftEv b) (pivotalIso e).inv) q ≫ q ◁ (ρ_ e).inv := by
  change (leftCell (riseEdge e a b) q :
    (q ⊗ path [a, b]) ⊗ ((triangle (eᘁ : C) a b)ᘁ : C) ⟶ q ⊗ path [e]) = _
  simp only [leftCell, riseEdge, path, threeRight, whiskerLeftIso_hom]
  monoidal

/-- The left-duality evaluation with the name of the long edge is the evaluation of its dual. -/
theorem name_leftEv (x : C) :
    (pivotalIso x).inv ▷ (xᘁ : C) ≫ leftEv x = ε_ (xᘁ : C) ((xᘁ : C)ᘁ : C) := by
  refine (congrArg ((pivotalIso x).inv ▷ (xᘁ : C) ≫ ·)
    (PivotalCategoryB.leftDualPairing_evaluation x)).trans ?_
  simp

/-- The loop of an edge through the name of a long edge is its loop. -/
theorem coevLeft_loop (x : C) :
    @ExactPairing.coevaluation C _ _ ((xᘁ : C)ᘁ : C) (xᘁ : C) (leftDualPairing (xᘁ : C)) ≫
        (pivotalIso x).inv ▷ (xᘁ : C) ≫ leftEv x = η_ x (xᘁ : C) ≫ leftEv x := by
  rw [PivotalCategoryB.leftDualPairing_rightDual_coevaluation]; simp

/-- An edge turned round by the left-duality pairings is straight. -/
theorem leftEv_snake (x : C) :
    (𝟙 x ⊗≫ x ◁ @ExactPairing.coevaluation C _ _ (xᘁ : C) x (leftDualPairing x) ⊗≫
      leftEv x ▷ x ⊗≫ 𝟙 x) = 𝟙 x := by
  let p := leftDualPairing x
  calc _ = 𝟙 _ ⊗≫ (x ◁ @ExactPairing.coevaluation C _ _ (xᘁ : C) x p ⊗≫
        @ExactPairing.evaluation C _ _ (xᘁ : C) x p ▷ x) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [@ExactPairing.coevaluation_evaluation'' C _ _ _ _ p]; monoidal

/-- The left-duality coevaluation of the colour of a triangle. -/
theorem coevLeft_colour (e a b : C) :
    @ExactPairing.coevaluation C _ _ ((triangle (eᘁ : C) a b)ᘁ : C) (triangle (eᘁ : C) a b)
        (leftDualPairing (triangle (eᘁ : C) a b)) =
      coevThree
          (@ExactPairing.coevaluation C _ _ ((eᘁ : C)ᘁ : C) (eᘁ : C) (leftDualPairing (eᘁ : C)))
          (@ExactPairing.coevaluation C _ _ (aᘁ : C) a (leftDualPairing a))
          (@ExactPairing.coevaluation C _ _ (bᘁ : C) b (leftDualPairing b)) ≫
        (triangleDualIso (eᘁ : C) a b).inv ▷ triangle (eᘁ : C) a b :=
  leftDualPairing_coevaluation_triangle _ a b

variable (x01 x02 x03 x12 x13 x23 : C)
  {k : Type w} [Semiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {d : k}
  (h : N.mem (triangle (x02ᘁ : C) x01 x12)) (h' : N.mem ((triangle (x02ᘁ : C) x01 x12)ᘁ : C))
  (h1 : N.mem (𝟙_ C)) (hP : N.mem (((x12ᘁ : C) ⊗ (x01ᘁ : C)) ⊗ ((x02ᘁ : C)ᘁ : C)))

/-- **A positive coupon with colours, its right leg turned round**: it carries the fall of `012`
and the rise of `123` to the rise of `023` and the fall of `013`, times the loop of `12`. -/
theorem colour_turnRight (hd : η_ x12 (x12ᘁ : C) ≫ leftEv x12 = d • 𝟙 (𝟙_ C)) :
    path [x02, x23] ◁ BookPicture.turnRight
        (N.tetra (x03ᘁ : C) x01 x12 x23 (leftEv x13) (η_ x02 (x02ᘁ : C)) h)
        (η_ (triangle (x13ᘁ : C) x12 x23) ((triangle (x13ᘁ : C) x12 x23)ᘁ : C))
        (ε_ (triangle (x03ᘁ : C) x02 x23) ((triangle (x03ᘁ : C) x02 x23)ᘁ : C)) ≫
      pairCell (before N (fallEdge x02 x01 x12) h [x23]) (behind [x01] (riseEdge x13 x12 x23)) =
    d • pairCell (riseEdge x03 x02 x23) (fallEdge x03 x01 x13) := by
  refine flip_transfer
    (turnRight_tetra N (leftEv x02) (ε_ x02 (x02ᘁ : C)) (η_ x02 (x02ᘁ : C)) (leftEv x12)
      (η_ x12 (x12ᘁ : C)) (leftEv x23) (ε_ x23 (x23ᘁ : C)) (η_ x23 (x23ᘁ : C)) (leftEv x03)
      (ε_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C)) (pivotalIso x03).inv (leftEv x13)
      (η_ (x13ᘁ : C) ((x13ᘁ : C)ᘁ : C)) (pivotalIso x13).inv (dual_snake x02) (dual_snake x23)
      (rise_name_snake x13) (name_leftEv x03) hd h)
    (x02 ◁ (ρ_ x23).hom) (threeRight x01 x12 x23) (ρ_ x03) (x01 ◁ (ρ_ x13).inv)
    (Iso.refl _) (triangleDualIso (x13ᘁ : C) x12 x23)
    (triangleDualIso (x03ᘁ : C) x02 x23) (Iso.refl _) ?_
    (by rw [Iso.refl_hom, tensorHom_id]; exact before_fallEdge N x02 x01 x12 x23 h)
    (behind_riseEdge x01 x13 x12 x23) rfl (by rw [Iso.refl_hom, tensorHom_id]; rfl)
  simp only [Iso.refl_hom, Iso.refl_inv, id_tensorHom, tensorHom_id]
  rw [coevaluation_colour, evaluation_colour]
  have e := BookPicture.turnRight_comp
    (N.tetra (x03ᘁ : C) x01 x12 x23 (leftEv x13) (η_ x02 (x02ᘁ : C)) h) (𝟙 _) (𝟙 _)
    (triangleDualIso (x13ᘁ : C) x12 x23).inv (triangleDualIso (x03ᘁ : C) x02 x23).hom
    (coevThreeRight (η_ (x13ᘁ : C) ((x13ᘁ : C)ᘁ : C)) (η_ x12 (x12ᘁ : C)) (η_ x23 (x23ᘁ : C)))
    (evThree (ε_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C)) (ε_ x02 (x02ᘁ : C)) (ε_ x23 (x23ᘁ : C)))
  simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Category.comp_id, tensorHom_id, id_tensorHom] at e
  exact e

/-- **A negative coupon with colours, its left leg turned round**: it carries the rise of `023`
and the fall of `013` to the fall of `012` and the rise of `123`, times the loop of `03`. -/
theorem colour_turnLeftNeg (hd : η_ x03 (x03ᘁ : C) ≫ leftEv x03 = d • 𝟙 (𝟙_ C)) :
    path [x02, x23] ◁ BookPicture.turnLeft
        (N.tetraNeg (x03ᘁ : C) x01 x12 x23 (leftEv x02) (η_ x13 (x13ᘁ : C)) h)
        (@ExactPairing.coevaluation C _ _ ((triangle (x03ᘁ : C) x02 x23)ᘁ : C)
          (triangle (x03ᘁ : C) x02 x23) (leftDualPairing (triangle (x03ᘁ : C) x02 x23)))
        (leftEv (triangle (x13ᘁ : C) x12 x23)) ≫
      pairCell (riseEdge x03 x02 x23) (fallEdge x03 x01 x13) =
    d • pairCell (before N (fallEdge x02 x01 x12) h [x23])
      (behind [x01] (riseEdge x13 x12 x23)) := by
  refine flip_transfer
    (turnLeft_tetraNeg N (leftEv x02)
      (@ExactPairing.coevaluation C _ _ (x02ᘁ : C) x02 (leftDualPairing x02)) (leftEv x12)
      (leftEv x23) (@ExactPairing.coevaluation C _ _ (x23ᘁ : C) x23 (leftDualPairing x23))
      (leftEv x03) (pivotalIso x03).inv
      (@ExactPairing.coevaluation C _ _ ((x03ᘁ : C)ᘁ : C) (x03ᘁ : C) (leftDualPairing (x03ᘁ : C)))
      (η_ x13 (x13ᘁ : C)) (leftEv (x13ᘁ : C)) (pivotalIso x13).inv (leftEv_snake x02)
      (leftEv_snake x23) (coevaluation_name_snake x13) h
      ((coevLeft_loop x03).trans hd))
    (x02 ◁ (ρ_ x23).hom) (ρ_ x03) (threeRight x01 x12 x23) (x01 ◁ (ρ_ x13).inv)
    (triangleDualIso (x03ᘁ : C) x02 x23) (Iso.refl _)
    (Iso.refl _) (triangleDualIso (x13ᘁ : C) x12 x23) ?_
    rfl (by rw [Iso.refl_hom, tensorHom_id]; rfl)
    (by rw [Iso.refl_hom, tensorHom_id]; exact before_fallEdge N x02 x01 x12 x23 h)
    (behind_riseEdge x01 x13 x12 x23)
  simp only [Iso.refl_hom, Iso.refl_inv, id_tensorHom, tensorHom_id]
  rw [coevLeft_colour, leftEv_colour]
  exact BookPicture.turnLeft_comp _ _ _ _ _

include h1 hP in
/-- **A negative coupon with colours, its right leg turned round**: it carries the fall of `123`
and the rise of `012` to the rise of `013` and the fall of `023`, times the loop of `12`. -/
theorem colour_turnRightNeg (hd : η_ x12 (x12ᘁ : C) ≫ leftEv x12 = d • 𝟙 (𝟙_ C)) :
    path [x01, x13] ◁ BookPicture.turnRight
        (N.tetraNeg (x03ᘁ : C) x01 x12 x23 (leftEv x02) (η_ x13 (x13ᘁ : C)) h)
        (η_ (triangle (x02ᘁ : C) x01 x12) ((triangle (x02ᘁ : C) x01 x12)ᘁ : C))
        (ε_ (triangle (x03ᘁ : C) x01 x13) ((triangle (x03ᘁ : C) x01 x13)ᘁ : C)) ≫
      pairCell (behind [x01] (fallEdge x13 x12 x23)) (before N (riseEdge x02 x01 x12) h' [x23]) =
    d • pairCell (riseEdge x03 x01 x13) (fallEdge x03 x02 x23) := by
  refine flip_transfer
    (turnRight_tetraNeg N (leftEv x01) (ε_ x01 (x01ᘁ : C)) (η_ x01 (x01ᘁ : C)) (leftEv x02)
      (η_ (x02ᘁ : C) ((x02ᘁ : C)ᘁ : C)) (pivotalIso x02).inv (leftEv x12) (η_ x12 (x12ᘁ : C))
      (leftEv x03) (ε_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C)) (pivotalIso x03).inv (leftEv x13)
      (ε_ x13 (x13ᘁ : C)) (η_ x13 (x13ᘁ : C)) (dual_snake x01) (rise_name_snake x02)
      (dual_snake x13) (name_leftEv x03) h1 hd h hP)
    (x01 ◁ (ρ_ x13).hom) (threeLeft x01 x12 x23) (ρ_ x03) (x02 ◁ (ρ_ x23).inv)
    (Iso.refl _) (triangleDualIso (x02ᘁ : C) x01 x12)
    (triangleDualIso (x03ᘁ : C) x01 x13) (Iso.refl _) ?_
    (by rw [Iso.refl_hom, tensorHom_id]; exact behind_fallEdge x01 x13 x12 x23)
    (before_riseEdge N x02 x01 x12 x23 h' hP) rfl (by rw [Iso.refl_hom, tensorHom_id]; rfl)
  simp only [Iso.refl_hom, Iso.refl_inv, id_tensorHom, tensorHom_id]
  rw [coevaluation_colour, evaluation_colour]
  have e := BookPicture.turnRight_comp
    (N.tetraNeg (x03ᘁ : C) x01 x12 x23 (leftEv x02) (η_ x13 (x13ᘁ : C)) h) (𝟙 _) (𝟙 _)
    (triangleDualIso (x02ᘁ : C) x01 x12).inv (triangleDualIso (x03ᘁ : C) x01 x13).hom
    (coevThreeRight (η_ (x02ᘁ : C) ((x02ᘁ : C)ᘁ : C)) (η_ x01 (x01ᘁ : C)) (η_ x12 (x12ᘁ : C)))
    (evThree (ε_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C)) (ε_ x01 (x01ᘁ : C)) (ε_ x13 (x13ᘁ : C)))
  simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Category.comp_id, tensorHom_id, id_tensorHom] at e
  exact e

include h1 hP in
/-- **A positive coupon with colours, its left leg turned round**: it carries the rise of `013`
and the fall of `023` to the fall of `123` and the rise of `012`, times the loop of `03`. -/
theorem colour_turnLeft (hd : η_ x03 (x03ᘁ : C) ≫ leftEv x03 = d • 𝟙 (𝟙_ C)) :
    path [x01, x13] ◁ BookPicture.turnLeft
        (N.tetra (x03ᘁ : C) x01 x12 x23 (leftEv x13) (η_ x02 (x02ᘁ : C)) h)
        (@ExactPairing.coevaluation C _ _ ((triangle (x03ᘁ : C) x01 x13)ᘁ : C)
          (triangle (x03ᘁ : C) x01 x13) (leftDualPairing (triangle (x03ᘁ : C) x01 x13)))
        (leftEv (triangle (x02ᘁ : C) x01 x12)) ≫
      pairCell (riseEdge x03 x01 x13) (fallEdge x03 x02 x23) =
    d • pairCell (behind [x01] (fallEdge x13 x12 x23))
      (before N (riseEdge x02 x01 x12) h' [x23]) := by
  refine flip_transfer
    (turnLeft_tetra N (leftEv x01)
      (@ExactPairing.coevaluation C _ _ (x01ᘁ : C) x01 (leftDualPairing x01))
      (η_ x02 (x02ᘁ : C)) (leftEv (x02ᘁ : C)) (pivotalIso x02).inv (leftEv x12) (leftEv x03)
      (@ExactPairing.coevaluation C _ _ ((x03ᘁ : C)ᘁ : C) (x03ᘁ : C) (leftDualPairing (x03ᘁ : C)))
      (pivotalIso x03).inv (leftEv x13)
      (@ExactPairing.coevaluation C _ _ (x13ᘁ : C) x13 (leftDualPairing x13))
      (leftEv_snake x01) (coevaluation_name_snake x02) (cvLeft_snake x13) h1
      ((coevLeft_loop x03).trans hd) h hP)
    (x01 ◁ (ρ_ x13).hom) (ρ_ x03) (threeLeft x01 x12 x23) (x02 ◁ (ρ_ x23).inv)
    (triangleDualIso (x03ᘁ : C) x01 x13) (Iso.refl _)
    (Iso.refl _) (triangleDualIso (x02ᘁ : C) x01 x12) ?_
    rfl (by rw [Iso.refl_hom, tensorHom_id]; rfl)
    (by rw [Iso.refl_hom, tensorHom_id]; exact behind_fallEdge x01 x13 x12 x23)
    (before_riseEdge N x02 x01 x12 x23 h' hP)
  simp only [Iso.refl_hom, Iso.refl_inv, id_tensorHom, tensorHom_id]
  rw [coevLeft_colour, leftEv_colour]
  exact BookPicture.turnLeft_comp _ _ _ _ _

end BookCells

end DefectTQFT

end
