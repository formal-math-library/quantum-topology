/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookColourHalf
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookColourSaddles
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookCut

/-!
# Saddles turned half round that create a cut edge

The saddle of a coupon turned half round followed by the sweep of its two triangles, with the new
edge cut between them, is the sweep of the old triangles and the loop of the cut.  When the new
edge has an edge before it, the cut is moved past that edge.

## Main results

* `DefectTQFT.BookCells.cut_saddleTurned`, `cut_saddleTurnedNeg`: the positive and the negative
  saddle turned half round.
-/

open CategoryTheory MonoidalCategory Autonomous DefectTQFT.NeutralBraiding
open CategoryTheory.PivotalCategoryB (pivotalIso)

noncomputable section

universe v u

namespace DefectTQFT.BookCells

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] (N : NeutralBraiding C) (x01 x02 x03 x12 x13 x23 : C) {Q Q' : C}
  (h : N.mem (triangle (x02ᘁ : C) x01 x12)) (h' : N.mem ((triangle (x02ᘁ : C) x01 x12)ᘁ : C))
  (h1 : N.mem (𝟙_ C)) (hP : N.mem (((x12ᘁ : C) ⊗ (x01ᘁ : C)) ⊗ ((x02ᘁ : C)ᘁ : C)))

include h1 hP in
/-- **The saddle of a positive coupon turned half round, with colours and its new edge cut.** -/
theorem cut_saddleTurned [IsSpherical C] [Preadditive C] [MonoidalPreadditive C]
    (hnd : IsNonDegenerate C)
    (hV : N.mem (x12 ⊗ ((x02ᘁ : C) ⊗ x01))) (hB : N.mem (((x02ᘁ : C) ⊗ x01) ⊗ x12))
    (hW : N.mem (((x02ᘁ : C) ⊗ x01) ⊗ ((x12ᘁ : C)ᘁ : C))) (κ : x01 ⟶ Q ⊗ x01) :
    path [x02, (x12ᘁ : C), x13] ◁ BookPicture.saddleTurned
        (BookPicture.turnRight (BookPicture.turnRight
            (N.tetra (x03ᘁ : C) x01 x12 x23 (leftEv x13) (η_ x02 (x02ᘁ : C)) h)
            (η_ (triangle (x13ᘁ : C) x12 x23) ((triangle (x13ᘁ : C) x12 x23)ᘁ : C))
            (ε_ (triangle (x03ᘁ : C) x02 x23) ((triangle (x03ᘁ : C) x02 x23)ᘁ : C)))
          (η_ (triangle (x03ᘁ : C) x01 x13) ((triangle (x03ᘁ : C) x01 x13)ᘁ : C))
          (ε_ (triangle (x02ᘁ : C) x01 x12) ((triangle (x02ᘁ : C) x01 x12)ᘁ : C)))
        (N.β ((triangle (x02ᘁ : C) x01 x12)ᘁ : C) h' (triangle (x13ᘁ : C) x12 x23)).hom
        (η_ (triangle (x02ᘁ : C) x01 x12) ((triangle (x02ᘁ : C) x01 x12)ᘁ : C))
        (leftEv (triangle (x13ᘁ : C) x12 x23)) ≫
      pairCell (before N (shutEdge N x02 x01 x12 h) h [x13] ≫ cutEdge κ [x13])
        (behind [Q] (riseEdge x03 x01 x13)) =
    pairCell (behind [x02] (closeEdge x13 x12 x23)) (riseEdge x03 x02 x23) ≫
      insertFront (cutLoop κ) [x03] := by
  have H := saddleTurned_tetra_cut N (leftEv x01) (ε_ x01 (x01ᘁ : C)) (η_ x01 (x01ᘁ : C))
    (leftEv x02) (ε_ x02 (x02ᘁ : C)) (η_ x02 (x02ᘁ : C)) (η_ (x02ᘁ : C) ((x02ᘁ : C)ᘁ : C))
    (ε_ (x02ᘁ : C) ((x02ᘁ : C)ᘁ : C)) (leftEv x12) (ε_ x12 (x12ᘁ : C)) (η_ x12 (x12ᘁ : C))
    (leftEv x23) (ε_ x23 (x23ᘁ : C)) (η_ x23 (x23ᘁ : C))
    (ε_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C)) (η_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C)) (pivotalIso x03).inv
    (leftEv x13) (ε_ x13 (x13ᘁ : C)) (η_ x13 (x13ᘁ : C)) (η_ (x13ᘁ : C) ((x13ᘁ : C)ᘁ : C))
    (leftEv (x13ᘁ : C)) (pivotalIso x13).inv
    (edge_snake x01) (edge_snake (x02ᘁ : C)) (dual_snake x02) (edge_snake x12) (dual_snake x12)
    (dual_snake x23) (dual_snake (x03ᘁ : C)) (rise_name_snake x13) (dual_snake x13)
    (PivotalCategoryB.leftDualPairing_rightDual_evaluation x13).symm h1 h hP hB
    (turnIn_comp_turnOut_self N hnd x12 _ hV hB hW) κ (ω := cutLoop κ) rfl
  refine (sweep_rename H (x02 ◁ ((x12ᘁ : C) ◁ (ρ_ x13).hom))
    (whiskerLeftIso Q (whiskerLeftIso x01 (ρ_ x13))) (Q ◁ (ρ_ x03).inv)
    (𝟙 (triangle (x02ᘁ : C) x01 x12)) (triangleDualIso (x03ᘁ : C) x01 x13).hom
    (𝟙 (triangle (x13ᘁ : C) x12 x23) ⊗ₘ (triangleDualIso (x03ᘁ : C) x02 x23).hom)
    ?_ ?_ ?_).trans ?_
  · rw [coevaluation_colour, coevaluation_colour, coevaluation_colour, evaluation_colour,
      evaluation_colour, leftEv_colour]
    have e := BookPicture.turnRight_comp
      (N.tetra (x03ᘁ : C) x01 x12 x23 (leftEv x13) (η_ x02 (x02ᘁ : C)) h) (𝟙 _) (𝟙 _)
      (triangleDualIso (x13ᘁ : C) x12 x23).inv (triangleDualIso (x03ᘁ : C) x02 x23).hom
      (coevThreeRight (η_ (x13ᘁ : C) ((x13ᘁ : C)ᘁ : C)) (η_ x12 (x12ᘁ : C)) (η_ x23 (x23ᘁ : C)))
      (evThree (ε_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C)) (ε_ x02 (x02ᘁ : C)) (ε_ x23 (x23ᘁ : C)))
    simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Category.comp_id, tensorHom_id, id_tensorHom] at e
    rw [e, BookPicture.turnRight_comp]
    refine (congrArg (· ≫ _)
      (BookPicture.saddleTurned_comp _ _ _ _ _ (N.natural_left hP h' _ _) _ _)).trans ?_
    simp
  · rw [before_shutEdge N x02 x01 x12 x13 h]
    simp [cutEdge, tensorHom_def]
    monoidal
  · simp [tensorHom_def, behind_cons, leftCell, riseEdge]
    monoidal
  · rw [behind_closeEdge, riseEdge, ← tensorHom_id (x02 ◁ ((x12ᘁ : C) ◁ (ρ_ x13).hom)),
      ← whiskerLeftIso_hom x02 (ρ_ x23), pairCell_rename]
    simp only [pairCell, tensorHom_def, insertFront, path]
    monoidal

include h1 hP in
/-- **The saddle of a negative coupon turned half round, with colours and its new edge cut**, the
cut moved past `02`. -/
theorem cut_saddleTurnedNeg (κ : x23 ⟶ Q ⊗ x23) (mv : x02 ⊗ Q ⟶ Q' ⊗ x02) (ω : 𝟙_ C ⟶ Q')
    (hmv : (ρ_ x02).inv ≫ x02 ◁ cutLoop κ ≫ mv = (λ_ x02).inv ≫ ω ▷ x02) :
    path [x02, (x12ᘁ : C), x13] ◁ BookPicture.saddleTurned
        (BookPicture.turnRight (BookPicture.turnRight
            (N.tetraNeg (x03ᘁ : C) x01 x12 x23 (leftEv x02) (η_ x13 (x13ᘁ : C)) h)
            (η_ (triangle (x02ᘁ : C) x01 x12) ((triangle (x02ᘁ : C) x01 x12)ᘁ : C))
            (ε_ (triangle (x03ᘁ : C) x01 x13) ((triangle (x03ᘁ : C) x01 x13)ᘁ : C)))
          (η_ (triangle (x03ᘁ : C) x02 x23) ((triangle (x03ᘁ : C) x02 x23)ᘁ : C))
          (ε_ (triangle (x13ᘁ : C) x12 x23) ((triangle (x13ᘁ : C) x12 x23)ᘁ : C)))
        (N.β (triangle (x02ᘁ : C) x01 x12) h ((triangle (x13ᘁ : C) x12 x23)ᘁ : C)).inv
        (η_ (triangle (x13ᘁ : C) x12 x23) ((triangle (x13ᘁ : C) x12 x23)ᘁ : C))
        (leftEv (triangle (x02ᘁ : C) x01 x12)) ≫
      pairCell (behind [x02] (closeEdge x13 x12 x23) ≫ x02 ◁ cutEdge κ [] ≫
          (α_ x02 Q (path [x23])).inv ≫ mv ▷ path [x23] ≫ (α_ Q' x02 _).hom)
        (behind [Q'] (riseEdge x03 x02 x23)) =
    pairCell (before N (shutEdge N x02 x01 x12 h) h [x13]) (riseEdge x03 x01 x13) ≫
      insertFront ω [x03] := by
  have zQ02 : (𝟙 ((x02ᘁ : C) ⊗ x02) ⊗≫ ((x02ᘁ : C) ⊗ x02) ◁ η_ (x02ᘁ : C) ((x02ᘁ : C)ᘁ : C) ⊗≫
      (x02ᘁ : C) ◁ leftEv x02 ▷ ((x02ᘁ : C)ᘁ : C) ⊗≫ leftEv (x02ᘁ : C)) =
      ε_ x02 (x02ᘁ : C) :=
    rightDual_zigzag x02
  have zP13 : (𝟙 (x13 ⊗ (x13ᘁ : C)) ⊗≫ x13 ◁ η_ (x13ᘁ : C) ((x13ᘁ : C)ᘁ : C) ▷ (x13ᘁ : C) ⊗≫
      leftEv x13 ▷ (((x13ᘁ : C)ᘁ : C) ⊗ (x13ᘁ : C)) ⊗≫ ε_ (x13ᘁ : C) ((x13ᘁ : C)ᘁ : C)) =
      leftEv x13 :=
    leftEv_zigzag x13
  have H := saddleTurned_tetraNeg_cut N h1 (leftEv x01) (ε_ x01 (x01ᘁ : C)) (η_ x01 (x01ᘁ : C))
    (leftEv x02) (ε_ x02 (x02ᘁ : C)) (η_ x02 (x02ᘁ : C)) (η_ (x02ᘁ : C) ((x02ᘁ : C)ᘁ : C))
    (leftEv (x02ᘁ : C)) (leftEv x12) (ε_ x12 (x12ᘁ : C)) (η_ x12 (x12ᘁ : C))
    (leftEv x23) (ε_ x23 (x23ᘁ : C)) (η_ x23 (x23ᘁ : C)) (pivotalIso x03).inv
    (ε_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C)) (η_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C))
    (leftEv x13) (ε_ x13 (x13ᘁ : C)) (η_ x13 (x13ᘁ : C)) (η_ (x13ᘁ : C) ((x13ᘁ : C)ᘁ : C))
    (ε_ (x13ᘁ : C) ((x13ᘁ : C)ᘁ : C))
    (dual_snake x01) (dual_snake x02) zQ02 (dual_snake x12) (dual_snake x23)
    (dual_snake (x03ᘁ : C)) (dual_snake x13) zP13 h hP κ mv (ω := ω) hmv
  refine (sweep_rename H (x02 ◁ ((x12ᘁ : C) ◁ (ρ_ x13).hom))
    (whiskerLeftIso Q' (whiskerLeftIso x02 (ρ_ x23))) (Q' ◁ (ρ_ x03).inv)
    (𝟙 (triangle (x13ᘁ : C) x12 x23)) (triangleDualIso (x03ᘁ : C) x02 x23).hom
    (𝟙 (triangle (x02ᘁ : C) x01 x12) ⊗ₘ (triangleDualIso (x03ᘁ : C) x01 x13).hom)
    ?_ ?_ ?_).trans ?_
  · rw [coevaluation_colour, coevaluation_colour, coevaluation_colour, evaluation_colour,
      evaluation_colour, leftEv_colour]
    have e := BookPicture.turnRight_comp
      (N.tetraNeg (x03ᘁ : C) x01 x12 x23 (leftEv x02) (η_ x13 (x13ᘁ : C)) h) (𝟙 _) (𝟙 _)
      (triangleDualIso (x02ᘁ : C) x01 x12).inv (triangleDualIso (x03ᘁ : C) x01 x13).hom
      (coevThreeRight (η_ (x02ᘁ : C) ((x02ᘁ : C)ᘁ : C)) (η_ x01 (x01ᘁ : C)) (η_ x12 (x12ᘁ : C)))
      (evThree (ε_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C)) (ε_ x01 (x01ᘁ : C)) (ε_ x13 (x13ᘁ : C)))
    simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Category.comp_id, tensorHom_id, id_tensorHom] at e
    rw [e, BookPicture.turnRight_comp]
    refine (congrArg (· ≫ _)
      (BookPicture.saddleTurned_comp _ _ _ _ _ (N.β_inv_natural_right _ h _) _ _)).trans ?_
    simp
  · rw [behind_closeEdge]
    simp [cutEdge, tensorHom_def]
    monoidal
  · simp [tensorHom_def, behind_cons, leftCell, riseEdge]
    monoidal
  · rw [before_shutEdge N x02 x01 x12 x13 h, riseEdge,
      ← tensorHom_id (x02 ◁ ((x12ᘁ : C) ◁ (ρ_ x13).hom)),
      ← whiskerLeftIso_hom x01 (ρ_ x13), pairCell_rename]
    simp only [pairCell, tensorHom_def, insertFront, path]
    monoidal

end DefectTQFT.BookCells

end
