/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookColourHalf
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookCut

/-!
# Flips turned half round that create a cut edge

A coupon turned half round followed by the sweep of its two rising triangles, with the new edge
cut between them, is the sweep of the old triangles and the loop of the cut.  When the new edge
has an edge before it, the cut is moved past that edge.

## Main results

* `DefectTQFT.BookCells.cut_halfTurned`, `cut_halfTurnedNeg`: the positive and the negative
  coupon turned half round.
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
/-- **A negative coupon turned half round, with colours and its new edge cut.** -/
theorem cut_halfTurnedNeg (κ : x02 ⟶ Q ⊗ x02) :
    path [x01, x12, x23] ◁ BookPicture.turnRight
        (BookPicture.turnRight
          (N.tetraNeg (x03ᘁ : C) x01 x12 x23 (leftEv x02) (η_ x13 (x13ᘁ : C)) h)
          (η_ (triangle (x02ᘁ : C) x01 x12) ((triangle (x02ᘁ : C) x01 x12)ᘁ : C))
          (ε_ (triangle (x03ᘁ : C) x01 x13) ((triangle (x03ᘁ : C) x01 x13)ᘁ : C)))
        (η_ (triangle (x03ᘁ : C) x02 x23) ((triangle (x03ᘁ : C) x02 x23)ᘁ : C))
        (ε_ (triangle (x13ᘁ : C) x12 x23) ((triangle (x13ᘁ : C) x12 x23)ᘁ : C)) ≫
      pairCell (before N (riseEdge x02 x01 x12) h' [x23] ≫ cutEdge κ [x23])
        (behind [Q] (riseEdge x03 x02 x23)) =
    pairCell (behind [x01] (riseEdge x13 x12 x23)) (riseEdge x03 x01 x13) ≫
      insertFront (cutLoop κ) [x03] := by
  have H := halfTurned_tetraNeg_cut N (x23 := x23) (leftEv x01) (ε_ x01 (x01ᘁ : C))
    (η_ x01 (x01ᘁ : C)) (leftEv x02) (η_ x02 (x02ᘁ : C)) (η_ (x02ᘁ : C) ((x02ᘁ : C)ᘁ : C))
    (pivotalIso x02).inv (ε_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C)) (η_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C))
    (pivotalIso x03).inv (leftEv x12) (ε_ x12 (x12ᘁ : C)) (η_ x12 (x12ᘁ : C)) (leftEv x13)
    (ε_ x13 (x13ᘁ : C)) (η_ x13 (x13ᘁ : C)) (ε_ (x13ᘁ : C) ((x13ᘁ : C)ᘁ : C))
    (pivotalIso x13).inv (leftEv x23) (ε_ x23 (x23ᘁ : C)) (η_ x23 (x23ᘁ : C))
    (dual_snake x01) (rise_name_snake x02) (dual_snake (x03ᘁ : C)) (dual_snake x12)
    (dual_snake x13) (name_leftEv _) (dual_snake x23) h1 κ (ω := cutLoop κ) rfl h hP
  refine (sweep_rename H (x01 ◁ (x12 ◁ (ρ_ x23).hom) ≫ (α_ x01 x12 x23).inv)
    (whiskerLeftIso Q (whiskerLeftIso x02 (ρ_ x23))) (Q ◁ (ρ_ x03).inv)
    (triangleDualIso (x02ᘁ : C) x01 x12).hom (triangleDualIso (x03ᘁ : C) x02 x23).hom
    ((triangleDualIso (x13ᘁ : C) x12 x23).hom ⊗ₘ (triangleDualIso (x03ᘁ : C) x01 x13).hom)
    ?_ ?_ ?_).trans ?_
  · rw [coevaluation_colour, coevaluation_colour, evaluation_colour, evaluation_colour]
    have e := BookPicture.turnRight_comp
      (N.tetraNeg (x03ᘁ : C) x01 x12 x23 (leftEv x02) (η_ x13 (x13ᘁ : C)) h) (𝟙 _) (𝟙 _)
      (triangleDualIso (x02ᘁ : C) x01 x12).inv (triangleDualIso (x03ᘁ : C) x01 x13).hom
      (coevThreeRight (η_ (x02ᘁ : C) ((x02ᘁ : C)ᘁ : C)) (η_ x01 (x01ᘁ : C)) (η_ x12 (x12ᘁ : C)))
      (evThree (ε_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C)) (ε_ x01 (x01ᘁ : C)) (ε_ x13 (x13ᘁ : C)))
    simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Category.comp_id, tensorHom_id, id_tensorHom] at e
    rw [e, BookPicture.turnRight_comp]
    simp
  · rw [before_riseEdge N x02 x01 x12 x23 h' hP]
    simp [tensorHom_def, cutEdge, threeLeft, threeRight]
    monoidal
  · simp [tensorHom_def, behind_cons, leftCell, riseEdge]
    monoidal
  · rw [behind_riseEdge, riseEdge, ← whiskerLeftIso_inv x01 (ρ_ x13),
      ← whiskerLeftIso_hom x01 (ρ_ x13), pairCell_rename]
    simp only [pairCell, tensorHom_def, leftCell, insertFront, threeRight, path,
      whiskerLeftIso_hom]
    monoidal

include h1 hP in
/-- **A positive coupon turned half round, with colours and its new edge cut**, the cut moved
past `01`. -/
theorem cut_halfTurned (κ : x13 ⟶ Q ⊗ x13) (mv : x01 ⊗ Q ⟶ Q' ⊗ x01) (ω : 𝟙_ C ⟶ Q')
    (hmv : (ρ_ x01).inv ≫ x01 ◁ cutLoop κ ≫ mv = (λ_ x01).inv ≫ ω ▷ x01) :
    path [x01, x12, x23] ◁ BookPicture.turnRight
        (BookPicture.turnRight
          (N.tetra (x03ᘁ : C) x01 x12 x23 (leftEv x13) (η_ x02 (x02ᘁ : C)) h)
          (η_ (triangle (x13ᘁ : C) x12 x23) ((triangle (x13ᘁ : C) x12 x23)ᘁ : C))
          (ε_ (triangle (x03ᘁ : C) x02 x23) ((triangle (x03ᘁ : C) x02 x23)ᘁ : C)))
        (η_ (triangle (x03ᘁ : C) x01 x13) ((triangle (x03ᘁ : C) x01 x13)ᘁ : C))
        (ε_ (triangle (x02ᘁ : C) x01 x12) ((triangle (x02ᘁ : C) x01 x12)ᘁ : C)) ≫
      pairCell (behind [x01] (riseEdge x13 x12 x23) ≫ x01 ◁ cutEdge κ [] ≫
          (α_ x01 Q (path [x13])).inv ≫ mv ▷ path [x13] ≫ (α_ Q' x01 _).hom)
        (behind [Q'] (riseEdge x03 x01 x13)) =
    pairCell (before N (riseEdge x02 x01 x12) h' [x23]) (riseEdge x03 x02 x23) ≫
      insertFront ω [x03] := by
  have H := halfTurned_tetra_cut N (x23 := x23) (leftEv x01) (ε_ x01 (x01ᘁ : C))
    (η_ x01 (x01ᘁ : C)) (leftEv x02) (ε_ x02 (x02ᘁ : C)) (η_ x02 (x02ᘁ : C))
    (ε_ (x02ᘁ : C) ((x02ᘁ : C)ᘁ : C)) (pivotalIso x02).inv
    (ε_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C)) (η_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C))
    (pivotalIso x03).inv (leftEv x12) (ε_ x12 (x12ᘁ : C)) (η_ x12 (x12ᘁ : C)) (leftEv x13)
    (η_ x13 (x13ᘁ : C)) (η_ (x13ᘁ : C) ((x13ᘁ : C)ᘁ : C))
    (pivotalIso x13).inv (leftEv x23) (ε_ x23 (x23ᘁ : C)) (η_ x23 (x23ᘁ : C))
    (dual_snake x01) (dual_snake x02) (name_leftEv _) (dual_snake (x03ᘁ : C))
    (dual_snake x12) (rise_name_snake x13) (dual_snake x23) h1 κ mv (ω := ω) hmv h hP
  refine (sweep_rename H (x01 ◁ (x12 ◁ (ρ_ x23).hom))
    (whiskerLeftIso Q' (whiskerLeftIso x01 (ρ_ x13))) (Q' ◁ (ρ_ x03).inv)
    (triangleDualIso (x13ᘁ : C) x12 x23).hom (triangleDualIso (x03ᘁ : C) x01 x13).hom
    ((triangleDualIso (x02ᘁ : C) x01 x12).hom ⊗ₘ (triangleDualIso (x03ᘁ : C) x02 x23).hom)
    ?_ ?_ ?_).trans ?_
  · rw [coevaluation_colour, coevaluation_colour, evaluation_colour, evaluation_colour]
    have e := BookPicture.turnRight_comp
      (N.tetra (x03ᘁ : C) x01 x12 x23 (leftEv x13) (η_ x02 (x02ᘁ : C)) h) (𝟙 _) (𝟙 _)
      (triangleDualIso (x13ᘁ : C) x12 x23).inv (triangleDualIso (x03ᘁ : C) x02 x23).hom
      (coevThreeRight (η_ (x13ᘁ : C) ((x13ᘁ : C)ᘁ : C)) (η_ x12 (x12ᘁ : C)) (η_ x23 (x23ᘁ : C)))
      (evThree (ε_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C)) (ε_ x02 (x02ᘁ : C)) (ε_ x23 (x23ᘁ : C)))
    simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Category.comp_id, tensorHom_id, id_tensorHom] at e
    rw [e, BookPicture.turnRight_comp]
    simp
  · rw [behind_riseEdge]
    simp [tensorHom_def, cutEdge, threeRight]
    monoidal
  · simp [tensorHom_def, behind_cons, leftCell, riseEdge]
    monoidal
  · rw [before_riseEdge N x02 x01 x12 x23 h' hP, riseEdge,
      ← whiskerLeftIso_inv x02 (ρ_ x23), ← whiskerLeftIso_hom x02 (ρ_ x23), pairCell_rename]
    simp only [pairCell, tensorHom_def, insertFront, threeLeft, threeRight, path,
      Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
    monoidal

end DefectTQFT.BookCells

end
