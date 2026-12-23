/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookColourHalf
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookCut

/-!
# Saddles that create a cut edge

The saddle of a coupon creates an edge between the fall of a triangle and the cell after it.
With a cut on that edge the sweep is the one before the saddle and the loop of the cut; a cut that
splits nothing off gives back `colour_saddle` and `colour_saddleNeg`.

## Main results

* `DefectTQFT.BookCells.cut_saddle`: the positive coupon.
* `DefectTQFT.BookCells.cut_saddleNeg`: the negative coupon, in a spherical category with
  non-degenerate traces.
-/

open CategoryTheory MonoidalCategory DefectTQFT.NeutralBraiding Autonomous
open CategoryTheory.PivotalCategoryB (leftDualPairing pivotalIso)

noncomputable section

universe v u

namespace DefectTQFT.BookCells

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] (N : NeutralBraiding C) (x01 x02 x03 x12 x13 x23 : C) {Q : C}
  (h : N.mem (triangle (x02ᘁ : C) x01 x12)) (h' : N.mem ((triangle (x02ᘁ : C) x01 x12)ᘁ : C))
  (h1 : N.mem (𝟙_ C)) (hP : N.mem (((x12ᘁ : C) ⊗ (x01ᘁ : C)) ⊗ ((x02ᘁ : C)ᘁ : C)))

include h1 hP in
/-- **The saddle of a positive coupon with colours and its new edge `23` cut.** -/
theorem cut_saddle (κ : x23 ⟶ Q ⊗ x23) :
    path [x03] ◁ BookPicture.saddle
        (N.tetra (x03ᘁ : C) x01 x12 x23 (leftEv x13) (η_ x02 (x02ᘁ : C)) h)
        (N.β ((triangle (x02ᘁ : C) x01 x12)ᘁ : C) h' (triangle (x13ᘁ : C) x12 x23)).hom
        (η_ (triangle (x13ᘁ : C) x12 x23) ((triangle (x13ᘁ : C) x12 x23)ᘁ : C))
        (leftEv (triangle (x02ᘁ : C) x01 x12)) ≫
      pairCell (fallEdge x03 x02 x23 ≫ x02 ◁ cutEdge κ [])
        (behind [x02, Q] (bendEdge x13 x12 x23)) =
    pairCell (fallEdge x03 x01 x13) (before N (openEdge N x02 x01 x12 h') h' [x13]) ≫
      x02 ◁ insertFront (cutLoop κ) [(x12ᘁ : C), x13] := by
  have H := saddle_tetra_cut N (leftEv x01) (leftEv x12) (η_ x12 (x12ᘁ : C))
    (@ExactPairing.coevaluation C _ _ (x12ᘁ : C) x12 (leftDualPairing x12)) (leftEv x23)
    (η_ x23 (x23ᘁ : C)) (leftEv x03) (η_ x02 (x02ᘁ : C)) (leftEv (x02ᘁ : C))
    (pivotalIso x02).inv (leftEv x13) (η_ (x13ᘁ : C) ((x13ᘁ : C)ᘁ : C)) (pivotalIso x13).inv
    (coevaluation_name_snake x02) (cvLeft_snake x12) (rise_name_snake x13) h1 h hP κ
    (ω := cutLoop κ) rfl
  rw [show pairCell (fallEdge x03 x02 x23 ≫ x02 ◁ cutEdge κ [])
      (behind [x02, Q] (bendEdge x13 x12 x23)) = pairCell (fallEdge x03 x02 x23)
        ((x02 ◁ cutEdge κ []) ▷ _ ≫ behind [x02, Q] (bendEdge x13 x12 x23)) by simp [pairCell]]
  refine (sweep_rename H (ρ_ x03).hom (whiskerLeftIso x02 (ρ_ x23))
    (x02 ◁ (Q ◁ ((x12ᘁ : C) ◁ (ρ_ x13).inv))) (𝟙 _) (triangleDualIso (x13ᘁ : C) x12 x23).hom
    (𝟙 _ ⊗ₘ (triangleDualIso (x02ᘁ : C) x01 x12).hom) ?_ (by rw [tensorHom_id]; rfl) ?_).trans ?_
  · rw [coevaluation_colour, leftEv_colour,
      BookPicture.saddle_comp _ (N.natural_left h' hP _ _)]
    simp
  · rw [behind_cons, behind_bendEdge]
    let ψ := (triangleDualIso (x13ᘁ : C) x12 x23).hom
    let b := bendCell (leftEv x12)
      (@ExactPairing.coevaluation C _ _ (x12ᘁ : C) x12 (leftDualPairing x12)) (leftEv x23)
      (pivotalIso x13).inv
    calc _ = 𝟙 _ ⊗≫ x02 ◁ (κ ▷ ((triangle (x13ᘁ : C) x12 x23)ᘁ : C) ≫ (Q ⊗ x23) ◁ ψ) ⊗≫
          x02 ◁ Q ◁ b ⊗≫
          x02 ◁ (Q ◁ ((x12ᘁ : C) ◁ (ρ_ x13).inv)) := by
          simp only [leftCell, cutEdge, path, tensorHom_def, whiskerLeftIso_hom, ψ, b]; monoidal
      _ = _ := by
          rw [← whisker_exchange]
          simp only [leftCell, tensorHom_def, whiskerLeftIso_hom, ψ, b]; monoidal
  · have e : fallEdge x03 x01 x13 =
        ((ρ_ x03).hom ⊗ₘ 𝟙 _) ≫ fallCell (leftEv x03) (x01 ⊗ x13) ≫
          (whiskerLeftIso x01 (ρ_ x13)).inv := by
      rw [tensorHom_id]; rfl
    rw [before_openEdge N x02 x01 x12 x13 h' hP, e, pairCell_rename]
    simp only [Category.assoc]
    congr 1
    congr 1
    simp only [insertFront, path, ← MonoidalCategory.whiskerLeft_comp]
    congr 1
    monoidal

include h1 hP in
/-- **The saddle of a negative coupon with colours and its new edge `01` cut.** -/
theorem cut_saddleNeg [IsSpherical C] [Preadditive C] [MonoidalPreadditive C]
    (hnd : IsNonDegenerate C) (hE : N.mem ((x12ᘁ : C) ⊗ x12))
    (hR : N.mem ((x12ᘁ : C) ⊗ ((x01ᘁ : C) ⊗ ((x02ᘁ : C)ᘁ : C))))
    (hQ : N.mem (((x01ᘁ : C) ⊗ ((x02ᘁ : C)ᘁ : C)) ⊗ (x12ᘁ : C))) (κ : x01 ⟶ Q ⊗ x01) :
    path [x03] ◁ BookPicture.saddle
        (N.tetraNeg (x03ᘁ : C) x01 x12 x23 (leftEv x02) (η_ x13 (x13ᘁ : C)) h)
        (N.β (triangle (x02ᘁ : C) x01 x12) h ((triangle (x13ᘁ : C) x12 x23)ᘁ : C)).inv
        (η_ (triangle (x02ᘁ : C) x01 x12) ((triangle (x02ᘁ : C) x01 x12)ᘁ : C))
        (leftEv (triangle (x13ᘁ : C) x12 x23)) ≫
      pairCell (fallEdge x03 x01 x13 ≫ cutEdge κ [x13])
        (behind [Q] (before N (openEdge N x02 x01 x12 h') h' [x13])) =
    pairCell (fallEdge x03 x02 x23) (behind [x02] (bendEdge x13 x12 x23)) ≫
      insertFront (cutLoop κ) [x02, (x12ᘁ : C), x13] := by
  have H := saddle_tetraNeg_cut N h1 (leftEv x01) (η_ x01 (x01ᘁ : C)) (leftEv x02)
    (η_ (x02ᘁ : C) ((x02ᘁ : C)ᘁ : C)) (pivotalIso x02).inv (leftEv x12) (ε_ x12 (x12ᘁ : C))
    (η_ x12 (x12ᘁ : C))
    (@ExactPairing.coevaluation C _ _ (x12ᘁ : C) x12 (leftDualPairing x12)) (leftEv x23)
    (leftEv x03) (η_ x13 (x13ᘁ : C)) (leftEv (x13ᘁ : C)) (pivotalIso x13).inv
    (rise_name_snake x02) (coevaluation_name_snake x13) (edge_snake x12) (cvLeft_snake x12) hE
    (swingEval_eq N hnd h1 x12 hE) hR hQ h hP κ (ω := cutLoop κ) rfl
  rw [show pairCell (fallEdge x03 x01 x13 ≫ cutEdge κ [x13])
      (behind [Q] (before N (openEdge N x02 x01 x12 h') h' [x13])) =
        pairCell (fallEdge x03 x01 x13)
          (cutEdge κ [x13] ▷ _ ≫ behind [Q] (before N (openEdge N x02 x01 x12 h') h' [x13])) by
      simp [pairCell]]
  refine (sweep_rename H (ρ_ x03).hom (whiskerLeftIso x01 (ρ_ x13))
    (Q ◁ (x02 ◁ ((x12ᘁ : C) ◁ (ρ_ x13).inv))) (𝟙 _) (triangleDualIso (x02ᘁ : C) x01 x12).hom
    (𝟙 _ ⊗ₘ (triangleDualIso (x13ᘁ : C) x12 x23).hom) ?_ (by rw [tensorHom_id]; rfl) ?_).trans ?_
  · rw [coevaluation_colour, leftEv_colour,
      BookPicture.saddle_comp _ (N.β_inv_natural_right _ h _)]
    simp
  · rw [behind_cons, behind_nil, before_openEdge N x02 x01 x12 x13 h' hP]
    let ψ := (triangleDualIso (x02ᘁ : C) x01 x12).hom
    let o := openCell N (leftEv x01) (pivotalIso x02).inv (leftEv x12) (η_ x12 (x12ᘁ : C))
      (x13 := x13) hP
    calc _ = 𝟙 _ ⊗≫ ((κ ▷ x13) ▷ ((triangle (x02ᘁ : C) x01 x12)ᘁ : C) ≫ ((Q ⊗ x01) ⊗ x13) ◁ ψ) ⊗≫
          Q ◁ o ⊗≫
          Q ◁ (x02 ◁ ((x12ᘁ : C) ◁ (ρ_ x13).inv)) := by
          simp only [leftCell, cutEdge, path, tensorHom_def, whiskerLeftIso_hom, ψ, o]; monoidal
      _ = _ := by
          rw [← whisker_exchange]
          simp only [leftCell, tensorHom_def, whiskerLeftIso_hom, ψ, o]; monoidal
  · have e : fallEdge x03 x02 x23 =
        ((ρ_ x03).hom ⊗ₘ 𝟙 _) ≫ fallCell (leftEv x03) (x02 ⊗ x23) ≫
          (whiskerLeftIso x02 (ρ_ x23)).inv := by
      rw [tensorHom_id]; rfl
    rw [behind_bendEdge, e, pairCell_rename]
    simp only [Category.assoc]
    congr 1
    congr 1
    simp only [insertFront, path]
    monoidal

end DefectTQFT.BookCells

end
