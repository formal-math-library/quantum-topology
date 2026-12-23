/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.GapFlip
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookWindows.RestOperators
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.EarTrace

/-!
# The excursions at the corners of a page

At a corner of a page a turned flip and the turned flip back follow one another.  Up to weights
they are the crossing of a dual line onto the second sheet and the crossing back, so they are the
contraction of the two lines along their common side.

## Main results

* `FieldTheoryResults.Orbifold.dualStrandBar_vertexBar_eq`: the crossing back from the second sheet.
* `FieldTheoryResults.Orbifold.cornerTurns_side`: the excursion at a corner is a contraction.
-/

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.SurgeryHQFT (cupPair capPair)
open TangleB.RibbonCat (signedObj)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

attribute [local instance] linePairing

/-- The weight of a line reversed on the first sheet is the inverse square of that of a turn. -/
theorem reversedWeight_sheet_zero :
    reversedWeight D (D.sheetBimodule 0) = (turnWeight D).inv ≫ (turnWeight D).inv ∧
      reversedWeightInv D (D.sheetBimodule 0) = (turnWeight D).hom ≫ (turnWeight D).hom := by
  have hi := D.isCentralEnd_psi_inv
  have hh := D.isCentralEnd_psi
  have ec : D.leftWeight.inv ≫ (D.sheetWeight 0).hom =
      (D.sheetWeight 0).hom ≫ D.leftWeight.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, D.leftWeight_sheetWeight, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  constructor
  · simp only [reversedWeight, sheetBimodule, turnWeight, Iso.trans_inv, Iso.symm_inv]
    rw [← actLeftBy_comp D.bimodule.mul_actLeft _ hi.mul_right,
      ← actRightBy_comp (D.actAt_mul 0) _ hh.mul_left]
    change (D.leftWeight.inv ≫ D.leftWeight.inv) ≫
      (D.sheetWeight 0).hom ≫ (D.sheetWeight 0).hom = _
    simp only [Category.assoc]
    rw [reassoc_of% ec, reassoc_of% ec, ec, reassoc_of% ec]
  · simp only [reversedWeightInv, sheetBimodule, turnWeight, Iso.trans_hom, Iso.symm_hom]
    rw [← actLeftBy_comp D.bimodule.mul_actLeft _ hh.mul_right,
      ← actRightBy_comp (D.actAt_mul 0) _ hi.mul_left]
    change (D.leftWeight.hom ≫ D.leftWeight.hom) ≫
      (D.sheetWeight 0).inv ≫ (D.sheetWeight 0).inv = _
    simp only [Category.assoc]
    rw [reassoc_of% leftWeight_sheetWeight_inv D 0]

/-- **The crossing back of a dual line from the second sheet is a turn to the left**, with the
weights of a turn. -/
theorem dualStrandBar_vertexBar_eq :
    dualStrandBar D (D.sheetBimodule 0) D.vertexBar =
      D.T ◁ ((turnWeight D).inv ≫ (turnWeight D).inv)ᘁ ≫ leftTurn θ D.T D.vertexBar ≫
        ((turnWeight D).hom ≫ (turnWeight D).hom)ᘁ ▷ D.T := by
  obtain ⟨hw, hw'⟩ := reversedWeight_sheet_zero D
  rw [dualStrandBar, hw, hw', bendCrossing_eq_transpose, rightMate_transpose', ← dualFlip,
    ← halfTurn_eq_dualFlip]
  have h : halfTurn θ D.T D.vertexBar =
      transposeBack D.T (D.Tᘁ : C) (leftTurn θ D.T D.vertexBar) := by
    have e := turnRight_turnRight (θ := θ) D.isRibbon.1 (a := D.T) (b := D.T) (c := D.T) (d := D.T)
      D.vertexBar
    refine e.trans ?_
    simp only [leftTurn, BookPicture.turnLeft, transposeBack]
    monoidal
  rw [h]
  erw [transpose_transposeBack]
  rfl

/-- The turned flip to the left at a corner is the crossing back, with weights. -/
theorem leftTurn_sideVertexBar_eq :
    leftTurn θ D.T (sideVertexBar D) = D.T ◁ ((turnWeight D).hom)ᘁ ≫
      dualStrandBar D (D.sheetBimodule 0) D.vertexBar ≫ ((turnWeight D).inv)ᘁ ▷ D.T := by
  let z := turnWeight D
  have e : leftTurn θ D.T (sideVertexBar D) =
      D.T ◁ (z.inv)ᘁ ≫ leftTurn θ D.T D.vertexBar ≫ (z.hom)ᘁ ▷ D.T := by
    refine (turnLeft_comp_whiskerRight (a := D.T) (b := D.T) (c := D.T) (d := D.T)
      (D.vertexBar ≫ D.T ◁ z.inv) _ _ (g' := (z.hom)ᘁ)
      (cupPair_signedEnd θ z.hom false).symm).trans ?_
    exact (congrArg (· ≫ _) (turnLeft_precomp (a := D.T) (b := D.T) (c := D.T) (d := D.T)
      D.vertexBar _ _ (capPair_signedEnd θ z.inv false))).trans (Category.assoc _ _ _)
  have key : ∀ L : D.T ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ D.T,
      D.T ◁ (z.inv)ᘁ ≫ L ≫ (z.hom)ᘁ ▷ D.T = D.T ◁ (z.hom)ᘁ ≫
        (D.T ◁ (z.inv ≫ z.inv)ᘁ ≫ L ≫ (z.hom ≫ z.hom)ᘁ ▷ D.T) ≫ (z.inv)ᘁ ▷ D.T := fun L => by
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_rightAdjointMate,
      ← comp_whiskerRight, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  rw [dualStrandBar_vertexBar_eq]
  exact e.trans (key _)

/-- The turned flip to the right at a corner is the crossing, with weights. -/
theorem rightTurn_sideVertex_eq :
    rightTurn θ D.T (sideVertex D) = ((turnWeight D).hom)ᘁ ▷ D.T ≫
      transpose D.T (D.Tᘁ : C) D.vertex ≫ D.T ◁ ((turnWeight D).inv)ᘁ := by
  let z := turnWeight D
  rw [← rightTurn_eq_transpose (θ := θ) D.vertex,
    show sideVertex D = (D.T ◁ z.inv ≫ D.vertex) ≫ z.hom ▷ D.T from (Category.assoc ..).symm]
  refine (turnRight_precomp_turned (a := D.T) (b := D.T) (c := D.T) (d := D.T)
    (D.T ◁ z.inv ≫ D.vertex) _ _ (capPair_signedEnd θ z.hom true)).trans ?_
  exact congrArg (_ ≫ ·) (turnRight_comp_whiskerLeft (a := D.T) (b := D.T) (c := D.T) (d := D.T)
    D.vertex _ _ (g' := (z.inv)ᘁ) (cupPair_signedEnd θ z.inv true))

/-- **The excursion at a corner is the contraction of its two lines.** -/
theorem cornerTurns_side :
    cornerTurns D.T θ (sideVertexBar D) (sideVertex D) =
      contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft := by
  obtain ⟨⟨hl, -⟩, -⟩ := turnWeight_linear D
  let z := turnWeight D
  have c : transpose D.T (D.Tᘁ : C) D.vertex ≫ dualStrandBar D (D.sheetBimodule 0) D.vertexBar =
      contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft := dualLine_comp_bar D 0
  have e : ∀ (P : (D.Tᘁ : C) ⊗ D.T ⟶ D.T ⊗ (D.Tᘁ : C))
      (Q : D.T ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ D.T),
      P ≫ Q = contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft →
      ((z.hom)ᘁ ▷ D.T ≫ P ≫ D.T ◁ (z.inv)ᘁ) ≫ D.T ◁ (z.hom)ᘁ ≫ Q ≫ (z.inv)ᘁ ▷ D.T =
        contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft := fun P Q h => by
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_rightAdjointMate,
      Iso.hom_inv_id, rightAdjointMate_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rw [reassoc_of% h,
      reassoc_of% whiskerRight_comp_contraction D (whiskerRight_rightAdjointMate D hl),
      ← comp_whiskerRight, ← comp_rightAdjointMate]
    simp [z]
  rw [cornerTurns, leftTurn_sideVertexBar_eq, rightTurn_sideVertex_eq]
  exact e _ _ c

end FieldTheoryResults.Orbifold

end
