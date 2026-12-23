/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.CrossWeights

/-!
# The flips at the gaps as crossings of a dual line

The turned flips at a gap are, up to the weight of a turned flip on lines that keep their regions,
the crossing of a dual line and the crossing back.  So they are linear in the same way and one
after the other they are the contraction of the two lines.

## Main results

* `FieldTheoryResults.Orbifold.rightTurn_sideVertexBar_eq`, `leftTurn_sideVertex_eq`: the two flips.
* `FieldTheoryResults.Orbifold.isCrossing_gapFlip`: the first is a crossing of the dual line.
* `FieldTheoryResults.Orbifold.gapFlip_comp`: both flips are the contraction.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
open DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.SurgeryHQFT (cupPair capPair)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The weight of a turned flip is linear on the left and for both sheets. -/
theorem turnWeight_linear :
    (D.A ◁ (turnWeight D).hom ≫ D.bimodule.actLeft = D.bimodule.actLeft ≫ (turnWeight D).hom ∧
      ∀ j, (turnWeight D).hom ▷ D.A ≫ D.actAt j = D.actAt j ≫ (turnWeight D).hom) ∧
    (D.A ◁ (turnWeight D).inv ≫ D.bimodule.actLeft = D.bimodule.actLeft ≫ (turnWeight D).inv ∧
      ∀ j, (turnWeight D).inv ▷ D.A ≫ D.actAt j = D.actAt j ≫ (turnWeight D).inv) := by
  have hl : D.A ◁ (turnWeight D).hom ≫ D.bimodule.actLeft =
      D.bimodule.actLeft ≫ (turnWeight D).hom := by
    have e : D.A ◁ (D.sheetWeight 0).inv ≫ D.bimodule.actLeft =
        D.bimodule.actLeft ≫ (D.sheetWeight 0).inv := actRightBy_actLeft (D.actLeft_actAt 0) _
    simp only [turnWeight, Iso.trans_hom, Iso.symm_hom, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    rw [e, reassoc_of% D.actLeft_leftWeight]
  have hr : ∀ j, (turnWeight D).hom ▷ D.A ≫ D.actAt j = D.actAt j ≫ (turnWeight D).hom := by
    intro j
    have e : (D.sheetWeight 0).inv ▷ D.A ≫ D.actAt j = D.actAt j ≫ (D.sheetWeight 0).inv := by
      rw [Iso.eq_comp_inv, Category.assoc, ← D.actAt_sheetWeight, ← comp_whiskerRight_assoc,
        Iso.inv_hom_id]
      simp
    simp only [turnWeight, Iso.trans_hom, Iso.symm_hom, comp_whiskerRight, Category.assoc]
    rw [e, reassoc_of% D.actAt_leftWeight j]
  refine ⟨⟨hl, hr⟩, ?_, fun j => ?_⟩
  · rw [← cancel_epi (D.A ◁ (turnWeight D).hom), ← MonoidalCategory.whiskerLeft_comp_assoc,
      Iso.hom_inv_id, reassoc_of% hl]
    simp
  · rw [← cancel_epi ((turnWeight D).hom ▷ D.A), ← comp_whiskerRight_assoc, Iso.hom_inv_id,
      reassoc_of% hr j]
    simp

attribute [local instance] linePairing

/-- **The turned flip to the right at a gap** is the crossing of a dual line, with weights. -/
theorem rightTurn_sideVertexBar_eq :
    rightTurn θ D.T (sideVertexBar D) = (D.Tᘁ : C) ◁ (turnWeight D).hom ≫
      transpose D.T (D.Tᘁ : C) D.vertexBar ≫ (turnWeight D).inv ▷ (D.Tᘁ : C) := by
  rw [← rightTurn_eq_transpose (θ := θ) D.vertexBar]
  refine (turnRight_precomp (a := D.T) (b := D.T) (c := D.T) (d := D.T)
    (D.vertexBar ≫ D.T ◁ (turnWeight D).inv) _ _ _).trans ?_
  exact congrArg (_ ≫ ·) (turnRight_comp_whiskerRight (a := D.T) (b := D.T) (c := D.T) (d := D.T)
    D.vertexBar _ _ _)

/-- **The turned flip to the left at a gap** is the crossing back of a dual line, with weights. -/
theorem leftTurn_sideVertex_eq :
    leftTurn θ D.T (sideVertex D) = (turnWeight D).hom ▷ (D.Tᘁ : C) ≫
      dualStrandBar D (D.sheetBimodule 1) D.vertex ≫ (D.Tᘁ : C) ◁ (turnWeight D).inv := by
  let z := turnWeight D
  let a := outerWeight D
  have square : (a.hom ≫ a.hom) ▷ D.T ≫ D.vertex ≫ D.T ◁ (a.inv ≫ a.inv) =
      D.T ◁ (z.inv ≫ z.inv) ≫ D.vertex ≫ (z.hom ≫ z.hom) ▷ D.T := by
    have e := sideVertex_eq D
    rw [sideVertex] at e
    symm
    calc
      _ = D.T ◁ z.inv ≫ (D.T ◁ z.inv ≫ D.vertex ≫ z.hom ▷ D.T) ≫ z.hom ▷ D.T := by simp
      _ = a.hom ▷ D.T ≫ (D.T ◁ z.inv ≫ D.vertex ≫ z.hom ▷ D.T) ≫ D.T ◁ a.inv := by
        conv_lhs => rw [e]
        simp only [Category.assoc]
        rw [whisker_exchange_assoc, whisker_exchange]
      _ = _ := by rw [e]; simp [a]
  have hd : dualStrandBar D (D.sheetBimodule 1) D.vertex = (z.inv ≫ z.inv) ▷ (D.Tᘁ : C) ≫
      leftTurn θ D.T D.vertex ≫ (D.Tᘁ : C) ◁ (z.hom ≫ z.hom) := by
    rw [dualStrandBar_eq_leftTurn, square]
    exact turnLeft_inner (a := D.T) (b := D.T) (c := D.T) (d := D.T) _ _ _ _ _
  have e₁ : leftTurn θ D.T (sideVertex D) = z.inv ▷ (D.Tᘁ : C) ≫ leftTurn θ D.T D.vertex ≫
      (D.Tᘁ : C) ◁ z.hom :=
    turnLeft_inner (a := D.T) (b := D.T) (c := D.T) (d := D.T) z.inv D.vertex z.hom _ _
  have key : ∀ M : D.T ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ D.T,
      z.inv ▷ (D.Tᘁ : C) ≫ M ≫ (D.Tᘁ : C) ◁ z.hom = z.hom ▷ (D.Tᘁ : C) ≫
        ((z.inv ≫ z.inv) ▷ (D.Tᘁ : C) ≫ M ≫ (D.Tᘁ : C) ◁ (z.hom ≫ z.hom)) ≫
          (D.Tᘁ : C) ◁ z.inv := fun M => by simp
  rw [hd]
  exact e₁.trans (key _)

/-- **The turned flip to the right is a crossing of the dual line** onto the first sheet. -/
theorem isCrossing_gapFlip :
    D.IsCrossing (dualBimodule D (D.sheetBimodule 1)) 0
      (rightTurn θ D.T (sideVertexBar D)) := by
  let P := dualBimodule D (D.sheetBimodule 1)
  have h : D.IsCrossing P 0 (transpose D.T (D.Tᘁ : C) D.vertexBar) := isCrossing_dualLine D 1
  obtain ⟨⟨hl, hr⟩, hl', hr'⟩ := turnWeight_linear D
  have b : ∀ f : D.T ⟶ D.T, D.A ◁ f ≫ D.bimodule.actLeft = D.bimodule.actLeft ≫ f →
      contraction P.actRight D.bimodule.actLeft ≫ (D.Tᘁ : C) ◁ f =
        (D.Tᘁ : C) ◁ f ≫ contraction P.actRight D.bimodule.actLeft := fun f hf =>
    (whiskerLeft_comp_contraction D hf).symm
  rw [rightTurn_sideVertexBar_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (reassoc_of% b _ hl) _ |>.trans (congrArg (_ ≫ ·) ((reassoc_of% h.below_comp) _))
  · simp only [Category.assoc]
    rw [whiskerRight_comp_contraction D (hr' 0), reassoc_of% h.comp_above]
  · simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [actFirstLeft_natural_fst hl', ← reassoc_of% h.left,
      reassoc_of% actFirstLeft_natural_snd]
  · simp only [comp_whiskerRight, Category.assoc]
    rw [actSecondRight_natural_fst, ← reassoc_of% h.right,
      reassoc_of% actSecondRight_natural_snd (hr 0)]
  · simp only [comp_whiskerRight, Category.assoc]
    rw [actFirstRight_natural_fst _ (hr' _), ← reassoc_of% h.rightOther,
      reassoc_of% actSecondRight_natural_snd (hr _)]

/-- **The two flips at a gap are the contraction of its lines.** -/
theorem gapFlip_comp :
    leftTurn θ D.T (sideVertex D) ≫ rightTurn θ D.T (sideVertexBar D) =
      contraction (D.actAt 0) (dualBimodule D (D.sheetBimodule 1)).actLeft := by
  obtain ⟨⟨-, hr⟩, -, -⟩ := turnWeight_linear D
  let z := turnWeight D
  have c : dualStrandBar D (D.sheetBimodule 1) D.vertex ≫ transpose D.T (D.Tᘁ : C) D.vertexBar =
      contraction (D.actAt 0) (dualBimodule D (D.sheetBimodule 1)).actLeft := dualLine_bar_comp D 1
  have e : (z.hom ▷ (D.Tᘁ : C) ≫ dualStrandBar D (D.sheetBimodule 1) D.vertex ≫
      (D.Tᘁ : C) ◁ z.inv) ≫ (D.Tᘁ : C) ◁ z.hom ≫ transpose D.T (D.Tᘁ : C) D.vertexBar ≫
        z.inv ▷ (D.Tᘁ : C) =
      contraction (D.actAt 0) (dualBimodule D (D.sheetBimodule 1)).actLeft := by
    simp only [Category.assoc, whiskerLeft_inv_hom_assoc]
    rw [reassoc_of% c, reassoc_of% whiskerRight_comp_contraction D (hr 0)]
    simp [z]
  rw [rightTurn_sideVertexBar_eq, leftTurn_sideVertex_eq]
  exact e

end FieldTheoryResults.Orbifold

end
