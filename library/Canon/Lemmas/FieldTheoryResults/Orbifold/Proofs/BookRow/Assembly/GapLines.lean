/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.CloseLinear
import Canon.Lemmas.DefectTQFT.Orbifold.Average.BubbleLaws

/-!
# The lines of a gap past its turned flip

The turned flip to the left at a gap is linear as a crossing back of a dual line.  It carries the
weights of the free sheets of its two lines to the two lines behind it.

## Main results

* `FieldTheoryResults.Orbifold.isCrossingBar_gapFlip`: the flip to the left is a crossing back.
* `FieldTheoryResults.Orbifold.weightAt_leftTurn_sideVertex`: the weights of the free sheets pass it.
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

attribute [local instance] linePairing

/-- **The flip to the left at a gap is a crossing back of the dual line** from the first sheet. -/
theorem isCrossingBar_gapFlip :
    D.IsCrossingBar (dualBimodule D (D.sheetBimodule 1)) 0
      (leftTurn θ D.T (sideVertex D)) := by
  let P := dualBimodule D (D.sheetBimodule 1)
  let z := turnWeight D
  have h : D.IsCrossingBar P 0 (dualStrandBar D (D.sheetBimodule 1) D.vertex) :=
    isCrossingBar_dualLine D 1
  obtain ⟨⟨hl, hr⟩, hl', -⟩ := turnWeight_linear D
  refine IsCrossingBar.of_inverse (isCrossing_gapFlip D) ?_ ?_ (gapFlipBar_comp D) (gapFlip_comp D)
  · rw [leftTurn_sideVertex_eq, ← reassoc_of% whiskerRight_comp_contraction D (hr 0),
      reassoc_of% h.above_comp]
  · rw [leftTurn_sideVertex_eq, Category.assoc, Category.assoc,
      whiskerLeft_comp_contraction D hl', reassoc_of% h.comp_below]

/-- The first sheet of the first lower line is that of the second upper one of `α`. -/
theorem sheetFirst_vertex_outer :
    (D.sheetWeight 0).hom ▷ D.T ≫ D.vertex = D.vertex ≫ D.T ◁ (D.sheetWeight 0).hom := by
  simp only [SpecialOrbifoldDatum.vertex, Category.assoc]
  rw [← comp_whiskerRight_assoc, sheetWeight_comm D 0 1, comp_whiskerRight_assoc,
    reassoc_of% D.alpha_sheetWeight_first, whisker_exchange]

/-- A weight of a sheet passes the weight of a turn. -/
theorem turnWeight_sheetWeight (i : Fin 2) :
    (turnWeight D).hom ≫ (D.sheetWeight i).hom = (D.sheetWeight i).hom ≫ (turnWeight D).hom ∧
      (turnWeight D).inv ≫ (D.sheetWeight i).hom =
        (D.sheetWeight i).hom ≫ (turnWeight D).inv := by
  have e : (turnWeight D).hom ≫ (D.sheetWeight i).hom =
      (D.sheetWeight i).hom ≫ (turnWeight D).hom :=
    (actRightBy_naturality ((turnWeight_linear D).1.2 i) _).symm
  refine ⟨e, ?_⟩
  rw [Iso.inv_comp_eq, ← Category.assoc, e, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The weights of the free sheets pass the turned flip at a gap**: the second of the upward
line and the first of the downward one. -/
theorem weightAt_leftTurn_sideVertex :
    D.weightAt 1 ▷ (D.Tᘁ : C) ≫ leftTurn θ D.T (sideVertex D) =
        leftTurn θ D.T (sideVertex D) ≫ (D.Tᘁ : C) ◁ D.weightAt 1 ∧
      D.T ◁ (D.weightAt 0)ᘁ ≫ leftTurn θ D.T (sideVertex D) =
        leftTurn θ D.T (sideVertex D) ≫ (D.weightAt 0)ᘁ ▷ D.T := by
  let z := turnWeight D
  obtain ⟨hz₁, hz₁'⟩ := turnWeight_sheetWeight D 1
  obtain ⟨hz₀, hz₀'⟩ := turnWeight_sheetWeight D 0
  constructor
  · have e : D.T ◁ (D.sheetWeight 1).hom ≫ sideVertex D =
        sideVertex D ≫ (D.sheetWeight 1).hom ▷ D.T := by
      simp only [sideVertex, Category.assoc]
      rw [← comp_whiskerRight, hz₁, ← MonoidalCategory.whiskerLeft_comp_assoc, ← hz₁',
        MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% sheetSecond_vertex_snd D,
        comp_whiskerRight]
    have e₂ : D.T ◁ (D.weightAt 1) ≫ sideVertex D = sideVertex D ≫ D.weightAt 1 ▷ D.T := by
      rw [weightAt_eq_sheetWeight, MonoidalCategory.whiskerLeft_comp, Category.assoc, e,
        reassoc_of% e, comp_whiskerRight]
    have h₁ := turnLeft_inner (a := D.T) (b := D.T) (c := D.T) (d := D.T) (D.weightAt 1)
      (sideVertex D) (𝟙 _) (cupPair θ D.T false) (capPair θ D.T false)
    have h₂ := turnLeft_inner (a := D.T) (b := D.T) (c := D.T) (d := D.T) (𝟙 _)
      (sideVertex D) (D.weightAt 1) (cupPair θ D.T false) (capPair θ D.T false)
    simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Category.comp_id] at h₁ h₂
    exact h₁.symm.trans ((congrArg (fun t => BookPicture.turnLeft t _ _) e₂).trans h₂)
  · have e : (D.sheetWeight 0).hom ▷ D.T ≫ sideVertex D =
        sideVertex D ≫ D.T ◁ (D.sheetWeight 0).hom := by
      simp only [sideVertex, Category.assoc]
      rw [← whisker_exchange_assoc, reassoc_of% sheetFirst_vertex_outer D, whisker_exchange]
    have e₂ : D.weightAt 0 ▷ D.T ≫ sideVertex D = sideVertex D ≫ D.T ◁ D.weightAt 0 := by
      rw [weightAt_eq_sheetWeight, comp_whiskerRight, Category.assoc, e, reassoc_of% e,
        MonoidalCategory.whiskerLeft_comp]
    have h₁ := turnLeft_precomp (a := D.T) (b := D.T) (c := D.T) (d := D.T) (sideVertex D)
      (cupPair θ D.T false) (capPair θ D.T false) (capPair_signedEnd θ (D.weightAt 0) false)
    have h₂ := turnLeft_comp_whiskerRight (a := D.T) (b := D.T) (c := D.T) (d := D.T)
      (sideVertex D) (cupPair θ D.T false) (capPair θ D.T false) (g' := (D.weightAt 0)ᘁ)
      (cupPair_signedEnd θ (D.weightAt 0) false).symm
    exact h₁.symm.trans ((congrArg (fun t => BookPicture.turnLeft t _ _) e₂.symm).trans h₂)

end FieldTheoryResults.Orbifold

end
