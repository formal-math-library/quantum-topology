/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Transparent.PipeMonodromy
import Canon.Lemmas.DefectTQFT.Orbifold.Average.BubbleLaws

/-!
# The weight on a pipe passes its projection

The mates of linear endomorphisms of a line are linear on the dual line.  So the weight on the
strands of a pipe passes both gluings, and the projection onto the pipe carries it to the
endomorphism of the weight.

## Main results

* `FieldTheoryResults.Orbifold.dualActRight_mate`, `dualActLeft_mate`: mates of linear endomorphisms.
* `FieldTheoryResults.Orbifold.pipeWeight_proj`: the weight past the projection onto a pipe.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Mates

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {A X : C}
  {g : X ⟶ X}

/-- **The mate of a left linear endomorphism is right linear.** -/
theorem dualActLeft_mate {l : A ⊗ X ⟶ X} (hg : A ◁ g ≫ l = l ≫ g) :
    gᘁ ▷ A ≫ dualActLeft l = dualActLeft l ≫ gᘁ := by
  refine evaluation_hom_ext ?_
  simp only [comp_whiskerRight, Category.assoc]
  rw [rightAdjointMate_comp_evaluation, dualActLeft_evaluation]
  calc
    _ = (α_ (Xᘁ : C) A X).hom ≫ (Xᘁ : C) ◁ (l ≫ g) ≫ ε_ X (Xᘁ : C) := by
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
        rightAdjointMate_comp_evaluation]
      simp
    _ = ((Xᘁ : C) ⊗ A) ◁ g ≫ dualActLeft l ▷ X ≫ ε_ X (Xᘁ : C) := by
      rw [← hg, dualActLeft_evaluation]; monoidal
    _ = _ := by rw [whisker_exchange_assoc]

variable [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The mate of a right linear endomorphism is left linear.** -/
theorem dualActRight_mate (hθ : TensorCat.IsRibbon θ) {r : X ⊗ A ⟶ X}
    (hg : g ▷ A ≫ r = r ≫ g) :
    A ◁ gᘁ ≫ dualActRight θ r = dualActRight θ r ≫ gᘁ := by
  refine evaluation_hom_ext ?_
  simp only [comp_whiskerRight, Category.assoc]
  rw [rightAdjointMate_comp_evaluation, dualActRight_evaluation hθ, ← whisker_exchange_assoc,
    dualActRight_evaluation hθ]
  let K : ((Xᘁ : C) ⊗ X) ⊗ A ⟶ 𝟙_ C := (α_ (Xᘁ : C) X A).hom ≫ (Xᘁ : C) ◁ r ≫ ε_ X (Xᘁ : C)
  let t : A ⟶ A := θ.hom.app A
  have e : gᘁ ▷ X ▷ A ≫ K = ((Xᘁ : C) ◁ g) ▷ A ≫ K := by
    simp only [K]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
      rightAdjointMate_comp_evaluation, associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hg]
  have past : ∀ f : (Xᘁ : C) ⊗ X ⟶ (Xᘁ : C) ⊗ X,
      A ◁ f ≫ t ▷ _ ≫ (β_ A _).hom ≫ K = t ▷ _ ≫ (β_ A _).hom ≫ f ▷ A ≫ K := fun f => by
    rw [whisker_exchange_assoc, braiding_naturality_right_assoc]
  calc
    _ = (α_ A (Xᘁ : C) X).hom ≫ A ◁ gᘁ ▷ X ≫ t ▷ _ ≫ (β_ A _).hom ≫ K := by
      simp only [t, K]; monoidal
    _ = (α_ A (Xᘁ : C) X).hom ≫ A ◁ (Xᘁ : C) ◁ g ≫ t ▷ _ ≫ (β_ A _).hom ≫ K := by
      rw [past, e, ← past]
    _ = _ := by simp only [t, K]; monoidal

end Mates

attribute [local instance] CrossingObject.monoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The square of the weight of a sheet is linear for all actions. -/
theorem weightAt_linear (i : Fin 2) :
    D.A ◁ D.weightAt i ≫ D.bimodule.actLeft = D.bimodule.actLeft ≫ D.weightAt i ∧
      ∀ j, D.weightAt i ▷ D.A ≫ D.actAt j = D.actAt j ≫ D.weightAt i := by
  simp only [weightAt_eq_sheetWeight]
  refine ⟨?_, fun j => ?_⟩
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, D.actLeft_sheetWeight,
      reassoc_of% D.actLeft_sheetWeight]
  · rw [comp_whiskerRight, Category.assoc, D.actAt_sheetWeight, reassoc_of% D.actAt_sheetWeight]

variable [IsIdempotentComplete C]

/-- **The weight on the strands passes the projection onto a pipe.** -/
theorem pipeWeight_proj (S : C) :
    pipeWeight D S ≫ pipeProj D S = pipeProj D S ≫ (weightEndo (pipeHomEquiv D S)).1 := by
  let a := D.weightAt 1
  let f : innerPipe D S ⟶ innerPipe D S := (a ▷ S) ▷ (D.Tᘁ : C) ≫ (D.T ⊗ S) ◁ aᘁ
  obtain ⟨hl, hr⟩ := weightAt_linear D 1
  let P₁ := passBimodule false (D.sheetBimodule 0) S
  let Q₁ := dualBimodule D (D.sheetBimodule 0)
  have hq : D.A ◁ aᘁ ≫ Q₁.actLeft = Q₁.actLeft ≫ aᘁ := dualActRight_mate D.isRibbon (hr 0)
  have hq' : aᘁ ▷ D.A ≫ Q₁.actRight = Q₁.actRight ≫ aᘁ := dualActLeft_mate hl
  have ha₁ : D.A ◁ a ▷ S ≫ P₁.actLeft = P₁.actLeft ≫ a ▷ S := actFirstLeft_natural_fst hl S
  have ha₂ : a ▷ S ▷ D.A ≫ P₁.actRight = P₁.actRight ≫ a ▷ S := by
    change _ ≫ actFirstRight false (D.actAt 0) S = actFirstRight false (D.actAt 0) S ≫ _
    simp only [actFirstRight, Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight, hr 0, comp_whiskerRight]
  have fl : D.A ◁ f ≫ (innerBimodule D S).actLeft = (innerBimodule D S).actLeft ≫ f := by
    change D.A ◁ f ≫ actFirstLeft P₁.actLeft (D.Tᘁ : C) = actFirstLeft P₁.actLeft (D.Tᘁ : C) ≫ f
    simp only [f, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [actFirstLeft_natural_snd, reassoc_of% actFirstLeft_natural_fst ha₁]
  have fr : f ▷ D.A ≫ (innerBimodule D S).actRight = (innerBimodule D S).actRight ≫ f := by
    change f ▷ D.A ≫ actSecondRight Q₁.actRight (D.T ⊗ S) =
      actSecondRight Q₁.actRight (D.T ⊗ S) ≫ f
    simp only [f, comp_whiskerRight, Category.assoc]
    rw [actSecondRight_natural_snd hq', reassoc_of% actSecondRight_natural_fst]
  have fg : f ≫ innerGlue D S = innerGlue D S ≫ f := by
    simp only [innerGlue, glue, id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      f, Category.assoc]
    rw [whiskerLeft_snd_contraction_comm (P := P₁) (Q := Q₁) hq,
      reassoc_of% whiskerRight_contraction_comm (Q := Q₁) ha₂]
  let E' := glue (D.sheetBimodule 0) (innerBimodule D S) (𝟙 D.T) (innerGlue D S)
  have fe : D.T ◁ f ≫ E' = E' ≫ D.T ◁ f := by
    simp only [E', glue, id_whiskerRight, Category.id_comp, Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, fg, MonoidalCategory.whiskerLeft_comp_assoc,
      whiskerLeft_snd_contraction_comm (P := D.sheetBimodule 0) fl]
  let P₂ := pairBimodule (D.sheetBimodule 0) (innerBimodule D S)
  have fR : (D.T ◁ f) ▷ D.A ≫ P₂.actRight = P₂.actRight ≫ D.T ◁ f :=
    actSecondRight_natural_snd fr _
  have h₁ : pipeWeight D S ≫ pipeGlue D S 1 = pipeGlue D S 1 ≫ pipeWeight D S := by
    change (D.T ◁ f) ▷ (D.Tᘁ : C) ≫ glue P₂ (dualBimodule D (D.sheetBimodule 0)) E' (𝟙 _) =
      glue P₂ (dualBimodule D (D.sheetBimodule 0)) E' (𝟙 _) ≫ (D.T ◁ f) ▷ (D.Tᘁ : C)
    simp only [glue, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc]
    rw [← comp_whiskerRight_assoc, fe, comp_whiskerRight_assoc, whiskerRight_contraction_comm fR]
  have h₀ : pipeWeight D S ≫ pipeGlue D S 0 = pipeGlue D S 0 ≫ pipeWeight D S := by
    have e := glue_fst_comm (D := D) S f (g := 𝟙 _) (by simp)
    simpa [pipeWeight, f, a] using e
  have e : pipeProj D S ≫ pipeIncl D S ≫ pipeWeight D S ≫ pipeProj D S =
      pipeWeight D S ≫ pipeProj D S := by
    rw [reassoc_of% pipeProj_incl D S, ← reassoc_of% h₁, ← reassoc_of% h₀,
      ← reassoc_of% pipeProj_incl D S, pipeIncl_proj, Category.comp_id]
  exact e.symm.trans (congrArg (pipeProj D S ≫ ·) (weightEndo_pipe S).symm)

end FieldTheoryResults.Orbifold

end
