/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.SweepClose

/-!
# The map of a segment to its pipe is linear

A left linear map of two lines turned half round is right linear on the duals, so the map of a
segment to its pipe carries the left action of its first line and the right action of its last to
the actions of the pipe.

## Main results

* `FieldTheoryResults.Orbifold.dualFlip_actSecondRight`: the turned map.
* `FieldTheoryResults.Orbifold.segmentMap_left`, `segmentMap_right`: the map of a segment.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Turned

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A X S : C} [ExactPairing X S]
  {l : A ⊗ X ⟶ X} {r : S ⊗ A ⟶ S}

/-- A left linear map of two lines turned once is balanced. -/
theorem transpose_balanced
    (hr : r ▷ X ≫ ε_ X S = (α_ S A X).hom ≫ S ◁ l ≫ ε_ X S) {f : X ⊗ X ⟶ X ⊗ X}
    (hf : actFirstLeft l X ≫ f = A ◁ f ≫ actFirstLeft l X) :
    IsBalancedPairing r l (transpose X S f) := by
  refine transpose_hom_ext (X := X) ?_
  have hf' : l ▷ X ≫ f = (α_ A X X).hom ≫ A ◁ f ≫ (α_ A X X).inv ≫ l ▷ X := by
    rw [← cancel_epi (α_ A X X).inv, Iso.inv_hom_id_assoc]
    simpa [actFirstLeft] using hf
  simp only [comp_whiskerRight, Category.assoc]
  rw [transpose_evaluation]
  symm
  calc
    _ = 𝟙 _ ⊗≫ S ◁ (l ▷ X ≫ f) ⊗≫ ε_ X S ▷ X ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (S ⊗ A) ◁ f ⊗≫ ((α_ S A X).hom ≫ S ◁ l ≫ ε_ X S) ▷ X ⊗≫ 𝟙 _ := by
      rw [hf']; monoidal
    _ = 𝟙 _ ⊗≫ ((S ⊗ A) ◁ f ≫ r ▷ (X ⊗ X)) ⊗≫ ε_ X S ▷ X ⊗≫ 𝟙 _ := by
      rw [← hr]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- A balanced map turned is right linear. -/
theorem transpose_actSecondRight
    (hr : r ▷ X ≫ ε_ X S = (α_ S A X).hom ≫ S ◁ l ≫ ε_ X S) {g : S ⊗ X ⟶ X ⊗ S}
    (hg : IsBalancedPairing r l g) :
    transpose X S g ▷ A ≫ actSecondRight r S = actSecondRight r S ≫ transpose X S g := by
  have e := transpose_whiskerRight (X := X) (S := S) r g
  rw [show r ▷ X ≫ g = _ from hg] at e
  rw [actSecondRight, Category.assoc, ← e]
  refine transpose_hom_ext (X := X) ?_
  simp only [comp_whiskerRight, Category.assoc]
  rw [transpose_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ transpose X S g ▷ A ▷ X ⊗≫ S ◁ (r ▷ X ≫ ε_ X S) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (transpose X S g ▷ (A ⊗ X) ≫ (S ⊗ S) ◁ l) ⊗≫ S ◁ ε_ X S ⊗≫ 𝟙 _ := by
      rw [hr]; monoidal
    _ = 𝟙 _ ⊗≫ (S ⊗ S) ◁ l ⊗≫ (transpose X S g ▷ X ≫ (α_ S S X).hom ≫ S ◁ ε_ X S) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [transpose_evaluation]; monoidal

end Turned

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- **A left linear flip turned half round is right linear.** -/
theorem dualFlip_actSecondRight {f : D.T ⊗ D.T ⟶ D.T ⊗ D.T}
    (hf : actFirstLeft D.bimodule.actLeft D.T ≫ f =
      D.A ◁ f ≫ actFirstLeft D.bimodule.actLeft D.T) :
    dualFlip D f ▷ D.A ≫ actSecondRight (dualActLeft D.bimodule.actLeft) (D.Tᘁ : C) =
      actSecondRight (dualActLeft D.bimodule.actLeft) (D.Tᘁ : C) ≫ dualFlip D f :=
  transpose_actSecondRight (dualActLeft_evaluation _)
    (transpose_balanced (dualActLeft_evaluation _) hf)

variable [IsIdempotentComplete C] (S : C)

/-- The map of the strands onto a pipe is left linear. -/
theorem pipeProj_left :
    D.A ◁ pipeProj D S ≫ (pipeObject D S).bimodule.actLeft =
      actFirstLeft (actFirstLeft D.bimodule.actLeft (innerPipe D S)) (D.Tᘁ : C) ≫
        pipeProj D S := by
  have h := (partSlide_pipe D S).product_left (pipeProj_incl D S)
  change D.A ◁ pipeProj D S ≫ D.A ◁ pipeIncl D S ≫ (pipeBimodule D S).actLeft ≫ pipeProj D S = _
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% h, pipeIncl_proj, Category.comp_id]
  rfl

/-- The map of the strands onto a pipe is right linear. -/
theorem pipeProj_right :
    pipeProj D S ▷ D.A ≫ (pipeObject D S).bimodule.actRight =
      actSecondRight (dualActLeft D.bimodule.actLeft) (D.T ⊗ innerPipe D S) ≫ pipeProj D S := by
  have h := (partSlide_pipe D S).product_right (pipeProj_incl D S)
  change pipeProj D S ▷ D.A ≫ pipeIncl D S ▷ D.A ≫ (pipeBimodule D S).actRight ≫ pipeProj D S = _
  rw [← comp_whiskerRight_assoc, reassoc_of% h, pipeIncl_proj, Category.comp_id]
  rfl

omit [IsIdempotentComplete C] in
/-- The outer weight is left linear. -/
theorem actLeft_outerWeight :
    D.A ◁ (outerWeight D).hom ≫ D.bimodule.actLeft =
      D.bimodule.actLeft ≫ (outerWeight D).hom := by
  have e : D.A ◁ (D.sheetWeight 1).inv ≫ D.bimodule.actLeft =
      D.bimodule.actLeft ≫ (D.sheetWeight 1).inv := actRightBy_actLeft (D.actLeft_actAt 1) _
  simp only [outerWeight, Iso.trans_hom, Iso.symm_hom, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [e, reassoc_of% D.actLeft_leftWeight]

omit [IsIdempotentComplete C] in
/-- A map of the strands behind the first of a pipe and one linear on the first pass the action. -/
theorem actFirstLeft_outer {M M' N N' : C} {a : D.T ⟶ D.T}
    (ha : D.A ◁ a ≫ D.bimodule.actLeft = D.bimodule.actLeft ≫ a) (g : M ⊗ N ⟶ M' ⊗ N') :
    D.A ◁ (a ▷ M ▷ N ≫ (α_ D.T M N).hom ≫ D.T ◁ g ≫ (α_ D.T M' N').inv) ≫
        actFirstLeft (actFirstLeft D.bimodule.actLeft M') N' =
      actFirstLeft (actFirstLeft D.bimodule.actLeft M) N ≫
        a ▷ M ▷ N ≫ (α_ D.T M N).hom ≫ D.T ◁ g ≫ (α_ D.T M' N').inv := by
  have e : ∀ P Q : C, actFirstLeft (actFirstLeft D.bimodule.actLeft P) Q =
      D.A ◁ (α_ D.T P Q).hom ≫ actFirstLeft D.bimodule.actLeft (P ⊗ Q) ≫ (α_ D.T P Q).inv := by
    intro P Q; simp only [actFirstLeft]; monoidal
  have ha' := actFirstLeft_natural_fst ha (M ⊗ N)
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, e]
  rw [MonoidalCategory.whiskerLeft_inv_hom_assoc, reassoc_of% actFirstLeft_natural_snd]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, associator_naturality_left,
    MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% ha',
    associator_naturality_left_assoc, Iso.inv_hom_id_assoc]

/-- **The map of a segment to its pipe is left linear.** -/
theorem segmentMap_left :
    D.A ◁ segmentMap D S ≫ (pipeObject D S).bimodule.actLeft =
      actFirstLeft (actFirstLeft D.bimodule.actLeft (innerPipe D S)) (D.Tᘁ : C) ≫
        segmentMap D S := by
  have e : segmentMap D S = ((outerWeight D).hom ▷ innerPipe D S ▷ (D.Tᘁ : C) ≫
      (α_ D.T (innerPipe D S) (D.Tᘁ : C)).hom ≫ D.T ◁ (innerPipe D S ◁ (D.sheetWeight 0).invᘁ ≫
        (α_ (D.T ⊗ S) (D.Tᘁ : C) (D.Tᘁ : C)).hom ≫ (D.T ⊗ S) ◁ dualFlip D D.vertexBar ≫
          (α_ (D.T ⊗ S) (D.Tᘁ : C) (D.Tᘁ : C)).inv) ≫
        (α_ D.T (innerPipe D S) (D.Tᘁ : C)).inv) ≫ pipeProj D S := by
    simp only [segmentMap, segmentProj, onTail, MonoidalCategory.tensorHom_def]
    monoidal
  have key : ∀ {P Q R : C} {m : P ⟶ Q} {p : Q ⟶ R} {lP : D.A ⊗ P ⟶ P} {lQ : D.A ⊗ Q ⟶ Q}
      {lR : D.A ⊗ R ⟶ R}, D.A ◁ m ≫ lQ = lP ≫ m → D.A ◁ p ≫ lR = lQ ≫ p →
      D.A ◁ (m ≫ p) ≫ lR = lP ≫ m ≫ p := fun h₁ h₂ => by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, h₂, reassoc_of% h₁]
  rw [e]
  exact key (actFirstLeft_outer D (actLeft_outerWeight D) _) (pipeProj_left D S)

omit [IsIdempotentComplete C] in
/-- An inverse weight of a sheet on the dual line is right linear. -/
theorem dualActLeft_sheetWeightInv :
    (D.sheetWeight 0).invᘁ ▷ D.A ≫ dualActLeft D.bimodule.actLeft =
      dualActLeft D.bimodule.actLeft ≫ (D.sheetWeight 0).invᘁ := by
  have e : D.A ◁ (D.sheetWeight 0).inv ≫ D.bimodule.actLeft =
      D.bimodule.actLeft ≫ (D.sheetWeight 0).inv := actRightBy_actLeft (D.actLeft_actAt 0) _
  refine evaluation_hom_ext ?_
  simp only [comp_whiskerRight, Category.assoc]
  rw [rightAdjointMate_comp_evaluation, dualActLeft_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ (D.Tᘁ : C) ◁ (D.bimodule.actLeft ≫ (D.sheetWeight 0).inv) ≫
        ε_ D.T (D.Tᘁ : C) := by
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
        rightAdjointMate_comp_evaluation]
      monoidal
    _ = ((D.Tᘁ : C) ⊗ D.A) ◁ (D.sheetWeight 0).inv ≫ dualActLeft D.bimodule.actLeft ▷ D.T ≫
        ε_ D.T (D.Tᘁ : C) := by
      rw [← e, dualActLeft_evaluation]; monoidal
    _ = _ := by rw [whisker_exchange_assoc]

/-- **The map of a segment to its pipe is right linear.** -/
theorem segmentMap_right :
    segmentMap D S ▷ D.A ≫ (pipeObject D S).bimodule.actRight =
      actSecondRight (dualActLeft D.bimodule.actLeft) (D.T ⊗ innerPipe D S) ≫
        segmentMap D S := by
  have hf := (isCrossing_line D 0).left
  have hs := actSecondRight_natural_snd (dualFlip_actSecondRight D hf) (D.T ⊗ (D.T ⊗ S))
  have e : segmentMap D S = ((outerWeight D).hom ▷ innerPipe D S ▷ (D.Tᘁ : C) ≫
      (D.T ⊗ innerPipe D S) ◁ (D.sheetWeight 0).invᘁ ≫ (⊗𝟙).hom ≫
        (D.T ⊗ (D.T ⊗ S)) ◁ dualFlip D D.vertexBar ≫ (⊗𝟙).hom) ≫ pipeProj D S := by
    simp only [segmentMap, segmentProj, onTail, MonoidalCategory.tensorHom_def]
    monoidal
  have key : ∀ {P Q R : C} {m : P ⟶ Q} {p : Q ⟶ R} {rP : P ⊗ D.A ⟶ P} {rQ : Q ⊗ D.A ⟶ Q}
      {rR : R ⊗ D.A ⟶ R}, m ▷ D.A ≫ rQ = rP ≫ m → p ▷ D.A ≫ rR = rQ ≫ p →
      (m ≫ p) ▷ D.A ≫ rR = rP ≫ m ≫ p := fun h₁ h₂ => by
    rw [comp_whiskerRight, Category.assoc, h₂, reassoc_of% h₁]
  rw [e]
  refine key ?_ (pipeProj_right D S)
  refine key (actSecondRight_natural_fst _ _) (key (actSecondRight_natural_snd
    (dualActLeft_sheetWeightInv D) _) (key (rQ := actSecondRight
      (actSecondRight (dualActLeft D.bimodule.actLeft) (D.Tᘁ : C)) (D.T ⊗ (D.T ⊗ S))) ?_
        (key hs ?_)))
  · simp only [actSecondRight]; monoidal
  · simp only [actSecondRight]; monoidal

end FieldTheoryResults.Orbifold

end
