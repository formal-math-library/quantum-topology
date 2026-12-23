/-
The axioms on switches with identity 2-cells for the coherence cells of the 3-category of conformal
nets.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.PassAxioms
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.SwitchIdentityCoherence

/-!
# The axioms on switches with identity 2-cells

The coherence cells of the 3-category of conformal nets satisfy the axioms [D3-20] to [D3-22] of a
dicategory object with their variants.

## Main results

* `FieldTheoryResults.ConformalNets.LawfulChoices.switchIdentityCoherence`: these axioms.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open SectorObj (upperFunctor lowerFunctor)
open Dicategory

namespace LawfulChoices

variable (C : LawfulChoices)

/-- [D3-20] for nets. -/
theorem switch_leftId : Diagram.D3_20 C.transformations := by
  rintro ⟨A, B, D, D₂, H⟩ ⟨B', N, E⟩ e
  cases e
  refine agree_of_hom_eq ((glue_hom_trans _ (glue_hom_trans _ (glue_hom_trans _
    (glue_hom _ _)))).trans ?_)
  obtain ⟨hu, hl, -⟩ := C.rightPassIso_spec H
  obtain ⟨du, dl, -⟩ := C.flipIso_spec D E
  obtain ⟨eu, el, -⟩ := C.flipIso_spec D₂ E
  obtain ⟨au, al⟩ := Operations.whiskerAssocRightIso_boundary C.presentationFamily
    ⟨A, B, D, D₂, H⟩ (identityFunctor.obj B) ⟨B, N, E⟩ rfl rfl
  obtain ⟨m₁u, m₁l, m₁v⟩ := C.op.vertMap_spec
    (Operations.whiskerCompositeRight H (C.presentation (Defect.identity B) E)).inv
    (C.flipIso D₂ E).inv
    ((Category.comp_id _).trans ((map_inv_of_map_hom _ _ al).trans
      ((map_inv_of_map_hom _ _ eu).symm.trans (Category.id_comp _).symm)))
  obtain ⟨m₂u, m₂l, m₂v⟩ := C.op.vertMap_spec (C.flipIso D E).hom
    (SectorHom.id ⟨A, N, _, _, C.op.whiskerRight H E⟩) (congrArg (· ≫ 𝟙 _) dl)
  exact C.switch_leftIdentity H E ((Category.comp_id _).trans
    ((congrArg DefectHom.tgt hu).trans (Category.id_comp (X := B) (Y := B) _).symm))
    (m₁u.trans (map_inv_of_map_hom _ _ au))
    (m₁l.trans (map_inv_of_map_hom lowerFunctor (C.flipIso D₂ E) (φ := Iso.refl _) el)) m₁v
    (m₂u.trans du) m₂l m₂v

/-- The variant of [D3-20] for nets. -/
theorem switch_rightId : Diagram.D3_20_variant C.transformations := by
  rintro ⟨A, B, D⟩ ⟨B', N, E, E₂, L⟩ e
  cases e
  refine agree_of_hom_eq ((glue_hom_trans _ (glue_hom_trans _ (glue_hom_trans _
    (glue_hom _ _)))).trans ?_)
  obtain ⟨hu, hl, -⟩ := C.leftPassIso_spec L
  obtain ⟨du, dl, -⟩ := C.flipIso_spec D E
  obtain ⟨eu, el, -⟩ := C.flipIso_spec D E₂
  obtain ⟨au, al⟩ := Operations.whiskerAssocLeftIso_boundary C.presentationFamily
    ⟨A, B, D⟩ (identityFunctor.obj B) ⟨B, N, E, E₂, L⟩ rfl rfl
  obtain ⟨m₁u, m₁l, m₁v⟩ := C.op.vertMap_spec (C.flipIso D E).hom
    (SectorHom.id ⟨A, N, _, _, C.op.whiskerLeft D L⟩) (congrArg (· ≫ 𝟙 _) dl)
  obtain ⟨m₂u, m₂l, m₂v⟩ := C.op.vertMap_spec
    (Operations.whiskerCompositeLeft (C.presentation D (Defect.identity B)) L).inv
    (C.flipIso D E₂).inv
    ((Category.comp_id _).trans ((map_inv_of_map_hom _ _ al).trans
      ((map_inv_of_map_hom _ _ eu).symm.trans (Category.id_comp _).symm)))
  dsimp only [transformations, Choices.operations, Operations.whiskerLeftHom,
    Operations.whiskerLeftFunctor, Choices.passLeft, Dicategory.Operations.mapLRight,
    Dicategory.Operations.mapL, Functor.mapIso_hom]
  exact C.switch_rightIdentity D L ((Category.comp_id _).trans
    ((congrArg DefectHom.src
      (map_inv_of_map_hom upperFunctor (C.leftPassIso L) (φ := Iso.refl _) hu)).symm.trans
        (Category.id_comp (X := B) (Y := B) _).symm))
    (m₁u.trans du) m₁l m₁v (m₂u.trans (map_inv_of_map_hom _ _ au))
    (m₂l.trans (map_inv_of_map_hom lowerFunctor (C.flipIso D E₂) (φ := Iso.refl _) el)) m₂v

/-- [D3-21] for nets. -/
theorem switch_passR : Diagram.D3_21 C.transformations := by
  rintro ⟨A, B, D, D₂, H⟩ ⟨B', N, E⟩ e
  cases e
  refine agree_of_hom_eq ((glue_hom _ _).trans (Eq.trans ?_ (glue_hom _ _).symm))
  obtain ⟨du, dl, -⟩ := C.rightExpansionIso_spec D E
  obtain ⟨eu, el, -⟩ := C.rightExpansionIso_spec D₂ E
  obtain ⟨au, al⟩ := Operations.whiskerAssocRightIso_boundary C.presentationFamily
    ⟨A, B, D, D₂, H⟩ ⟨B, N, E⟩ (identityFunctor.obj N) rfl rfl
  obtain ⟨k₁u, k₁l, k₁v⟩ := C.op.vertMap_spec
    (Operations.whiskerCompositeRight H (C.presentation E (Defect.identity N))).inv
    (C.rightExpansionIso D₂ E).hom
    ((Category.comp_id _).trans ((map_inv_of_map_hom _ _ al).trans
      (eu.symm.trans (Category.id_comp _).symm)))
  obtain ⟨k₂u, k₂l, k₂v⟩ := C.op.vertMap_spec (C.rightExpansionIso D E).hom
    (SectorHom.id ⟨A, N, _, _, C.op.whiskerRight H E⟩) (congrArg (· ≫ 𝟙 _) dl)
  exact C.switch_rightPass H E (k₁u.trans (map_inv_of_map_hom _ _ au)) (k₁l.trans el) k₁v
    (k₂u.trans du) k₂l k₂v

/-- The variant of [D3-21] for nets. -/
theorem switch_passL : Diagram.D3_21_variant C.transformations := by
  rintro ⟨A, B, D⟩ ⟨B', N, E, E₂, L⟩ e
  cases e
  refine agree_of_hom_eq ((glue_hom_trans _ (glue_hom _ _)).trans ?_)
  obtain ⟨du, dl, -⟩ := C.leftExpansionIso_spec D E
  obtain ⟨eu, el, -⟩ := C.leftExpansionIso_spec D E₂
  obtain ⟨au, al⟩ := Operations.whiskerAssocLeftIso_boundary C.presentationFamily
    (identityFunctor.obj A) ⟨A, B, D⟩ ⟨B, N, E, E₂, L⟩ rfl rfl
  obtain ⟨k₁u, k₁l, k₁v⟩ := C.op.vertMap_spec
    (Operations.whiskerCompositeLeft (C.presentation (Defect.identity A) D) L).hom
    (C.leftExpansionIso D E₂).hom
    ((Category.comp_id _).trans (al.trans (eu.symm.trans (Category.id_comp _).symm)))
  obtain ⟨k₂u, k₂l, k₂v⟩ := C.op.vertMap_spec (C.leftExpansionIso D E).hom
    (SectorHom.id ⟨A, N, _, _, C.op.whiskerLeft D L⟩) (congrArg (· ≫ 𝟙 _) dl)
  exact C.switch_leftPass D L (k₁u.trans au) (k₁l.trans el) k₁v (k₂u.trans du) k₂l k₂v

/-- **The axioms on switches with identity 2-cells** hold for nets. -/
theorem switchIdentityCoherence : SwitchIdentityCoherence C.transformations where
  switch_leftId := C.switch_leftId
  switch_rightId := C.switch_rightId
  switch_passR := C.switch_passR
  switch_passL := C.switch_passL
  passL_whiskerR := C.passL_whiskerR
  passR_whiskerL := C.passR_whiskerL

end LawfulChoices

end FieldTheoryResults.ConformalNets

end
