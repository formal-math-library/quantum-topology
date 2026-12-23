/-
The axioms on identity passes for the coherence cells of the 3-category of conformal nets.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Diagrams
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.PassCoherence
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Transformations
import Canon.FieldTheoryResults.Dicategory

/-!
# The axioms on identity passes

The coherence cells of the 3-category of conformal nets satisfy the axioms [D3-18], [D3-19] and
[D3-22] of a dicategory object with their variants: at explicit cells each diagram is an equation
between passes and values of vertical composition.

## Main results

* `FieldTheoryResults.ConformalNets.LawfulChoices.passCoherence`: the first two of these axioms.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open SectorObj (upperFunctor lowerFunctor)
open Dicategory

/-- A functor carries the inverse of an isomorphism to the inverse of its value. -/
theorem map_inv_of_map_hom {X Y : Type*} [Category X] [Category Y] (F : X ⥤ Y) {x y : X}
    (i : x ≅ y) {φ : F.obj x ≅ F.obj y} (h : F.map i.hom = φ.hom) : F.map i.inv = φ.inv :=
  congrArg Iso.inv (Iso.ext h : F.mapIso i = φ)

namespace LawfulChoices

variable (C : LawfulChoices)

/-- [D3-18] for nets. -/
theorem passL_id : Diagram.D3_18 C.transformations := by
  rintro ⟨A, B, D⟩
  refine agree_of_hom_eq ((glue_hom _ _).trans (Eq.trans ?_ (glue_hom _ _).symm))
  obtain ⟨eu, el⟩ := C.expandLeft_boundary (X := identityFunctor.obj A) (Y := ⟨A, B, D⟩) rfl
  obtain ⟨ku, kl, kv⟩ := C.op.vertMap_spec
    (Operations.expansionLeft (C.presentation (Defect.identity A) D)).hom
    (SectorHom.id ⟨A, B, C.op.comp (Defect.identity A) D, D, C.op.leftUnit D⟩)
    (congrArg (· ≫ 𝟙 _) el)
  exact C.leftPass_vacuum D (C.op.exists_isBottomUnit _).choose_spec
    (C.op.exists_isTopUnit _).choose_spec (ku.trans eu) kl kv

/-- The variant of [D3-18] for nets. -/
theorem passR_id : Diagram.D3_18_variant C.transformations := by
  rintro ⟨A, B, D⟩
  refine agree_of_hom_eq ((glue_hom _ _).trans (Eq.trans ?_ (glue_hom _ _).symm))
  obtain ⟨eu, el⟩ := C.expandRight_boundary (X := ⟨A, B, D⟩) (Y := identityFunctor.obj B) rfl
  obtain ⟨ku, kl, kv⟩ := C.op.vertMap_spec
    (Operations.expansionRight (C.presentation D (Defect.identity B))).hom
    (SectorHom.id ⟨A, B, C.op.comp D (Defect.identity B), D, C.op.rightUnit D⟩)
    (congrArg (· ≫ 𝟙 _) el)
  exact C.rightPass_vacuum D (C.op.exists_isBottomUnit _).choose_spec
    (C.op.exists_isTopUnit _).choose_spec (ku.trans eu) kl kv

/-- [D3-19] for nets. -/
theorem passL_comp : Diagram.D3_19 C.transformations := by
  rintro ⟨A, B, D, E, H⟩ ⟨A', B', E', F, L⟩ e
  cases e
  refine agree_of_hom_eq ((glue_hom_trans _ (glue_hom_trans _ (glue_hom_trans _
    (glue_hom_trans _ (glue_hom _ _))))).trans ?_)
  obtain ⟨hd, hd'⟩ := Operations.dewhiskerLeft_boundary H L
    (C.presentation (Defect.identity A) E)
  obtain ⟨hu, hl, -⟩ := C.leftPassIso_spec H
  obtain ⟨hu', hl', -⟩ := C.leftPassIso_spec L
  obtain ⟨k₁u, k₁l, k₁v⟩ := C.op.vertMap_spec
    (Operations.dewhiskerLeft H L (C.presentation (Defect.identity A) E)).hom
    (SectorHom.id ⟨A, B, C.op.comp (Defect.identity A) F, F, C.op.leftUnit F⟩)
    (congrArg (· ≫ 𝟙 _) hd')
  obtain ⟨k₂u, k₂l, k₂v⟩ := C.op.vertMap_spec
    (SectorHom.id ⟨A, B, _, _, C.op.whiskerLeft (Defect.identity A) H⟩) (C.leftPassIso L).hom
    (congrArg (𝟙 _ ≫ ·) hu'.symm)
  obtain ⟨k₃u, k₃l, k₃v⟩ := C.op.vertMap_spec (C.leftPassIso H).hom
    (SectorHom.id ⟨A, B, E, F, L⟩) (congrArg (· ≫ 𝟙 _) hl)
  exact C.leftPass_vertical H L (C.op.exists_isAssociatorIso _ _ _).choose_spec
    (C.op.exists_isAssociatorIso _ _ _).choose_spec (C.op.exists_isAssociatorIso _ _ _).choose_spec
    (k₁u.trans hd) k₁l k₁v k₂u (k₂l.trans hl') k₂v (k₃u.trans hu) k₃l k₃v

/-- The variant of [D3-19] for nets. -/
theorem passR_comp : Diagram.D3_19_variant C.transformations := by
  rintro ⟨A, B, D, E, H⟩ ⟨A', B', E', F, L⟩ e
  cases e
  refine agree_of_hom_eq ((glue_hom_trans _ (glue_hom_trans _ (glue_hom_trans _
    (glue_hom_trans _ (glue_hom _ _))))).trans ?_)
  obtain ⟨hd, hd'⟩ := Operations.dewhiskerRight_boundary H L
    (C.presentation E (Defect.identity B))
  obtain ⟨hu, hl, -⟩ := C.rightPassIso_spec H
  obtain ⟨hu', hl', -⟩ := C.rightPassIso_spec L
  obtain ⟨k₁u, k₁l, k₁v⟩ := C.op.vertMap_spec
    (Operations.dewhiskerRight H L (C.presentation E (Defect.identity B))).hom
    (SectorHom.id ⟨A, B, C.op.comp F (Defect.identity B), F, C.op.rightUnit F⟩)
    (congrArg (· ≫ 𝟙 _) hd')
  obtain ⟨k₂u, k₂l, k₂v⟩ := C.op.vertMap_spec
    (SectorHom.id ⟨A, B, _, _, C.op.whiskerRight H (Defect.identity B)⟩) (C.rightPassIso L).hom
    (congrArg (𝟙 _ ≫ ·) hu'.symm)
  obtain ⟨k₃u, k₃l, k₃v⟩ := C.op.vertMap_spec (C.rightPassIso H).hom
    (SectorHom.id ⟨A, B, E, F, L⟩) (congrArg (· ≫ 𝟙 _) hl)
  exact C.rightPass_vertical H L (C.op.exists_isAssociatorIso _ _ _).choose_spec
    (C.op.exists_isAssociatorIso _ _ _).choose_spec (C.op.exists_isAssociatorIso _ _ _).choose_spec
    (k₁u.trans hd) k₁l k₁v k₂u (k₂l.trans hl') k₂v (k₃u.trans hu) k₃l k₃v

/-- [D3-22] for nets. -/
theorem passL_whiskerR : Diagram.D3_22 C.transformations := by
  rintro ⟨A, B, D, E, H⟩ ⟨B', N, F⟩ e
  cases e
  refine agree_of_hom_eq ((glue_hom_trans _ (glue_hom _ _)).trans
    (Eq.trans ?_ (glue_hom_trans _ (glue_hom _ _)).symm))
  obtain ⟨hu, hl, -⟩ := C.leftPassIso_spec H
  obtain ⟨du, dl, -⟩ := C.leftExpansionIso_spec D F
  obtain ⟨eu, el, -⟩ := C.leftExpansionIso_spec E F
  obtain ⟨au, al⟩ := C.op.whiskerAssocMiddleIso_boundary (identityFunctor.obj A)
    ⟨A, B, D, E, H⟩ ⟨B, N, F⟩ rfl rfl
  obtain ⟨k₂u, k₂l, k₂v⟩ := C.op.vertMap_spec (C.leftExpansionIso D F).hom
    (SectorHom.id ⟨A, N, C.op.comp D F, C.op.comp E F, C.op.whiskerRight H F⟩)
    (congrArg (· ≫ 𝟙 _) dl)
  obtain ⟨k₃u, k₃l, k₃v⟩ := C.op.vertMap_spec
    (C.op.whiskerAssociator (Defect.identity A) H F).hom (C.leftExpansionIso E F).hom
    ((Category.comp_id _).trans (al.trans (eu.symm.trans (Category.id_comp _).symm)))
  exact C.leftPass_whiskerRight H F ((Category.comp_id _).trans
    ((congrArg DefectHom.tgt hu).trans (Category.id_comp (X := B) (Y := B) _).symm))
    (k₂u.trans du) k₂l k₂v (k₃u.trans au) (k₃l.trans el) k₃v

/-- The variant of [D3-22] for nets. -/
theorem passR_whiskerL : Diagram.D3_22_variant C.transformations := by
  rintro ⟨A, B, F⟩ ⟨B', N, D, E, H⟩ e
  cases e
  refine agree_of_hom_eq ((glue_hom_trans _ (glue_hom _ _)).trans
    (Eq.trans ?_ (glue_hom_trans _ (glue_hom _ _)).symm))
  obtain ⟨hu, hl, -⟩ := C.rightPassIso_spec H
  obtain ⟨du, dl, -⟩ := C.rightExpansionIso_spec F D
  obtain ⟨eu, el, -⟩ := C.rightExpansionIso_spec F E
  obtain ⟨au, al⟩ := C.op.whiskerAssocMiddleIso_boundary ⟨A, B, F⟩
    ⟨B, N, D, E, H⟩ (identityFunctor.obj N) rfl rfl
  obtain ⟨k₂u, k₂l, k₂v⟩ := C.op.vertMap_spec (C.rightExpansionIso F D).hom
    (SectorHom.id ⟨A, N, C.op.comp F D, C.op.comp F E, C.op.whiskerLeft F H⟩)
    (congrArg (· ≫ 𝟙 _) dl)
  obtain ⟨k₃u, k₃l, k₃v⟩ := C.op.vertMap_spec
    (C.op.whiskerAssociator F H (Defect.identity N)).inv (C.rightExpansionIso F E).hom
    ((Category.comp_id _).trans ((map_inv_of_map_hom _ _ al).trans
      (eu.symm.trans (Category.id_comp _).symm)))
  dsimp only [transformations, Choices.operations, Operations.whiskerLeftHom,
    Operations.whiskerLeftFunctor, Choices.passRight, Dicategory.Operations.mapLRight,
    Dicategory.Operations.mapL, Functor.mapIso_hom]
  exact C.rightPass_whiskerLeft F H ((Category.comp_id _).trans
    ((congrArg DefectHom.src hu).symm.trans (Category.id_comp (X := B) (Y := B) _).symm))
    (k₂u.trans du) k₂l k₂v (k₃u.trans (map_inv_of_map_hom _ _ au)) (k₃l.trans el) k₃v

/-- **The axioms on identity passes** hold for nets. -/
theorem passCoherence : PassCoherence C.transformations where
  passL_id := C.passL_id
  passR_id := C.passR_id
  passL_comp := C.passL_comp
  passR_comp := C.passR_comp

end LawfulChoices

end FieldTheoryResults.ConformalNets

end
