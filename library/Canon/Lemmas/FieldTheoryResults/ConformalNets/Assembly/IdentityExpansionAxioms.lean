/-
The axioms on swaps, flips and identity expansions for the coherence cells of the 3-category of
conformal nets.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.IdentityExpansionCoherence
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.PassAxioms
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.PassSwapCoherence

/-!
# The axioms on swaps, flips and identity expansions

The coherence cells of the 3-category of conformal nets satisfy the axioms [D3-23] to [D3-26] of a
dicategory object with their variants.

## Main results

* `FieldTheoryResults.ConformalNets.LawfulChoices.identityExpansionCoherence`: these axioms.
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

/-- [D3-23] for nets. -/
theorem passL_swapAxiom : Diagram.D3_23 C.transformations := by
  rintro ⟨A, B, D⟩
  refine agree_of_hom_eq ((glue_hom_trans _ (glue_hom _ _)).trans ?_)
  obtain ⟨fu, fl, -⟩ := C.flipIso_spec (Defect.identity A) D
  obtain ⟨eu, el, -⟩ := C.leftExpansionIso_spec (Defect.identity A) D
  obtain ⟨su, sl, -⟩ := C.swapIso_spec A
  obtain ⟨su', sl'⟩ := map_inv_boundary _ su sl
  have w : SectorHom.tgt (C.swapIso A).inv ≫ eqToHom (rfl : A = A) =
      eqToHom (rfl : A = A) ≫ DefectHom.src (𝟙 (⟨A, B, D⟩ : DefectObj)) :=
    (Category.comp_id _).trans
      ((congrArg DefectHom.tgt su').trans (Category.id_comp (X := A) (Y := A) _).symm)
  obtain ⟨h₁, h₂, -⟩ := C.op.whiskerRightMap_id_spec
    (H := C.op.rightUnit (Defect.identity A)) (H' := C.op.leftUnit (Defect.identity A))
    (C.swapIso A).inv D su' sl' rfl w
  have fu' : upperFunctor.map (C.flipIso (Defect.identity A) D).inv =
      (C.op.compAssociator (Defect.identity A) (Defect.identity A) D).inv :=
    map_inv_of_map_hom upperFunctor (C.flipIso (Defect.identity A) D) fu
  have fl' : lowerFunctor.map (C.flipIso (Defect.identity A) D).inv = 𝟙 _ :=
    map_inv_of_map_hom lowerFunctor (C.flipIso (Defect.identity A) D) (φ := Iso.refl _) fl
  obtain ⟨k₁u, k₁l, k₁v⟩ := C.op.vertMap_spec (C.flipIso (Defect.identity A) D).inv
    (SectorHom.id ⟨A, B, C.op.comp (Defect.identity A) D, D, C.op.leftUnit D⟩)
    (congrArg (· ≫ 𝟙 _) fl')
  obtain ⟨k₂u, k₂l, k₂v⟩ := C.op.vertMap_spec
    (C.op.whiskerRightMap (H := C.op.rightUnitObj ⟨A, A, Defect.identity A⟩)
      (H' := C.op.leftUnitObj ⟨A, A, Defect.identity A⟩)
      (Y := ⟨A, B, D⟩) (Y' := ⟨A, B, D⟩) rfl rfl (C.swapIso A).inv (𝟙 _) w)
    (SectorHom.id ⟨A, B, C.op.comp (Defect.identity A) D, D, C.op.leftUnit D⟩)
    (congrArg (· ≫ 𝟙 _) h₂.eq_id)
  obtain ⟨k₃u, k₃l, k₃v⟩ := C.op.vertMap_spec (C.leftExpansionIso (Defect.identity A) D).hom
    (SectorHom.id ⟨A, B, C.op.comp (Defect.identity A) D, D, C.op.leftUnit D⟩)
    (congrArg (· ≫ 𝟙 _) el)
  exact C.leftPass_swap D w (k₁u.trans fu') k₁l k₁v (k₂u.trans h₁.eq_id) k₂l k₂v
    (k₃u.trans eu) k₃l k₃v

/-- The variant of [D3-23] for nets. -/
theorem passR_swapAxiom : Diagram.D3_23_variant C.transformations := by
  rintro ⟨A, B, D⟩
  refine agree_of_hom_eq ((glue_hom_trans _ (glue_hom _ _)).trans ?_)
  obtain ⟨fu, fl, -⟩ := C.flipIso_spec D (Defect.identity B)
  obtain ⟨eu, el, -⟩ := C.rightExpansionIso_spec D (Defect.identity B)
  obtain ⟨su, sl, -⟩ := C.swapIso_spec B
  have w : DefectHom.tgt (𝟙 (⟨A, B, D⟩ : DefectObj)) ≫ eqToHom (rfl : B = B) =
      eqToHom (rfl : B = B) ≫ SectorHom.src (C.swapIso B).hom :=
    (Category.comp_id _).trans
      ((congrArg DefectHom.src su).symm.trans (Category.id_comp (X := B) (Y := B) _).symm)
  obtain ⟨h₁, h₂, -⟩ := C.op.whiskerLeftMap_id_spec D
    (K := C.op.leftUnit (Defect.identity B)) (K' := C.op.rightUnit (Defect.identity B))
    (C.swapIso B).hom su sl rfl w
  obtain ⟨k₁u, k₁l, k₁v⟩ := C.op.vertMap_spec (C.flipIso D (Defect.identity B)).hom
    (SectorHom.id ⟨A, B, C.op.comp D (Defect.identity B), D, C.op.rightUnit D⟩)
    (congrArg (· ≫ 𝟙 _) fl)
  obtain ⟨k₂u, k₂l, k₂v⟩ := C.op.vertMap_spec
    (C.op.whiskerLeftMap (Y := ⟨A, B, D⟩) (Y' := ⟨A, B, D⟩)
      (H := C.op.leftUnitObj ⟨B, B, Defect.identity B⟩)
      (H' := C.op.rightUnitObj ⟨B, B, Defect.identity B⟩) rfl rfl (𝟙 _) (C.swapIso B).hom w)
    (SectorHom.id ⟨A, B, C.op.comp D (Defect.identity B), D, C.op.rightUnit D⟩)
    (congrArg (· ≫ 𝟙 _) h₂.eq_id)
  obtain ⟨k₃u, k₃l, k₃v⟩ := C.op.vertMap_spec (C.rightExpansionIso D (Defect.identity B)).hom
    (SectorHom.id ⟨A, B, C.op.comp D (Defect.identity B), D, C.op.rightUnit D⟩)
    (congrArg (· ≫ 𝟙 _) el)
  exact C.rightPass_swap D w (k₁u.trans fu) k₁l k₁v (k₂u.trans h₁.eq_id) k₂l k₂v
    (k₃u.trans eu) k₃l k₃v

/-- [D3-24] for nets. -/
theorem passL_passR : Diagram.D3_24 C.transformations := by
  rintro ⟨A, B, D⟩
  refine agree_of_hom_eq ((glue_hom_trans _ (glue_hom _ _)).trans ?_)
  obtain ⟨lu, ll, -⟩ := C.leftExpansionIso_spec D (Defect.identity B)
  obtain ⟨ru, rl, -⟩ := C.rightExpansionIso_spec (Defect.identity A) D
  have ll' : lowerFunctor.map (C.leftExpansionIso D (Defect.identity B)).inv = 𝟙 _ :=
    map_inv_of_map_hom lowerFunctor (C.leftExpansionIso D (Defect.identity B))
      (φ := Iso.refl _) ll
  obtain ⟨kLu, kLl, kLv⟩ := C.op.vertMap_spec (C.leftExpansionIso D (Defect.identity B)).inv
    (SectorHom.id ⟨A, B, C.op.comp D (Defect.identity B), D, C.op.rightUnit D⟩)
    (congrArg (· ≫ 𝟙 _) ll')
  obtain ⟨kRu, kRl, kRv⟩ := C.op.vertMap_spec (C.rightExpansionIso (Defect.identity A) D).hom
    (SectorHom.id ⟨A, B, C.op.comp (Defect.identity A) D, D, C.op.leftUnit D⟩)
    (congrArg (· ≫ 𝟙 _) rl)
  exact C.leftPass_rightPass D
    (kLu.trans (map_inv_of_map_hom upperFunctor (C.leftExpansionIso D (Defect.identity B)) lu))
    kLl kLv (kRu.trans ru) kRl kRv

/-- [D3-25] for nets. -/
theorem idExpandL_assocAxiom : Diagram.D3_25 C.transformations := by
  rintro ⟨A, B, D⟩ ⟨B', N, E⟩ ⟨N', P, F⟩ e e'
  cases e
  cases e'
  refine agree_of_hom_eq ((glue_hom_trans _ (glue_hom _ _)).trans
    (Eq.trans ?_ (glue_hom _ _).symm))
  exact C.idExpandLeft_assoc D E F ((Category.comp_id _).trans
    ((congrArg DefectHom.tgt (C.leftExpansionIso_spec D E).1).trans
      (Category.id_comp (X := N) (Y := N) _).symm))

/-- The variant of [D3-25] for nets. -/
theorem idExpandR_assocAxiom : Diagram.D3_25_variant C.transformations := by
  rintro ⟨A, B, D⟩ ⟨B', N, E⟩ ⟨N', P, F⟩ e e'
  cases e
  cases e'
  refine agree_of_hom_eq ((glue_hom_trans _ (glue_hom _ _)).trans
    (Eq.trans ?_ (glue_hom _ _).symm))
  exact C.idExpandRight_assoc D E F ((Category.comp_id _).trans
    (((congrArg DefectHom.src (C.rightExpansionIso_spec E F).1).trans
      (C.op.compAssociator_inv_boundary E F (Defect.identity P)).1).symm.trans
        (Category.id_comp (X := B) (Y := B) _).symm))

/-- [D3-26] for nets. -/
theorem flip_assocLeftAxiom : Diagram.D3_26 C.transformations := by
  rintro ⟨A, B, D⟩ ⟨B', N, E⟩ ⟨N', P, F⟩ e e'
  cases e
  cases e'
  refine agree_of_hom_eq ((glue_hom_trans _ (glue_hom _ _)).trans
    (Eq.trans ?_ (glue_hom _ _).symm))
  exact C.flip_assoc_expandLeft D E F ((Category.comp_id _).trans
    ((congrArg DefectHom.tgt (C.flipIso_spec D E).1).trans
      (Category.id_comp (X := N) (Y := N) _).symm))
    ((Category.comp_id _).trans
      ((congrArg DefectHom.src (C.leftExpansionIso_spec E F).1).symm.trans
        (Category.id_comp (X := B) (Y := B) _).symm))

/-- The variant of [D3-26] for nets. -/
theorem flip_assocRightAxiom : Diagram.D3_26_variant C.transformations := by
  rintro ⟨A, B, D⟩ ⟨B', N, E⟩ ⟨N', P, F⟩ e e'
  cases e
  cases e'
  refine agree_of_hom_eq ((glue_hom_trans _ (glue_hom _ _)).trans
    (Eq.trans ?_ (glue_hom _ _).symm))
  exact C.flip_assoc_expandRight D E F ((Category.comp_id _).trans
    (((congrArg DefectHom.tgt (C.rightExpansionIso_spec D E).1).trans
      (C.op.compAssociator_inv_boundary D E (Defect.identity N)).2).trans
      (Category.id_comp (X := N) (Y := N) _).symm))
    ((Category.comp_id _).trans
      ((congrArg DefectHom.src (C.flipIso_spec E F).1).symm.trans
        (Category.id_comp (X := B) (Y := B) _).symm))

/-- **The axioms on swaps, flips and identity expansions** hold for nets. -/
theorem identityExpansionCoherence : IdentityExpansionCoherence C.transformations where
  passL_swap := C.passL_swapAxiom
  passR_swap := C.passR_swapAxiom
  passL_passR := C.passL_passR
  idExpandL_assoc := C.idExpandL_assocAxiom
  idExpandR_assoc := C.idExpandR_assocAxiom
  flip_assoc_left := C.flip_assocLeftAxiom
  flip_assoc_right := C.flip_assocRightAxiom

end LawfulChoices

end FieldTheoryResults.ConformalNets

end
