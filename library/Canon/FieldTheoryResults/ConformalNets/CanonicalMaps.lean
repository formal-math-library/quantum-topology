/-
Canonical maps between composites of sectors.
-/
import Canon.FieldTheoryResults.ConformalNets.VacuumFusion

/-!
# Canonical maps between composites of sectors

For chosen fusions and vacuum sectors the unitors and the associator of vertical fusion, and the
vertical identity expansion, are maps between composite sectors. Here we say when given morphisms
of sectors are these.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsTopUnitMap`, `FieldTheoryResults.ConformalNets.IsBottomUnitMap`: the unitors.
* `FieldTheoryResults.ConformalNets.IsFusionAssociatorMap`: the associator of vertical fusion.
* `FieldTheoryResults.ConformalNets.IsVacuumExpansion`: the expansions of a fusion of vacuum sectors.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

section Maps

variable (O : Operations) {A B C : FiniteNet}

/-- `f` is the top identity of the sector `H`: over the identities of both defects, on the Connes
fusion of a vacuum sector with `H` it is the unitor.

See more: bdh-conformal-nets-iv p.17 -/
def IsTopUnitMap {D E : Defect A B} (H : DefectSector D E)
    (f : (⟨A, B, D, E, O.vertical (O.vacuum D) H⟩ : SectorObj) ⟶ ⟨A, B, D, E, H⟩) : Prop :=
  SectorObj.upperFunctor.map f = 𝟙 (⟨A, B, D⟩ : DefectObj) ∧
    SectorObj.lowerFunctor.map f = 𝟙 (⟨A, B, E⟩ : DefectObj) ∧
    IsTopIdentity (Y := H.sector.toBimodule) (O.vacuumIso D)
      (O.verticalFusion (O.vacuum D) H).product
      (f.toCLM ∘L ((O.verticalFusion (O.vacuum D) H).iso.toContinuousLinearEquiv :
        _ →L[ℂ] (O.vertical (O.vacuum D) H).sector.space))

/-- `f` is the bottom identity of the sector `H`: over the identities of both defects, on the
Connes fusion of `H` with a vacuum sector it is the unitor.

See more: bdh-conformal-nets-iv p.17 -/
def IsBottomUnitMap {D E : Defect A B} (H : DefectSector D E)
    (f : (⟨A, B, D, E, O.vertical H (O.vacuum E)⟩ : SectorObj) ⟶ ⟨A, B, D, E, H⟩) : Prop :=
  SectorObj.upperFunctor.map f = 𝟙 (⟨A, B, D⟩ : DefectObj) ∧
    SectorObj.lowerFunctor.map f = 𝟙 (⟨A, B, E⟩ : DefectObj) ∧
    IsBottomIdentity (X := H.sector.toBimodule) (O.vacuumIso E)
      (O.verticalFusion H (O.vacuum E)).product
      (f.toCLM ∘L ((O.verticalFusion H (O.vacuum E)).iso.toContinuousLinearEquiv :
        _ →L[ℂ] (O.vertical H (O.vacuum E)).sector.space))

/-- `f` is the associator of vertical fusion of three sectors, over the identities of the two
outer defects.

See more: bdh-conformal-nets-iv p.17 -/
def IsFusionAssociatorMap {D E F G : Defect A B} (H : DefectSector D E) (K : DefectSector E F)
    (L : DefectSector F G)
    (f : (⟨A, B, D, G, O.vertical (O.vertical H K) L⟩ : SectorObj) ⟶
      ⟨A, B, D, G, O.vertical H (O.vertical K L)⟩) : Prop :=
  SectorObj.upperFunctor.map f = 𝟙 (⟨A, B, D⟩ : DefectObj) ∧
    SectorObj.lowerFunctor.map f = 𝟙 (⟨A, B, G⟩ : DefectObj) ∧
    IsVerticalAssociator (V := (O.vertical H K).sector.toBimodule)
      (V' := (O.vertical K L).sector.toBimodule) (O.verticalFusion H K).product
      (O.verticalFusion H K).iso (O.verticalFusion K L).product (O.verticalFusion K L).iso
      (O.verticalFusion (O.vertical H K) L).product (O.verticalFusion H (O.vertical K L)).product
      (((O.verticalFusion H (O.vertical K L)).iso.symm.toContinuousLinearEquiv :
          (O.vertical H (O.vertical K L)).sector.space →L[ℂ] _) ∘L f.toCLM ∘L
        ((O.verticalFusion (O.vertical H K) L).iso.toContinuousLinearEquiv :
          _ →L[ℂ] (O.vertical (O.vertical H K) L).sector.space))

/-- `f` and `g` are the right and the left vertical identity expansion at the defects `D` and `E`:
they coincide, and both are the `1 ⊠ 1` isomorphism. It is defined on the fusion of the vacuum
sectors of `D` and `E`, which is both the right whisker of the first and the left whisker of the
second.

See more: bdh-conformal-nets-iv p.18 -/
def IsVacuumExpansion (Ω : VacuumFusion O) (D : Defect A B) (E : Defect B C)
    (f : (⟨A, C, O.comp D E, O.comp D E, O.whiskerRight (O.vacuum D) E⟩ : SectorObj) ⟶
      ⟨A, C, O.comp D E, O.comp D E, O.vacuum (O.comp D E)⟩)
    (g : (⟨A, C, O.comp D E, O.comp D E, O.whiskerLeft D (O.vacuum E)⟩ : SectorObj) ⟶
      ⟨A, C, O.comp D E, O.comp D E, O.vacuum (O.comp D E)⟩) : Prop :=
  f = Ω.hom D E ∧ g = Ω.hom D E

end Maps

end FieldTheoryResults.ConformalNets
