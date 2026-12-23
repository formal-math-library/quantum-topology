/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Coproduct
import Canon.Lemmas.ClassicalLanglands.DModule.Coherent
import Canon.Lemmas.ClassicalLanglands.DModule.Exact

/-!
# Modules of finite presentation over differential operators

A sheaf of left modules over the sheaf `D_X` of differential operators of a smooth scheme over a
field of characteristic zero that is locally a cokernel of a map `D_X^m ⟶ D_X^n` is quasi-coherent
over `O_X`, because `D_X` is.

## Main results

* `SheafOfModules.preservesFiniteColimits_restrictScalars`: restriction of scalars is exact.
* `ClassicalLanglands.isQuasicoherentDModule_of_isFinitePresentation`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits Opposite TopologicalSpace

namespace SheafOfModules

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {R S : Sheaf J RingCat.{u}}
  (φ : R ⟶ S)

/-- Restriction of scalars along a map of sheaves of rings preserves finite colimits. -/
theorem preservesFiniteColimits_restrictScalars :
    PreservesFiniteColimits (restrictScalars.{u} φ) := by
  have : PreservesFiniteLimits (restrictScalars.{u} φ ⋙ toSheaf R) :=
    inferInstanceAs (PreservesFiniteLimits (toSheaf S))
  have : PreservesFiniteLimits (restrictScalars.{u} φ) :=
    ⟨fun _ _ _ ↦ preservesLimitsOfShape_of_reflects_of_preserves _ (toSheaf R)⟩
  have : (restrictScalars.{u} φ).PreservesEpimorphisms :=
    ⟨fun g _ ↦
      have : Epi ((toSheaf R).map ((restrictScalars.{u} φ).map g)) :=
        Scheme.Modules.epi_toSheaf_map S g
      (toSheaf R).epi_of_epi_map this⟩
  have : (restrictScalars.{u} φ).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  exact Functor.preservesFiniteColimits_of_preservesHomology _

end SheafOfModules

namespace ClassicalLanglands

section Restriction

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- The `O`-module on an open subscheme underlying a module over the operators on the opens inside
it. -/
def toOpenModules (U : X.left.Opens) :
    SheafOfModules.{u} ((differentialOperatorSheaf X).over U) ⥤ U.toScheme.Modules :=
  SheafOfModules.restrictScalars
    (((Opens.grothendieckTopology X.left).overPullback RingCat.{u} U).map
      (structureToDifferentialOperatorSheaf X)) ⋙ (Scheme.Modules.overEquiv U).functor

/-- This functor is exact. -/
theorem preservesFiniteColimits_toOpenModules (U : X.left.Opens) :
    PreservesFiniteColimits (toOpenModules U) :=
  have := SheafOfModules.preservesFiniteColimits_restrictScalars
    (((Opens.grothendieckTopology X.left).overPullback RingCat.{u} U).map
      (structureToDifferentialOperatorSheaf X))
  comp_preservesFiniteColimits _ _

/-- The restriction of a module to an open. -/
def toOpenModulesIso (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (U : X.left.Opens) :
    (toOpenModules U).obj (M.over U) ≅ ((forgetAction X).obj M).restrict U.ι :=
  (Scheme.Modules.overFunctorEquiv U).app ((forgetAction X).obj M)

end Restriction

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- A free module of finite rank over the operators on the opens inside `U` is quasi-coherent. -/
theorem isQuasicoherent_toOpenModules_free [Smooth X.hom] (U : X.left.Opens) (I : Type u)
    [Finite I] : ((toOpenModules U).obj (SheafOfModules.free I)).IsQuasicoherent := by
  have := preservesFiniteColimits_toOpenModules U
  have : ((forgetAction X).obj
      (SheafOfModules.unit (differentialOperatorSheaf X))).IsQuasicoherent :=
    isQuasicoherentDModule_unit
  have : ((toOpenModules U).obj
      (SheafOfModules.unit ((differentialOperatorSheaf X).over U))).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent.{u} U.toScheme.ringCatSheaf).prop_of_iso
      (toOpenModulesIso (SheafOfModules.unit (differentialOperatorSheaf X)) U).symm inferInstance
  exact (SheafOfModules.isQuasicoherent.{u} U.toScheme.ringCatSheaf).prop_of_iso
    (PreservesCoproduct.iso (toOpenModules U) fun _ : I =>
      SheafOfModules.unit ((differentialOperatorSheaf X).over U)).symm
    (Scheme.Modules.isQuasicoherent_sigma _)

/-- A module over the operators on the opens inside `U` with a finite presentation is
quasi-coherent. -/
theorem isQuasicoherent_toOpenModules [Smooth X.hom] {U : X.left.Opens}
    {N : SheafOfModules.{u} ((differentialOperatorSheaf X).over U)} (P : N.Presentation)
    [hP : P.IsFinite] : ((toOpenModules U).obj N).IsQuasicoherent := by
  have := preservesFiniteColimits_toOpenModules U
  have := hP.isFiniteType_generators.finite
  have := hP.isFiniteType_relations.finite
  have := isQuasicoherent_toOpenModules_free U P.relations.I
  have := isQuasicoherent_toOpenModules_free U P.generators.I
  let f := (SheafOfModules.freeHomEquiv _).symm P.relations.s ≫ kernel.ι P.generators.π
  exact (SheafOfModules.isQuasicoherent.{u} U.toScheme.ringCatSheaf).prop_of_iso
    ((PreservesCokernel.iso (toOpenModules U) f).symm ≪≫
      (toOpenModules U).mapIso ((cokernelIsCokernel f).coconePointUniqueUpToIso P.isColimit))
    (Scheme.Modules.isQuasicoherent_cokernel ((toOpenModules U).map f))

/-- A module that is quasi-coherent on an open is so on the spectrum of a smaller affine open. -/
theorem isQuasicoherent_restrict_fromSpec_of_le {Y : Scheme.{u}} (N : Y.Modules) {U W : Y.Opens}
    (hU : IsAffineOpen U) (h : U ≤ W) [(N.restrict W.ι).IsQuasicoherent] :
    (N.restrict hU.fromSpec).IsQuasicoherent := by
  let v := hU.isoSpec.inv ≫ Y.homOfLE h
  have hv : v ≫ W.ι = hU.fromSpec := by
    rw [Category.assoc, Y.homOfLE_ι, hU.isoSpec_inv_ι]
  exact (SheafOfModules.isQuasicoherent.{u} (Spec Γ(Y, U)).ringCatSheaf).prop_of_iso
    (((Scheme.Modules.restrictFunctorComp v W.ι).app N).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr hv).app N)
    (inferInstanceAs ((N.restrict W.ι).restrict v).IsQuasicoherent)

/-- A module of finite presentation over the sheaf of differential operators on a smooth scheme over
a field of characteristic zero is quasi-coherent. -/
theorem isQuasicoherentDModule_of_isFinitePresentation [Smooth X.hom]
    [hM : SheafOfModules.IsFinitePresentation.{u} M] : isQuasicoherentDModule X M := by
  obtain ⟨σ, hσ⟩ := hM.exists_quasicoherentData
  have hcov := (Opens.coversTop_iff _ _).1 σ.coversTop
  have h (x : X.left) : ∃ (U : X.left.Opens) (hU : IsAffineOpen U), x ∈ U ∧
      (((forgetAction X).obj M).restrict hU.fromSpec).IsQuasicoherent := by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcov.ge (Set.mem_univ x))
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUW⟩ :=
      X.left.isBasis_affineOpens.exists_subset_of_mem_open hi (σ.X i).2
    have := hσ.isFinite_presentation i
    let W : X.left.Opens := σ.X i
    have : (((forgetAction X).obj M).restrict W.ι).IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent.{u} W.toScheme.ringCatSheaf).prop_of_iso
        (toOpenModulesIso M W) (isQuasicoherent_toOpenModules (σ.presentation i))
    exact ⟨U, hU, hxU, isQuasicoherent_restrict_fromSpec_of_le _ hU (W := W) hUW⟩
  choose U hU hx hq using h
  exact Scheme.Modules.isQuasicoherent_of_affineOpens _ U hU
    (top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ⟨x, hx x⟩)

end ClassicalLanglands
