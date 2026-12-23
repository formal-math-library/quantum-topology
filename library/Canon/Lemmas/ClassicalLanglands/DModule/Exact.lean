/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.Holonomic
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Exact
import Canon.Lemmas.ClassicalLanglands.FlasqueModules
import Mathlib.CategoryTheory.Abelian.Subcategory

/-!
# Exact sequences of quasi-coherent D-modules

Forgetting the action of `D_X` is exact, so quasi-coherent left `D_X`-modules form an abelian
subcategory of all left `D_X`-modules and their sections on affine opens are exact.

## Main results

* `ClassicalLanglands.preservesFiniteColimits_forgetAction`: forgetting the action is exact.
* `ClassicalLanglands.exact_sections_of_shortExact`: sections on an affine open are exact.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits Opposite TopologicalSpace

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- Forgetting the action is additive. -/
instance additive_forgetAction : (forgetAction X).Additive where
  map_add := rfl

/-- Forgetting the action preserves finite limits. -/
instance preservesFiniteLimits_forgetAction : PreservesFiniteLimits (forgetAction X) :=
  haveI : PreservesFiniteLimits (forgetAction X ⋙ Scheme.Modules.toAbSheaf) :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.toSheaf (differentialOperatorSheaf X)))
  haveI : ReflectsFiniteLimits (Scheme.Modules.toAbSheaf (X := X.left)) :=
    inferInstanceAs (ReflectsFiniteLimits (SheafOfModules.toSheaf X.left.ringCatSheaf))
  ⟨fun _ _ _ => preservesLimitsOfShape_of_reflects_of_preserves (forgetAction X)
    (Scheme.Modules.toAbSheaf (X := X.left))⟩

/-- Forgetting the action preserves epimorphisms. -/
instance preservesEpimorphisms_forgetAction : (forgetAction X).PreservesEpimorphisms where
  preserves g _ :=
    haveI : (Scheme.Modules.toAbSheaf (X := X.left)).Faithful :=
      inferInstanceAs (SheafOfModules.toSheaf X.left.ringCatSheaf).Faithful
    haveI : Epi ((Scheme.Modules.toAbSheaf (X := X.left)).map ((forgetAction X).map g)) :=
      Scheme.Modules.epi_toSheaf_map (differentialOperatorSheaf X) g
    (Scheme.Modules.toAbSheaf (X := X.left)).epi_of_epi_map ‹_›

/-- Forgetting the action preserves finite colimits. -/
instance preservesFiniteColimits_forgetAction : PreservesFiniteColimits (forgetAction X) :=
  haveI : (forgetAction X).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  Functor.preservesFiniteColimits_of_preservesHomology _

instance isClosedUnderIsomorphisms_isQuasicoherentDModule :
    (isQuasicoherentDModule X).IsClosedUnderIsomorphisms where
  of_iso e h := (SheafOfModules.isQuasicoherent.{u} X.left.ringCatSheaf).prop_of_iso
    ((forgetAction X).mapIso e) h

instance containsZero_isQuasicoherentDModule : (isQuasicoherentDModule X).ContainsZero := by
  obtain ⟨M, hM⟩ : ∃ M : SheafOfModules.{u} (differentialOperatorSheaf X),
      isQuasicoherentDModule X M := ⟨_, (DModule.structureSheaf X).property⟩
  have : ((forgetAction X).obj M).IsQuasicoherent := hM
  refine ⟨⟨kernel (𝟙 M), isZero_kernel_of_mono _, ?_⟩⟩
  exact (SheafOfModules.isQuasicoherent.{u} X.left.ringCatSheaf).prop_of_iso
    (PreservesKernel.iso (forgetAction X) (𝟙 M)).symm (Scheme.Modules.isQuasicoherent_kernel _)

/-- Kernels of maps of quasi-coherent `D_X`-modules are quasi-coherent. -/
theorem isQuasicoherentDModule_kernel {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (f : M ⟶ N) (hM : isQuasicoherentDModule X M) (hN : isQuasicoherentDModule X N) :
    isQuasicoherentDModule X (kernel f) :=
  haveI : ((forgetAction X).obj M).IsQuasicoherent := hM
  haveI : ((forgetAction X).obj N).IsQuasicoherent := hN
  (SheafOfModules.isQuasicoherent.{u} X.left.ringCatSheaf).prop_of_iso
    (PreservesKernel.iso (forgetAction X) f).symm (Scheme.Modules.isQuasicoherent_kernel _)

/-- Cokernels of maps of quasi-coherent `D_X`-modules are quasi-coherent. -/
theorem isQuasicoherentDModule_cokernel {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (f : M ⟶ N) (hM : isQuasicoherentDModule X M) (hN : isQuasicoherentDModule X N) :
    isQuasicoherentDModule X (cokernel f) :=
  haveI : ((forgetAction X).obj M).IsQuasicoherent := hM
  haveI : ((forgetAction X).obj N).IsQuasicoherent := hN
  (SheafOfModules.isQuasicoherent.{u} X.left.ringCatSheaf).prop_of_iso
    (PreservesCokernel.iso (forgetAction X) f).symm (Scheme.Modules.isQuasicoherent_cokernel _)

instance isClosedUnderKernels_isQuasicoherentDModule :
    (isQuasicoherentDModule X).IsClosedUnderKernels := by
  constructor
  rintro _ ⟨f, c, hc, hM, hN⟩
  exact (isQuasicoherentDModule X).prop_of_iso
    ((kernelIsKernel f).conePointUniqueUpToIso hc) (isQuasicoherentDModule_kernel f hM hN)

instance isClosedUnderCokernels_isQuasicoherentDModule :
    (isQuasicoherentDModule X).IsClosedUnderCokernels := by
  constructor
  rintro _ ⟨f, c, hc, hM, hN⟩
  exact (isQuasicoherentDModule X).prop_of_iso
    ((cokernelIsCokernel f).coconePointUniqueUpToIso hc) (isQuasicoherentDModule_cokernel f hM hN)

instance isClosedUnderFiniteProducts_isQuasicoherentDModule :
    (isQuasicoherentDModule X).IsClosedUnderFiniteProducts := by
  refine ⟨fun J _ => ?_⟩
  constructor
  rintro _ ⟨p⟩
  obtain ⟨e⟩ : Nonempty (Discrete J ≃ ULift.{u} J) := ⟨discreteEquiv.trans Equiv.ulift.symm⟩
  let P : ULift.{u} J → X.left.Modules := fun j => (forgetAction X).obj (p.diag.obj ⟨j.down⟩)
  have (j : ULift.{u} J) : (P j).IsQuasicoherent := p.prop_diag_obj ⟨j.down⟩
  have h := Scheme.Modules.isQuasicoherent_pi P
  let p' := isLimitOfPreserves (forgetAction X) p.isLimit
  let hP : IsLimit ((Cone.whisker (Discrete.equivalence Equiv.ulift).functor
      ((forgetAction X).mapCone p.toLimitPresentation.cone))) :=
    p'.whiskerEquivalence (Discrete.equivalence Equiv.ulift)
  refine (SheafOfModules.isQuasicoherent.{u} X.left.ringCatSheaf).prop_of_iso
    (IsLimit.conePointsIsoOfNatIso (limit.isLimit (Discrete.functor P)) hP
      (Discrete.natIso fun j => Iso.refl _)) h

/-- Monomorphisms of quasi-coherent `D_X`-modules are monomorphisms of `D_X`-modules. -/
instance preservesMonomorphisms_isQuasicoherentDModule_ι :
    (isQuasicoherentDModule X).ι.PreservesMonomorphisms :=
  (isQuasicoherentDModule X).preservesMonomorphisms_ι_of_isNormalEpiCategory

/-- Epimorphisms of quasi-coherent `D_X`-modules are epimorphisms of `D_X`-modules. -/
instance preservesEpimorphisms_isQuasicoherentDModule_ι :
    (isQuasicoherentDModule X).ι.PreservesEpimorphisms :=
  (isQuasicoherentDModule X).preservesEpimorphisms_ι_of_isNormalMonoCategory

section Sections

variable {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} {U : X.left.Opens}

/-- A monomorphism is injective on sections. -/
theorem app_injective_of_mono (f : M ⟶ N) [Mono f] (U : X.left.Opens) :
    Function.Injective (f.val.app (op U)) :=
  Scheme.Modules.app_injective_of_mono ((forgetAction X).map f) U

/-- An epimorphism of quasi-coherent `D_X`-modules is surjective on sections over affine opens. -/
theorem app_surjective_of_epi (hU : IsAffineOpen U) (f : M ⟶ N) [Epi f]
    (hM : isQuasicoherentDModule X M) (hN : isQuasicoherentDModule X N) :
    Function.Surjective (f.val.app (op U)) :=
  haveI : ((forgetAction X).obj M).IsQuasicoherent := hM
  haveI : ((forgetAction X).obj N).IsQuasicoherent := hN
  Scheme.Modules.app_surjective_of_epi hU ((forgetAction X).map f)

/-- A map of `D_X`-modules on the sections over an open, linear over the operators there. -/
def dSectionsMap (f : M ⟶ N) (U : X.left.Opens) :
    letI := sectionsAlgebra X U
    dSections M U →ₗ[differentialOperatorsOn X U] dSections N U :=
  (f.val.app (op U)).hom

/-- Sections of a short exact sequence are exact in the middle. -/
theorem exact_sections_of_shortExact {S : ShortComplex (SheafOfModules.{u}
    (differentialOperatorSheaf X))} (hS : S.ShortExact) (U : X.left.Opens) :
    Function.Exact (S.f.val.app (op U)) (S.g.val.app (op U)) := by
  have hS' := hS.map_of_exact (forgetAction X)
  intro x
  refine ⟨fun hx => ?_, ?_⟩
  · have := hS'.mono_f
    exact Scheme.Modules.exists_app_eq_of_exact hS'.exact U x hx
  · rintro ⟨y, rfl⟩
    exact congr(Scheme.Modules.Hom.app $((S.map (forgetAction X)).zero) U y)

end Sections

end ClassicalLanglands
