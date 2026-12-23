import Canon.AlgebraicGeometry.DModule.Quasicoherent
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Category
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Coproduct
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkColimits

/-!
# The abelian category of quasi-coherent modules over a sheaf of rings on a scheme

Let `𝒟` be a sheaf of rings on a scheme `X` with a map `ι : O_X → 𝒟`.  Kernels, cokernels and
coproducts of `𝒟`-modules are those of the underlying `O_X`-modules.  So the `𝒟`-modules that are
quasi-coherent over `O_X` are closed under them, and form an abelian category.

## Main results

* `ComplementaryLemmas.Localization.preservesColimits_restrictScalars`: restriction along a map of sheaves
  of rings preserves colimits.
* The instances that `AlgebraicGeometry.Scheme.isQuasicoherentDModule ι` is closed under kernels,
  cokernels, coproducts and finite products.
-/

universe u

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry ZeroObject

set_option backward.isDefEq.respectTransparency false

namespace ComplementaryLemmas.Localization

section TopologicalSpace

variable {X : TopCat.{u}} {R S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} (ι : R ⟶ S)

/-- Restriction along a map of sheaves of rings preserves small colimits. -/
instance preservesColimits_restrictScalars :
    PreservesColimitsOfSize.{u, u} (SheafOfModules.restrictScalars.{u} ι) :=
  have : PreservesColimitsOfSize.{u, u} (SheafOfModules.toTopSheaf R) :=
    SheafOfModules.preservesColimitsOfSize_toTopSheaf
  have : (SheafOfModules.toTopSheaf R).ReflectsIsomorphisms :=
    inferInstanceAs (SheafOfModules.toSheaf R).ReflectsIsomorphisms
  have : ReflectsColimitsOfSize.{u, u} (SheafOfModules.toTopSheaf R) :=
    reflectsColimits_of_reflectsIsomorphisms
  have : PreservesColimitsOfSize.{u, u}
      (SheafOfModules.restrictScalars.{u} ι ⋙ SheafOfModules.toTopSheaf R) :=
    SheafOfModules.preservesColimitsOfSize_toTopSheaf (R := S)
  preservesColimits_of_reflects_of_preserves _ (SheafOfModules.toTopSheaf R)

/-- Restriction along a map of sheaves of rings preserves finite limits. -/
instance preservesFiniteLimits_restrictScalars :
    PreservesFiniteLimits (SheafOfModules.restrictScalars.{u} ι) :=
  have : PreservesFiniteLimits (SheafOfModules.restrictScalars.{u} ι ⋙ SheafOfModules.toSheaf R) :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.toSheaf S))
  ⟨fun _ _ _ ↦ preservesLimitsOfShape_of_reflects_of_preserves _ (SheafOfModules.toSheaf R)⟩

end TopologicalSpace

variable {X : Scheme.{u}} {𝒟 : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (ι : X.ringCatSheaf ⟶ 𝒟)

instance isClosedUnderIsomorphisms_isQuasicoherentDModule :
    (Scheme.isQuasicoherentDModule ι).IsClosedUnderIsomorphisms where
  of_iso e h := (Scheme.Modules.qcProp X).prop_of_iso
    ((SheafOfModules.restrictScalars.{u} ι).mapIso e) h

instance containsZero_isQuasicoherentDModule :
    (Scheme.isQuasicoherentDModule ι).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, (Scheme.Modules.qcProp X).prop_of_isZero
    ((SheafOfModules.restrictScalars.{u} ι).map_isZero (isZero_zero _))⟩

instance isClosedUnderKernels_isQuasicoherentDModule :
    (Scheme.isQuasicoherentDModule ι).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, c, hc, hM, hN⟩
    let R := SheafOfModules.restrictScalars.{u} ι
    have h := (Scheme.Modules.qcProp X).prop_kernel (R.map f) hM hN
    exact (Scheme.isQuasicoherentDModule ι).prop_of_iso
      ((kernelIsKernel f).conePointUniqueUpToIso hc)
      ((Scheme.Modules.qcProp X).prop_of_iso (PreservesKernel.iso R f).symm h)

instance isClosedUnderCokernels_isQuasicoherentDModule :
    (Scheme.isQuasicoherentDModule ι).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, c, hc, hM, hN⟩
    let R := SheafOfModules.restrictScalars.{u} ι
    have h := (Scheme.Modules.qcProp X).prop_cokernel (R.map f) hM hN
    exact (Scheme.isQuasicoherentDModule ι).prop_of_iso
      ((cokernelIsCokernel f).coconePointUniqueUpToIso hc)
      ((Scheme.Modules.qcProp X).prop_of_iso (PreservesCokernel.iso R f).symm h)

instance isClosedUnderColimitsOfShape_discrete_isQuasicoherentDModule (J : Type u) :
    (Scheme.isQuasicoherentDModule ι).IsClosedUnderColimitsOfShape (Discrete J) where
  colimitsOfShape_le := by
    rintro M ⟨p⟩
    let R := SheafOfModules.restrictScalars.{u} ι
    let F : J → X.Modules := fun j ↦ R.obj (p.diag.obj ⟨j⟩)
    have (j : J) : (F j).IsQuasicoherent := p.prop_diag_obj ⟨j⟩
    exact (Scheme.Modules.qcProp X).prop_of_iso
      (HasColimit.isoOfNatIso (F := Discrete.functor F) (G := p.diag ⋙ R)
          (Discrete.natIso fun _ ↦ Iso.refl _) ≪≫
        (colimit.isColimit (p.diag ⋙ R)).coconePointUniqueUpToIso
          (isColimitOfPreserves R p.isColimit))
      (Scheme.Modules.isQuasicoherent_sigma F)

instance isClosedUnderFiniteProducts_isQuasicoherentDModule :
    (Scheme.isQuasicoherentDModule ι).IsClosedUnderFiniteProducts := by
  refine ⟨fun J _ ↦ ?_⟩
  constructor
  rintro _ ⟨p⟩
  let R := SheafOfModules.restrictScalars.{u} ι
  let P : ULift.{u} J → X.Modules := fun j ↦ R.obj (p.diag.obj ⟨j.down⟩)
  have (j : ULift.{u} J) : (P j).IsQuasicoherent := p.prop_diag_obj ⟨j.down⟩
  let hP : IsLimit ((Cone.whisker (Discrete.equivalence Equiv.ulift).functor
      (R.mapCone p.toLimitPresentation.cone))) :=
    (isLimitOfPreserves R p.isLimit).whiskerEquivalence (Discrete.equivalence Equiv.ulift)
  exact (Scheme.Modules.qcProp X).prop_of_iso
    (IsLimit.conePointsIsoOfNatIso (limit.isLimit (Discrete.functor P)) hP
      (Discrete.natIso fun j ↦ Iso.refl _)) (Scheme.Modules.isQuasicoherent_pi P)

end ComplementaryLemmas.Localization
