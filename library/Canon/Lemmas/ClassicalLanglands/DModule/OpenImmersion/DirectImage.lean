import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.InverseImage
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.TransferLeft
import Canon.Lemmas.ClassicalLanglands.SixOperations.ExactLeftAdjoint

/-!
# Direct images along an open immersion

For an open immersion `j : V ⟶ Y` of smooth schemes over a field of characteristic zero the direct
image of complexes of D-modules is the derived pushforward, right adjoint to restriction, and so
to `j^!`, with invertible counit.

## Main results

* `ClassicalLanglands.restrictDModulesDirectImageAdjunction`
* `ClassicalLanglands.shriekPullbackDirectImageAdjunction`
* `ClassicalLanglands.directImageOpenIso`
-/

universe w w' u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {V Y : Over (Spec (CommRingCat.of k))}
  [Smooth V.hom] [Smooth Y.hom] (j : V ⟶ Y) [IsOpenImmersion j.left]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf V))]

/-- **The direct image along an open immersion is right adjoint to restriction.** -/
def restrictDModulesDirectImageAdjunction :
    (restrictDModules j).mapDerivedCategory ⊣ directImage.{w', w, u} j :=
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (inverseImageRing j.left.base (differentialOperatorSheaf Y).obj))
  haveI := isLeftAdjoint_Qh_sheafOfModules
    (inverseImageRing j.left.base (differentialOperatorSheaf Y).obj)
  haveI : (toGermModules j).Additive := additive_toGermModules j
  haveI : (toOperatorModules j).Additive := additive_toOperatorModules j
  haveI : PreservesLimitsOfSize.{0, 0} (toGermModules j) :=
    (toOperatorModulesAdjunction j).rightAdjoint_preservesLimits
  haveI : PreservesColimitsOfSize.{0, 0} (toGermModules j) :=
    (toGermModulesAdjunction j).leftAdjoint_preservesColimits
  haveI : PreservesLimitsOfSize.{0, 0} (toOperatorModules j) :=
    (toGermModulesAdjunction j).rightAdjoint_preservesLimits
  haveI : PreservesColimitsOfSize.{0, 0} (toOperatorModules j) :=
    (toOperatorModulesAdjunction j).leftAdjoint_preservesColimits
  haveI : PreservesFiniteLimits (toGermModules j) :=
    PreservesLimitsOfSize.preservesFiniteLimits _
  haveI : PreservesFiniteColimits (toGermModules j) :=
    PreservesColimitsOfSize.preservesFiniteColimits _
  haveI : PreservesFiniteLimits (toOperatorModules j) :=
    PreservesLimitsOfSize.preservesFiniteLimits _
  haveI : PreservesFiniteColimits (toOperatorModules j) :=
    PreservesColimitsOfSize.preservesFiniteColimits _
  haveI : PreservesFiniteLimits (transferBimoduleLeft j).sheafTensorOnSheaves :=
    preservesFiniteLimits_of_natIso (sheafTensorTransferLeftIso j).symm
  haveI : PreservesFiniteColimits (transferBimoduleLeft j).sheafTensorOnSheaves :=
    preservesFiniteColimits_of_natIso (sheafTensorTransferLeftIso j).symm
  haveI := comp_preservesFiniteLimits (restrictDModules j) (toGermModules j)
  haveI := comp_preservesFiniteColimits (restrictDModules j) (toGermModules j)
  haveI := comp_preservesFiniteLimits (toGermModules j) (toOperatorModules j)
  haveI := comp_preservesFiniteColimits (toGermModules j) (toOperatorModules j)
  haveI := comp_preservesFiniteLimits (restrictDModules j ⋙ toGermModules j) (toOperatorModules j)
  haveI := comp_preservesFiniteColimits (restrictDModules j ⋙ toGermModules j) (toOperatorModules j)
  haveI : IsIso (toGermModulesAdjunction j).unit := by
    delta toGermModulesAdjunction
    exact isIso_unit_pushforwardIsoAdjunction _
  let i : (restrictDModules j ⋙ toGermModules j) ⋙ toOperatorModules j ≅ restrictDModules j :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (restrictDModules j)
      (asIso (toGermModulesAdjunction j).unit).symm ≪≫ Functor.rightUnitor _
  let e₁ : (restrictDModules j ⋙ toGermModules j).mapDerivedCategory ⋙
      (toOperatorModules j).mapDerivedCategory ≅ (restrictDModules j).mapDerivedCategory :=
    (Functor.mapDerivedComp _ _).symm ≪≫ NatIso.mapDerived i
  let e₂ : (toGermModules j).mapDerivedCategory ≅
      RelativeBimodule.derivedTensor (constantsHom V) (transferBimoduleLeft j) :=
    (RelativeBimodule.derivedTensorIsoOfExact (constantsHom V) (transferBimoduleLeft j) ≪≫
      NatIso.mapDerived (sheafTensorTransferLeftIso j)).symm
  (((restrictGermModulesAdjunction j).mapDerivedCategory.comp
    (toOperatorModulesAdjunction j).mapDerived).ofNatIsoLeft e₁).ofNatIsoRight
      (Functor.isoWhiskerRight e₂ _)

/-- The direct image along an open immersion is the derived pushforward of `D_V`-modules. -/
def directImageOpenIso :
    haveI := isLeftAdjoint_Qh_sheafOfModules.{w'} (differentialOperatorSheaf V)
    directImage.{w', w, u} j ≅ DerivedCategory.kInjectiveDerived (pushforwardDModules j) :=
  haveI := isLeftAdjoint_Qh_sheafOfModules.{w'} (differentialOperatorSheaf V)
  (restrictDModulesDirectImageAdjunction j).rightAdjointUniq
    (restrictDModulesAdjunction j).mapDerivedCategory

/-- **The direct image along an open immersion restricts back to the complex.** -/
instance isIso_counit_restrictDModulesDirectImageAdjunction :
    IsIso (restrictDModulesDirectImageAdjunction.{w, w', u} j).counit := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf V)
  obtain ⟨I, η, h⟩ := CochainComplex.exists_functorial_kInjective_resolution.{u}
    (SheafOfModules.{u} (differentialOperatorSheaf V))
  obtain ⟨R, adj, _⟩ := (restrictDModulesAdjunction j).exists_derived_adjunction_isIso_counit
    fun L => ⟨I.obj L, η.app L, (h L).2.2.1, (h L).2.1⟩
  rw [← Adjunction.rightAdjointUniq_hom_counit (restrictDModulesDirectImageAdjunction.{w, w', u} j)
    adj]
  infer_instance

variable [QuasiCompact V.hom]

/-- **`j^!` is left adjoint to `j_*`.** -/
def shriekPullbackDirectImageAdjunction :
    shriekPullback.{w, w', u} j ⊣ directImage.{w', w, u} j :=
  (restrictDModulesDirectImageAdjunction j).ofNatIsoLeft (shriekPullbackOpenIso j).symm

/-- **`j^! j_* ⟶ 1` is invertible.** -/
instance isIso_counit_shriekPullbackDirectImageAdjunction :
    IsIso (shriekPullbackDirectImageAdjunction.{w, w', u} j).counit := by
  suffices ∀ M, IsIso ((shriekPullbackDirectImageAdjunction.{w, w', u} j).counit.app M) from
    NatIso.isIso_of_isIso_app _
  intro M
  have e : (shriekPullbackDirectImageAdjunction.{w, w', u} j).counit.app M =
      (shriekPullbackOpenIso j).hom.app ((directImage.{w', w, u} j).obj M) ≫
        (restrictDModulesDirectImageAdjunction j).counit.app M := by
    simp [shriekPullbackDirectImageAdjunction, Adjunction.ofNatIsoLeft]
  rw [e]
  infer_instance

end ClassicalLanglands
