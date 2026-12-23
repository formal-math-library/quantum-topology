import Canon.Lemmas.Algebra.Homology.AcyclicAmplitude
import Canon.Lemmas.ComplementaryLemmas.DerivedCategory.UnboundedAdjoint
import Canon.Lemmas.ComplementaryLemmas.ExceptionalImage.OpenSections
import Canon.Lemmas.ComplementaryLemmas.ExceptionalImage.PointComplement
import Canon.Lemmas.CategoryTheory.Functor.RightDeformation
import Canon.Lemmas.ClassicalLanglands.RightDerivedComposition
import Canon.Lemmas.MicrolocalSheaf.Derived.ImageIdentities

/-!
# Existence of exceptional inverse images of maps to a point

Let `Z` be a compact space such that the derived direct image from `Z` to the point has a right
adjoint, and let `U` be the complement of a point in `Z`. The direct image with proper supports from
`U` to the point has a right adjoint on bounded below complexes, hence on all complexes.

## Main results

* `ComplementaryLemmas.isLeftAdjoint_rightDerivedPlus_properPushforward`
* `ComplementaryLemmas.nonempty_exceptionalInverseImage_of_plus`
-/

universe w u

open CategoryTheory Abelian Limits TopologicalSpace Opposite Topology TopCat.Sheaf
open TopCat.Sheaf.Microlocal FurtherNotions.WebsterWilliamson

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [Field k] {Y Z : TopCat.{u}}

/-- The extension by zero is the open cut of the direct image. -/
def pushforwardCutOpenIso (R : Type u) [Ring R] (U : Opens Z) :
    pushforward (ModuleCat.{u} R) U.inclusion' ⋙ cutOpen R U ≅
      Microlocal.extendByZero (R := R) U.isOpenEmbedding :=
  have := isIso_openCounit (R := R) U.isOpenEmbedding
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
    (asIso (pullbackPushforwardAdjunction (ModuleCat.{u} R) U.inclusion').counit) _ ≪≫
      Functor.leftUnitor _

variable [∀ X : TopCat.{u}, HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} k))]

/-- The direct image with proper supports from the complement of a point in a compact space `Z` has
a right adjoint on bounded below complexes, if the direct image from `Z` has one. -/
theorem isLeftAdjoint_rightDerivedPlus_properPushforward [Subsingleton Y] [CompactSpace Z]
    [T2Space Z] (y : Y) (p : Z ⟶ Y) (hp : (directImagePlus k p).IsLeftAdjoint) {U : Opens Z} {z : Z}
    (hU : (U : Set Z) = {z}ᶜ) :
    (properPushforwardModule k (U.inclusion' ≫ p)).rightDerivedFunctorPlus.IsLeftAdjoint := by
  have : DiscreteTopology Y := Subsingleton.discreteTopology
  have h (K : Set Y) (_ : IsCompact K) : IsCompact (p ⁻¹' K) :=
    ((isClosed_discrete K).preimage p.hom.continuous).isCompact
  let j := U.inclusion'
  let L := Microlocal.extendByZero (R := k) U.isOpenEmbedding
  let e : L ⋙ pushforward (ModuleCat.{u} k) p ≅ properPushforwardModule k (j ≫ p) :=
    Functor.isoWhiskerRight (pushforwardCutOpenIso k U).symm _ ≪≫ Functor.associator _ _ _ ≪≫
      cutOpenProperIso h
  let := HasExt.standard (Z.Sheaf (ModuleCat.{u} k))
  have hP := isAcyclicClass_extAcyclic (epi_map_of_adjunction
    (pullbackPushforwardAdjunction (ModuleCat.{u} k) p) fun Q ↦ ⟨Q, 𝟙 Q, inferInstance,
      Functor.obj_mem_essImage _ Q⟩)
  have : IsIso (Functor.rightDerivedPlusCompHom e) :=
    Functor.isIso_rightDerivedPlusCompHom e hP fun I _ ↦ by
      have := (pullbackPushforwardAdjunction (ModuleCat.{u} k) j).map_injective I inferInstance
      exact hP.of_iso ((pushforwardCutOpenIso k U).app I) (extAcyclic_cutOpen y p hU _)
  have : L.rightDerivedFunctorPlus.IsLeftAdjoint :=
    ((extendByZeroAdjunction (R := k) U.isOpenEmbedding).derivedPlus.ofNatIsoLeft
      (Functor.rightDerivedPlusIsoOfExact L).symm).isLeftAdjoint
  exact Functor.isLeftAdjoint_of_iso (F := L.rightDerivedFunctorPlus ⋙ directImagePlus k p)
    (asIso (Functor.rightDerivedPlusCompHom e)).symm

/-- The exceptional inverse image along a map to a point exists if the direct image with proper
supports has a right adjoint on bounded below complexes. -/
theorem nonempty_exceptionalInverseImage_of_plus [Subsingleton Y] (y : Y) (p : Z ⟶ Y)
    [(properPushforwardModule k p).rightDerivedFunctorPlus.IsLeftAdjoint] :
    Nonempty (ExceptionalInverseImage k p) := by
  have := isLeftAdjoint_Qh_of_isGrothendieckAbelian.{w, u} (A := Z.Sheaf (ModuleCat.{u} k))
  have := splitMonoCategory_sheaf k y
  let F := properPushforwardModule k p
  have hF (K : CochainComplex (Z.Sheaf (ModuleCat.{u} k)) ℤ) (_ : K.IsKInjective) :
      IsIso ((DerivedCategory.toKInjectiveDerived F).app K) :=
    DerivedCategory.isIso_toKInjectiveDerived_app_of_isKInjective F K
  obtain ⟨ρ, η, h⟩ := CochainComplex.exists_functorial_kInjective_resolution.{u}
    (Z.Sheaf (ModuleCat.{u} k))
  have := isLeftAdjoint_of_plus.{u} (DerivedCategory.toKInjectiveDerived F) hF
  exact ⟨{
    lowerShriek := DerivedCategory.kInjectiveDerived F
    α := DerivedCategory.toKInjectiveDerived F
    isRightDerivedFunctor := Functor.isRightDerivedFunctor_of_resolution η _ (fun K ↦ (h K).2.1)
      fun K ↦ hF _ (h K).2.2.1
    functor := _
    adj := Adjunction.ofIsLeftAdjoint _ }⟩

end ComplementaryLemmas
