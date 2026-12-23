import Canon.Lemmas.ComplementaryLemmas.EtalePush.Injective
import Canon.Lemmas.GeometricCanonicalBasis.RightDerivedPlus
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Étale sheaves of modules and their complexes

Let `κ` be a commutative ring. We study the sheaves of `κ`-modules on the small étale site of a
scheme, their bounded below complexes, and the direct and inverse images along a morphism of
schemes. The inverse image is exact, so that the derived direct image is right adjoint to it.

## Main definitions

* `EtaleDuality.EtaleSheaf κ X`: the étale sheaves of `κ`-modules on `X`.
* `EtaleDuality.EtaleSheaf.push κ f`, `EtaleDuality.EtaleSheaf.pull κ f`: the direct and the
  inverse image.
* `EtaleDuality.EtaleComplex κ X`: the bounded below derived category.
* `EtaleDuality.EtaleComplex.push κ f`, `EtaleDuality.EtaleComplex.pull κ f`: the derived direct
  image and the inverse image of complexes.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme ComplementaryLemmas
open ComparisonTheorems.GeometricCanonicalBasis

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace EtaleDuality

/-- An additive left adjoint between abelian categories is exact if it preserves monomorphisms. -/
theorem preservesFiniteLimits_of_preservesMonomorphisms {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]
    [F.PreservesMonomorphisms] : PreservesFiniteLimits F :=
  F.preservesFiniteLimits_iff_forall_exact_map_and_mono.2 fun S hS ↦
    have := hS.mono_f
    ⟨(F.preservesFiniteColimits_iff_forall_exact_map_and_epi.1 inferInstance S hS).1,
      inferInstance⟩

variable (κ : Type u) [CommRing κ]

/-- The sheaves of `κ`-modules on the small étale site of a scheme. -/
abbrev EtaleSheaf (X : Scheme.{u}) := Sheaf X.smallEtaleTopology (ModuleCat.{u} κ)

variable {X Y : Scheme.{u}}

namespace EtaleSheaf

/-- The direct image of étale sheaves of `κ`-modules: its sections over an étale scheme `U` over `X`
are the sections over the base change of `U`. -/
abbrev push (f : Y ⟶ X) : EtaleSheaf κ Y ⥤ EtaleSheaf κ X :=
  f.etaleBaseChange.sheafPushforwardContinuous (ModuleCat.{u} κ) X.smallEtaleTopology
    Y.smallEtaleTopology

instance (f : Y ⟶ X) : (push κ f).Additive where

instance (f : Y ⟶ X) : PreservesLimitsOfSize.{u, u} (push κ f) := by
  have : PreservesLimitsOfSize.{u, u}
      (push κ f ⋙ sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} κ)) :=
    inferInstanceAs (PreservesLimitsOfSize.{u, u}
      (sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u} κ) ⋙
        (Functor.whiskeringLeft _ _ (ModuleCat.{u} κ)).obj f.etaleBaseChange.op))
  exact preservesLimits_of_reflects_of_preserves _
    (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} κ))

instance (f : Y ⟶ X) : (push κ f).IsRightAdjoint :=
  have : LocallySmall.{u} (EtaleSheaf κ X) := IsGrothendieckAbelian.locallySmall
  isRightAdjoint_of_isGrothendieckAbelian.{u} _

/-- The inverse image of étale sheaves of `κ`-modules. -/
def pull (f : Y ⟶ X) : EtaleSheaf κ X ⥤ EtaleSheaf κ Y :=
  f.etaleBaseChange.sheafPullback (ModuleCat.{u} κ) X.smallEtaleTopology Y.smallEtaleTopology

/-- The inverse image is left adjoint to the direct image. -/
def pullPushAdj (f : Y ⟶ X) : pull κ f ⊣ push κ f :=
  f.etaleBaseChange.sheafAdjunctionContinuous (ModuleCat.{u} κ) X.smallEtaleTopology
    Y.smallEtaleTopology

instance (f : Y ⟶ X) : (pull κ f).IsLeftAdjoint :=
  (pullPushAdj κ f).isLeftAdjoint

instance (f : Y ⟶ X) : (pull κ f).Additive :=
  (pullPushAdj κ f).left_adjoint_additive

instance (f : Y ⟶ X) : (pull κ f).PreservesMonomorphisms where
  preserves {F G} φ _ := by
    rw [((isConservativeFamilyOfPoints_pointSmallEtale' Y).jointlyReflectMonomorphisms
      (ModuleCat.{u} κ)).mono_iff]
    rintro ⟨_, ⟨y⟩⟩
    have := initiallySmall_elements_fiber f
      ((SpecToEquivOfField (SeparableClosure (Y.residueField y)) _).2
        ⟨y, CommRingCat.ofHom (algebraMap (Y.residueField y) _)⟩)
    have := Functor.PreservesMonomorphisms.of_iso
      ((pointSmallEtale ((SpecToEquivOfField (SeparableClosure (Y.residueField y)) _).2
        ⟨y, CommRingCat.ofHom (algebraMap (Y.residueField y) _)⟩)).sheafFiberComapIso
          f.etaleBaseChange (coverPreserving_etaleBaseChange f) (ModuleCat.{u} κ))
    exact (f.etaleBaseChange.sheafPullback (ModuleCat.{u} κ) X.smallEtaleTopology
      Y.smallEtaleTopology ⋙ (pointSmallEtale _).sheafFiber).map_mono φ

/-- The inverse image of étale sheaves is exact. -/
instance (f : Y ⟶ X) : PreservesFiniteLimits (pull κ f) :=
  preservesFiniteLimits_of_preservesMonomorphisms _

/-- The direct image of an injective étale sheaf is injective. -/
instance (f : Y ⟶ X) : (push κ f).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (pullPushAdj κ f)

end EtaleSheaf

/-- The derived category of the étale sheaves of `κ`-modules on a scheme. -/
@[implicit_reducible]
def hasDerivedCategory (X : Scheme.{u}) : HasDerivedCategory.{u + 1} (EtaleSheaf κ X) :=
  HasDerivedCategory.standard _

attribute [local instance] hasDerivedCategory

/-- The bounded below derived category of the étale sheaves of `κ`-modules on a scheme. -/
abbrev EtaleComplex (X : Scheme.{u}) := DerivedCategory.Plus (EtaleSheaf κ X)

namespace EtaleComplex

/-- The derived direct image of complexes of étale sheaves. -/
def push (f : Y ⟶ X) : EtaleComplex κ Y ⥤ EtaleComplex κ X :=
  (EtaleSheaf.push κ f).rightDerivedFunctorPlus

/-- The derived direct image commutes with shifts. -/
instance (f : Y ⟶ X) : (push κ f).CommShift ℤ :=
  commShiftRightDerivedFunctorPlus (EtaleSheaf.push κ f)

/-- The derived direct image is triangulated. -/
instance (f : Y ⟶ X) : (push κ f).IsTriangulated :=
  isTriangulated_rightDerivedFunctorPlus (EtaleSheaf.push κ f)

/-- The inverse image of complexes of étale sheaves. -/
def pull (f : Y ⟶ X) : EtaleComplex κ X ⥤ EtaleComplex κ Y :=
  (EtaleSheaf.pull κ f).mapDerivedPlus

/-- The inverse image of complexes is left adjoint to the derived direct image. -/
def pullPushAdj (f : Y ⟶ X) : pull κ f ⊣ push κ f :=
  (EtaleSheaf.pullPushAdj κ f).derivedPlus

/-- The inverse image of complexes commutes with shifts. -/
instance (f : Y ⟶ X) : (pull κ f).CommShift ℤ :=
  (pullPushAdj κ f).leftAdjointCommShift ℤ

instance (f : Y ⟶ X) : (pullPushAdj κ f).CommShift ℤ :=
  Adjunction.commShift_of_rightAdjoint _ ℤ

/-- The inverse image of complexes is triangulated. -/
instance (f : Y ⟶ X) : (pull κ f).IsTriangulated :=
  (pullPushAdj κ f).isTriangulated_leftAdjoint

/-- The inverse image of complexes commutes with cohomology. -/
def pullHomologyIso (f : Y ⟶ X) (n : ℤ) :
    pull κ f ⋙ DerivedCategory.Plus.homologyFunctor _ n ≅
      DerivedCategory.Plus.homologyFunctor _ n ⋙ EtaleSheaf.pull κ f :=
  DerivedCategory.Plus.ι.isoWhiskerLeft (mapDerivedCategoryHomologyIso (EtaleSheaf.pull κ f) n)

/-- The inverse image of a sheaf, as a complex in one degree. -/
def pullSingleIso (f : Y ⟶ X) (n : ℤ) :
    DerivedCategory.Plus.singleFunctor _ n ⋙ pull κ f ≅
      EtaleSheaf.pull κ f ⋙ DerivedCategory.Plus.singleFunctor _ n :=
  mapDerivedPlusSingleIso (EtaleSheaf.pull κ f) n

end EtaleComplex

end EtaleDuality
