import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Free
import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Functor
import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Lifting
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
import Mathlib.CategoryTheory.Presentable.Adjunction

/-!
# Resolutions of symmetric spectra of simplicial sets

Every symmetric spectrum receives a level trivial fibration, naturally, from a projective spectrum:
one whose maps lift along all level trivial fibrations.

## Main definitions

* `ComplementaryLemmas.SymmetricSmash.IsProjective`
* `ComplementaryLemmas.SymmetricSmash.resolution`, `ComplementaryLemmas.SymmetricSmash.resolutionMap`

## Main results

* `ComplementaryLemmas.SymmetricSmash.isProjective_resolution`
* `ComplementaryLemmas.SymmetricSmash.levelTrivialFibrations_resolutionMap`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
open SSet.SymmetricSpectrum

noncomputable section

namespace ComplementaryLemmas.SymmetricSmash

/-- The free symmetric spectrum on a simplicial set in level `n`, as a functor. -/
abbrev freeFunctor (n : ℕ) : SSet.{u} ⥤ SSet.SymmetricSpectrum.{u} := (levelFunctor n).leftAdjoint

/-- Maps out of a free symmetric spectrum are maps into a level. -/
abbrev freeAdj (n : ℕ) : freeFunctor.{u} n ⊣ levelFunctor n := Adjunction.ofIsRightAdjoint _

/-- The inclusions of the boundary of a simplex, freely in some level. -/
def boundaries : MorphismProperty SSet.SymmetricSpectrum.{u} :=
  ⨆ n : ℕ, .ofHoms fun r : ℕ => (freeFunctor n).map ∂Δ[r].ι

/-- Lifting against free boundary inclusions is being a level trivial fibration. -/
theorem rlp_boundaries : boundaries.{u}.rlp = levelTrivialFibrations := by
  ext X Y p
  refine ⟨fun h n => ?_, fun h A B i hi => ?_⟩
  · rw [SSet.rlp_monomorphisms]
    rintro A B i ⟨r⟩
    exact ((freeAdj n).hasLiftingProperty_iff _ _).1
      (h _ ((MorphismProperty.iSup_iff _ _).2 ⟨n, .mk r⟩))
  · obtain ⟨n, ⟨r⟩⟩ := (MorphismProperty.iSup_iff _ _).1 hi
    exact ((freeAdj n).hasLiftingProperty_iff _ _).2
      (h n _ (inferInstanceAs (Mono ∂Δ[r].ι)))

attribute [local instance] Cardinal.fact_isRegular_aleph0
  Cardinal.orderBotAleph0OrdToType

/-- The free boundary inclusions permit the small object argument. -/
instance isCardinalForSmallObjectArgument_boundaries :
    boundaries.{u}.IsCardinalForSmallObjectArgument Cardinal.aleph0.{u} where
  isSmall :=
    have (n : ℕ) : MorphismProperty.IsSmall.{u}
        (MorphismProperty.ofHoms.{u} fun r : ℕ => (freeFunctor.{u} n).map ∂Δ[r].ι) :=
      MorphismProperty.isSmall_ofHoms ..
    MorphismProperty.isSmall_iSup ..
  preservesColimit {A B X Y} i hi f hf := by
    have : IsFinitelyPresentable.{u} A := by
      obtain ⟨n, ⟨r⟩⟩ := (MorphismProperty.iSup_iff _ _).1 hi
      have : (levelFunctor.{u} n).IsCardinalAccessible Cardinal.aleph0.{u} :=
        Functor.isFinitelyAccessible_iff_preservesFilteredColimits.2 inferInstance
      exact (freeAdj n).isCardinalPresentable_leftAdjoint_obj _ _
    infer_instance

/-- The free boundary inclusions permit the small object argument. -/
instance hasSmallObjectArgument_boundaries :
    MorphismProperty.HasSmallObjectArgument.{u} boundaries.{u} :=
  ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

/-- A symmetric spectrum is projective if its maps lift along all level trivial fibrations. -/
def IsProjective (X : SSet.SymmetricSpectrum.{u}) : Prop :=
  ∀ ⦃P Q : SSet.SymmetricSpectrum.{u}⦄ (p : P ⟶ Q), levelTrivialFibrations p →
    ∀ f : X ⟶ Q, ∃ g : X ⟶ P, g ≫ p = f

/-- The functorial factorisations by the small object argument. -/
def factorisation : MorphismProperty.FunctorialFactorizationData boundaries.{u}.rlp.llp
    boundaries.{u}.rlp :=
  MorphismProperty.functorialFactorizationData _ _

/-- The map from the trivial spectrum, as a functor of the target. -/
def fromTrivialFunctor : SSet.SymmetricSpectrum.{u} ⥤ Arrow SSet.SymmetricSpectrum.{u} where
  obj X := Arrow.mk (fromTrivial X)
  map f := Arrow.homMk (𝟙 _) f (Hom.ext (funext fun n => ((Category.id_comp _).trans
    (f.base n).symm)))

/-- A projective symmetric spectrum that resolves `X`. -/
def resolution : SSet.SymmetricSpectrum.{u} ⥤ SSet.SymmetricSpectrum.{u} :=
  fromTrivialFunctor ⋙ factorisation.Z

/-- The map from the resolution. -/
def resolutionMap : resolution.{u} ⟶ 𝟭 _ where
  app X := factorisation.p.app (Arrow.mk (fromTrivial X))
  naturality _ _ f := factorisation.p.naturality (fromTrivialFunctor.map f)

/-- The resolution is projective. -/
theorem isProjective_resolution (X : SSet.SymmetricSpectrum.{u}) :
    IsProjective (resolution.obj X) := fun P Q p hp f => by
  have : HasLiftingProperty (factorisation.i.app (Arrow.mk (fromTrivial X))) p :=
    factorisation.hi _ _ (by rwa [rlp_boundaries])
  obtain ⟨⟨l⟩⟩ := this.sq_hasLift (f := fromTrivial P) (g := f) ⟨trivial_hom_ext⟩
  exact ⟨l.l, l.fac_right⟩

/-- The map from the resolution is a level trivial fibration. -/
theorem levelTrivialFibrations_resolutionMap (X : SSet.SymmetricSpectrum.{u}) :
    levelTrivialFibrations (resolutionMap.app X) := by
  rw [← rlp_boundaries]
  exact factorisation.hp _

end ComplementaryLemmas.SymmetricSmash
