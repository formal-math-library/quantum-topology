import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Bridge.Proofs.DerivedGeometry.ModuleGenerates
import Canon.Bridge.Proofs.DerivedGeometry.ModuleTensorColimits
import Canon.Bridge.Proofs.InfinityCat.StableTriangulated
import Canon.DerivedGeometry.IndProperMap
import Canon.DerivedGeometry.LocallyAlmostFiniteType
import Canon.InfinityCat.LeftBaseChange
import Canon.InfinityCat.LeftProjectionMap
import Canon.Lemmas.DerivedGeometry.DG.UnitObject
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableSquares
import Canon.Lemmas.DerivedGeometry.IndProper.DeRhamBaseChange
import Canon.Lemmas.DerivedGeometry.IndProper.Proofs.ProjectionFormula

/-!
# Left adjoints of pullback of D-modules along ind-proper maps: assembly

The left adjoint along an ind-proper map, its base change and its projection formula are formal
consequences of two facts.  A universally left adjointable map of prestacks has a left adjoint of
pullback and is left adjointable at every map into its target; the map of de Rham prestacks of an
ind-proper map is universally left adjointable.  As de Rham prestacks commute with fibre products
by paths, the base change of an ind-proper map is universally left adjointable as well.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, II.4, 2;
Gaitsgory, *Contractibility of the space of rational maps*, 1.5.

## Main results

* `DerivedGeometry.Prestack.isUniversallyLeftAdjointable_deRhamMap_snd`: base change.
* `DerivedGeometry.Prestack.exists_leftAdjoint_clauses`: the clauses for one map.
* `DerivedGeometry.dmodPullback_clauses_indProper`: those for all ind-proper maps.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat

noncomputable section

namespace DerivedGeometry

open Prestack SymmetricMonoidalInfinityCategory

variable {k : Type u} [Field k] [CharZero k]

namespace Prestack

/-- The map of de Rham prestacks of a base change is universally left adjointable with that of
the map. -/
theorem isUniversallyLeftAdjointable_deRhamMap_snd {X U V : Prestack k} {f : X ⟶ V}
    (hf : IsUniversallyLeftAdjointable (deRhamMap f)) (g : U ⟶ V) :
    IsUniversallyLeftAdjointable (deRhamMap (fibreProduct.snd f g)) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  obtain ⟨c, ⟨d, hcd, hdc⟩, -, hc₂, -⟩ := exists_deRhamFibreProductIso f g
  refine (hf.baseChange (deRhamMap g)).of_square ?_ (isPointwiseEquivalence_id _)
    (hc₂.trans (Category.comp_id _).symm)
  intro A
  have h : ∀ {S T : Prestack k} (a : S ⟶ T) (b : T ⟶ S), a ≫ b = 𝟙 S →
      SSet.pullbackFibreMap (Hom.points a) (Hom.points_proj a) (SSet.const (X := Δ[0]) A) ≫
        SSet.pullbackFibreMap (Hom.points b) (Hom.points_proj b)
          (SSet.const (X := Δ[0]) A) = 𝟙 _ := fun {S T} a b hab => by
    rw [← pullbackFibreMap_comp]
    apply Limits.pullback.hom_ext
    · rw [SSet.pullbackFibreMap_fst, hab, Category.id_comp]
      exact Category.comp_id _
    · rw [SSet.pullbackFibreMap_snd, Category.id_comp]
  have : IsIso (SSet.pullbackFibreMap (Hom.points c) (Hom.points_proj c)
      (SSet.const (X := Δ[0]) A)) := ⟨⟨_, h c d hcd, h d c hdc⟩⟩
  exact HigherCat.isWeakEquivalence_of_isIso _

/-- **The clauses for one map**: the left adjoint of pullback of D-modules, the projection
formula and base change. -/
theorem exists_leftAdjoint_clauses (hq : ∀ W : Prestack k, Quasicategory (QCoh W : SSet.{u + 1}))
    (hE : ∀ {X V : Prestack k} (φ : X ⟶ V), IsUniversallyLeftAdjointable φ →
      (∃ L : (⟨_, hq X⟩ : QCat.{u + 1}) ⟶ ⟨_, hq V⟩, Nonempty (InfinityCat.Adjunction L
        (ObjectProperty.homMk (underlyingPullback φ)))) ∧
      ∀ {U : Prestack k} (g : U ⟶ V), IsLeftAdjointableAt φ g)
    (hW : ∀ W : Prestack k, IsSymmetricMonoidal (dmodProj W)) {Y Z : Prestack k} {f : Y ⟶ Z}
    (hf : IsUniversallyLeftAdjointable (deRhamMap f)) :
    let C (W : Prestack k) : SymmetricMonoidalInfinityCategory := ⟨_, dmodProj W, hW W⟩
    let D (W : Prestack k) : QCat.{u + 1} := ⟨QCoh (deRham W), hq _⟩
    let res {X W : Prestack k} (φ : X ⟶ W) : D W ⟶ D X :=
      ObjectProperty.homMk (underlyingPullback (deRhamMap φ))
    (∃ L, Nonempty (InfinityCat.Adjunction L (res f))) ∧
      ∀ L (adj : InfinityCat.Adjunction L (res f)),
        (∀ hm : IsSymmetricMonoidalFunctor (C Z) (C Y) (dmodPullback f),
          SatisfiesLeftProjectionFormula hm adj) ∧
        ∀ (Z' : Prestack k) (g : Z' ⟶ Z),
          (∃ L', Nonempty (InfinityCat.Adjunction L' (res (fibreProduct.snd f g)))) ∧
          ∀ L' (adj' : InfinityCat.Adjunction L' (res (fibreProduct.snd f g))),
            SatisfiesLeftBaseChange adj adj' (res (fibreProduct.fst f g)) (res g)
              (fibreProduct.dmodTransformation f g) := by
  intro C D res
  have := quasicategory_dgAlgebra k
  have hfam := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hfam.1.1
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  obtain ⟨hex, hat⟩ := hE _ hf
  refine ⟨hex, fun L adj => ⟨fun hm => ?_, fun Z' g => ⟨?_, fun L' adj' => ?_⟩⟩⟩
  · exact satisfiesLeftProjectionFormula_of_isLeftAdjointableAt (isEquivalence_toAnimated k)
      hfam (fun R => isSymmetricMonoidal_modProj R) exists_isPresentable_moduleCategory
      (fun R => isStableCategory_moduleCategory R)
      (fun R => ⟨unitObject R, isUnitObject_unitObject R _, isCardinalCompact_unitObject R,
        forall_of_unitObject_of_closed R (isCardinalCompact_shift_unit R)
          (detectsInvertible_unitShifts R)⟩)
      (fun R K hK => isCompatibleWithColimitsOfShape_modProj R K hK)
      exists_adjunction_baseChange
      InfinityFoundations.exists_isTriangulated_hoFunctor (deRhamMap f) (hW Z) (hW Y) hm adj hf
      (hat (𝟙 _))
  · exact (hE _ (isUniversallyLeftAdjointable_deRhamMap_snd hf g)).1
  · exact (hat (𝟙 _)).satisfiesLeftBaseChange_deRham hfam hq g adj adj'

end Prestack

/-- **Pushforward of D-modules along ind-proper maps**, from left adjointability: every conjunct
of the theorem but the one on the point. -/
theorem dmodPullback_clauses_indProper
    (hE : ∀ (hq : ∀ W : Prestack k, Quasicategory (QCoh W : SSet.{u + 1})) {X V : Prestack k}
      (φ : X ⟶ V), IsUniversallyLeftAdjointable φ →
      (∃ L : (⟨_, hq X⟩ : QCat.{u + 1}) ⟶ ⟨_, hq V⟩, Nonempty (InfinityCat.Adjunction L
        (ObjectProperty.homMk (underlyingPullback φ)))) ∧
      ∀ {U : Prestack k} (g : U ⟶ V), IsLeftAdjointableAt φ g)
    (hL : ∀ {Y Z : Prestack k} (f : Y ⟶ Z), IsLocallyAlmostOfFiniteType Y →
      IsLocallyAlmostOfFiniteType Z → IsIndProperOnReduced f →
      IsUniversallyLeftAdjointable (deRhamMap f)) :
    InfinityCat.IsEquivalence (toAnimated k) ∧
    (∀ W : Prestack k, IsSymmetricMonoidal (dmodProj W)) ∧
    (∀ W : Prestack k, Quasicategory (QCoh (deRham W) : SSet.{u + 1})) ∧
    (∀ (X W : Prestack k) (φ : X ⟶ W),
      IsSymMonFunctor (dmodProj W) (dmodProj X) (dmodPullback φ)) ∧
    ∀ (hW : ∀ W : Prestack k, IsSymmetricMonoidal (dmodProj W))
      (hq : ∀ W : Prestack k, Quasicategory (QCoh (deRham W) : SSet.{u + 1})),
      let C (W : Prestack k) : SymmetricMonoidalInfinityCategory := ⟨_, dmodProj W, hW W⟩
      let D (W : Prestack k) : QCat.{u + 1} := ⟨QCoh (deRham W), hq W⟩
      let res {X W : Prestack k} (φ : X ⟶ W) : D W ⟶ D X :=
        ObjectProperty.homMk (underlyingPullback (deRhamMap φ))
      ∀ (Y Z : Prestack k) (f : Y ⟶ Z), IsLocallyAlmostOfFiniteType Y →
        IsLocallyAlmostOfFiniteType Z → IsIndProperOnReduced f →
        (∃ L, Nonempty (InfinityCat.Adjunction L (res f))) ∧
        ∀ L (adj : InfinityCat.Adjunction L (res f)),
          (∀ hf : IsSymmetricMonoidalFunctor (C Z) (C Y) (dmodPullback f),
            SatisfiesLeftProjectionFormula hf adj) ∧
          ∀ (Z' : Prestack k) (g : Z' ⟶ Z), IsLocallyAlmostOfFiniteType Z' →
            (∃ L', Nonempty (InfinityCat.Adjunction L' (res (fibreProduct.snd f g)))) ∧
            ∀ L' (adj' : InfinityCat.Adjunction L' (res (fibreProduct.snd f g))),
              SatisfiesLeftBaseChange adj adj' (res (fibreProduct.fst f g)) (res g)
                (fibreProduct.dmodTransformation f g) := by
  have := quasicategory_dgAlgebra k
  have hfam := isCoCartesianFamily_moduleFamilyProj k
  have hQ : ∀ W : Prestack k, Quasicategory (QCoh W : SSet.{u + 1}) := fun W =>
    (isStableCategory_qcoh W).quasicategory
  refine ⟨isEquivalence_toAnimated k, fun W => isSymmetricMonoidal_qcohProj hfam _,
    fun W => hQ _, fun X W φ => isSymMonFunctor_pullback hfam _, ?_⟩
  intro hW hq C D res Y Z f hY hZ hfp
  obtain ⟨h₁, h₂⟩ := exists_leftAdjoint_clauses hQ (hE hQ) hW (hL f hY hZ hfp)
  exact ⟨h₁, fun L adj => ⟨(h₂ L adj).1, fun Z' g _ => (h₂ L adj).2 Z' g⟩⟩

end DerivedGeometry

end
