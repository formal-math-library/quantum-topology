import Canon.Bridge.Proofs.DerivedGeometry.IndProper.IndProperTheorem
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PointOfCrystals
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.ProjectiveLineAdjointable
import Canon.Lemmas.DerivedGeometry.IndProper.PoincareDualityOperations

/-!
# Pushforward of D-modules along ind-proper maps, from crystals on smooth schemes

The projective line is universally left adjointable and de Rham cohomology of smooth proper
schemes is symmetric about the dimension, so the theorem on ind-proper maps follows once crystals on
smooth separated schemes of finite type localise the complexes of D-modules.

## Main results

* `DerivedGeometry.dmod_leftAdjoint_indProper_of_crystals`: the theorem from crystals.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry

noncomputable section

attribute [local instance] ClassicalLanglands.hasExt_differentialOperatorSheaf

namespace DerivedGeometry

open Prestack SymmetricMonoidalInfinityCategory

/-- **Pushforward along ind-proper maps**, once crystals on smooth separated schemes of finite type
localise the complexes of D-modules. -/
theorem dmod_leftAdjoint_indProper_of_crystals (k : Type u) [Field k] [CharZero k]
    (hcr : ∀ (F : (smoothSeparatedFiniteType k).FullSubcategory ⥤ Prestack k)
      (η : (smoothSeparatedFiniteType k).ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _),
      (∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) →
      ∃ Φ Λ, IsCrystalPointComparison F Φ Λ ∧ ∀ X, ∃ L, IsCompatibleLocalization (Λ X) L) :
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
      (∀ (Y Z : Prestack k) (f : Y ⟶ Z), IsLocallyAlmostOfFiniteType Y →
        IsLocallyAlmostOfFiniteType Z → IsIndProperOnReduced f →
        (∃ L, Nonempty (InfinityCat.Adjunction L (res f))) ∧
        ∀ L (adj : InfinityCat.Adjunction L (res f)),
          (∀ hf : IsSymmetricMonoidalFunctor (C Z) (C Y) (dmodPullback f),
            SatisfiesLeftProjectionFormula hf adj) ∧
          ∀ (Z' : Prestack k) (g : Z' ⟶ Z), IsLocallyAlmostOfFiniteType Z' →
            (∃ L', Nonempty (InfinityCat.Adjunction L' (res (fibreProduct.snd f g)))) ∧
            ∀ L' (adj' : InfinityCat.Adjunction L' (res (fibreProduct.snd f g))),
              SatisfiesLeftBaseChange adj adj' (res (fibreProduct.fst f g)) (res g)
                (fibreProduct.dmodTransformation f g)) ∧
      ∀ (Y : Prestack k) (Y₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) (d : ℕ)
        (e : (classicalPoints Y.obj).left ⟶
          nerve ((Scheme.schemePoints (CommRingCat.of k)).obj Y₀).Elements),
        IsLocallyAlmostOfFiniteType Y → IsUnderlyingScheme Y.obj Y₀ e →
        ∀ (_ : SmoothOfRelativeDimension d Y₀.hom) (_ : Smooth Y₀.hom), IsProper Y₀.hom →
        (∃ L, Nonempty (InfinityCat.Adjunction L (res (toPoint Y)))) ∧
        ∀ L (_ : InfinityCat.Adjunction L (res (toPoint Y))) (one : (D Y).obj _⦋0⦌),
          IsUnitObject (C Y) one →
          (∀ (i : ℤ) (m : ℕ), (m : ℤ) = i + 2 * d →
            HasPointCohomology (L.hom.app _ one) i
              ((ClassicalLanglands.deRhamCohomology Y₀ m).obj (DModule.structureSheaf Y₀).obj)) ∧
          ∀ i : ℤ, i < -2 * (d : ℤ) →
            HasPointCohomology (L.hom.app _ one) i (ModuleCat.of k PUnit) :=
  dmod_leftAdjoint_indProper_of_line_of_point k isUniversallyLeftAdjointable_projectiveLine
    fun _ Y₀ d _ he _ _ _ hW hq L adj one h1 =>
      Prestack.hasPointCohomology_toPoint_of_crystals k hcr d he
        (fun _ _ h => LanglandsStatement.finrank_ext_symm Y₀ d h) hW hq L adj one h1

end DerivedGeometry

end
