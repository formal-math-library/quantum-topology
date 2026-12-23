import Canon.Bridge.Proofs.DerivedGeometry.IndProper.IndProperTheorem
import Canon.DerivedGeometry.LeftAdjointIndProper.Statements
import Canon.Lemmas.SatakeTheory.IndProper.DeRhamSymmetry
import Canon.Lemmas.SatakeTheory.IndProper.PointCohomology.Proofs.PointOfCrystals
import Canon.Lemmas.SatakeTheory.IndProper.Proofs.CrystalLocalisation
import Canon.Lemmas.SatakeTheory.IndProper.Proofs.ProjectiveLine

/-!
# Proof of pushforward of D-modules along ind-proper maps

Closed immersions and the projective line give universally left adjointable maps of de Rham
prestacks, hence so do proper and then ind-proper maps; such maps have left adjoints of pullback
which commute with base change and satisfy the projection formula.  Over the point, crystals on
smooth schemes and Poincaré duality give the cohomology of the pushforward of the unit.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry

namespace DerivedGeometry

open Prestack SymmetricMonoidalInfinityCategory

attribute [local instance] ClassicalLanglands.hasExt_differentialOperatorSheaf

/-- **Pushforward of D-modules along ind-proper maps.**

Route: that the dg algebras are a model of the animated algebras is `isEquivalence_toAnimated`.  A
map of de Rham prestacks is universally left adjointable when pullback along each of its base
changes to affine points has a left adjoint, compatibly with further base change.  Closed immersions
have this property (`ClosedSupport.isUniversallyLeftAdjointable_schemeDeRham_of_isClosedImmersion`),
as has the projective line
(`SatakeTheory.ProjectiveLine.isUniversallyLeftAdjointable_projectiveLine`); hence, by the reduction
to closed immersions and lines that Chow's lemma gives (`AlgebraicGeometry.prop_of_isProper`), so do
proper schemes over algebras of finite type
(`isUniversallyLeftAdjointable_of_isProper_algSpec`, with detection of zero along surjections
`isZero_of_pullback_mapLeft_schemeDeRham`) and ind-proper maps
(`IsIndProperOnReduced.isUniversallyLeftAdjointable_deRhamMap`), which gives the left adjoints
with base change and the projection formula (`dmodPullback_clauses_indProper`).  Over the point,
crystals on smooth separated schemes of finite type identify D-modules with localised complexes
(`SatakeTheory.exists_crystalComparison_localization`); the cohomology of the pushforward of the
unit is then read off `Ext` of D-modules, and the symmetry of its ranks, from Poincaré duality
(`SatakeTheory.finrank_ext_symm`), makes it de Rham cohomology
(`SatakeTheory.PointCohomology.hasPointCohomology_toPoint_of_crystals`).
Departure: the sources have the left adjoint along a proper map as the direct image of D-modules;
here it is built on quasi-coherent sheaves of de Rham prestacks, from closed immersions and the
projective line. -/
theorem dmod_leftAdjoint_indProper_proved (k : Type u) [Field k] [CharZero k] :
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
        (∃ L, Nonempty (Adjunction L (res f))) ∧
        ∀ L (adj : Adjunction L (res f)),
          (∀ hf : IsSymmetricMonoidalFunctor (C Z) (C Y) (dmodPullback f),
            SatisfiesLeftProjectionFormula hf adj) ∧
          ∀ (Z' : Prestack k) (g : Z' ⟶ Z), IsLocallyAlmostOfFiniteType Z' →
            (∃ L', Nonempty (Adjunction L' (res (fibreProduct.snd f g)))) ∧
            ∀ L' (adj' : Adjunction L' (res (fibreProduct.snd f g))),
              SatisfiesLeftBaseChange adj adj' (res (fibreProduct.fst f g)) (res g)
                (fibreProduct.dmodTransformation f g)) ∧
      ∀ (Y : Prestack k) (Y₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) (d : ℕ)
        (e : (classicalPoints Y.obj).left ⟶
          nerve ((Scheme.schemePoints (CommRingCat.of k)).obj Y₀).Elements),
        IsLocallyAlmostOfFiniteType Y → IsUnderlyingScheme Y.obj Y₀ e →
        ∀ (_ : SmoothOfRelativeDimension d Y₀.hom) (_ : Smooth Y₀.hom), IsProper Y₀.hom →
        (∃ L, Nonempty (Adjunction L (res (toPoint Y)))) ∧
        ∀ L (_ : Adjunction L (res (toPoint Y))) (one : (D Y).obj _⦋0⦌),
          IsUnitObject (C Y) one →
          (∀ (i : ℤ) (m : ℕ), (m : ℤ) = i + 2 * d →
            HasPointCohomology (L.hom.app _ one) i
              ((ClassicalLanglands.deRhamCohomology Y₀ m).obj (DModule.structureSheaf Y₀).obj)) ∧
          ∀ i : ℤ, i < -2 * (d : ℤ) →
            HasPointCohomology (L.hom.app _ one) i (ModuleCat.of k PUnit) :=
  dmod_leftAdjoint_indProper_of_line_of_point k
    SatakeTheory.ProjectiveLine.isUniversallyLeftAdjointable_projectiveLine
    fun _ Y₀ d _ he _ _ _ hW hq L adj one h1 =>
      SatakeTheory.PointCohomology.hasPointCohomology_toPoint_of_crystals k
        (fun _ η hη => SatakeTheory.exists_crystalComparison_localization η hη)
        d he (fun _ _ h => SatakeTheory.finrank_ext_symm Y₀ d h) hW hq L adj one h1

end DerivedGeometry
