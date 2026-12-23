import Canon.Bridge.Proofs.DerivedGeometry.IndProper.ClausesOfLine
import Canon.ClassicalLanglands.DeRhamCohomology
import Canon.DerivedGeometry.PointCohomology

/-!
# Pushforward of D-modules along ind-proper maps, from the line and the point

De Rham maps of ind-proper maps, and of maps to the point of prestacks with proper underlying
scheme, are universally left adjointable once the projective line is over the point, and such maps
have left adjoints of pullback that commute with base change.  So the theorem follows from the
projective line and from the cohomology of the pushforward of the unit to the point.

## Main results

* `DerivedGeometry.dmod_leftAdjoint_indProper_of_line_of_point`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

open Prestack SymmetricMonoidalInfinityCategory

/-- **Pushforward along ind-proper maps**, from the projective line and the cohomology of the
pushforward of the unit to the point. -/
theorem dmod_leftAdjoint_indProper_of_line_of_point (k : Type u) [Field k] [CharZero k]
    (hP : IsUniversallyLeftAdjointable ((schemeDeRham k).map
      (Over.homMk (projectiveLine k).hom (Category.comp_id _) :
        Over.mk (projectiveLine k).hom ⟶
        Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))))))
    (hpoint : ∀ (Y : Prestack k) (Y₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) (d : ℕ)
      (e : (classicalPoints Y.obj).left ⟶ schemePointsNerve Y₀),
      IsUnderlyingScheme Y.obj Y₀ e →
      ∀ [SmoothOfRelativeDimension d Y₀.hom] [Smooth Y₀.hom] [IsProper Y₀.hom],
      ∀ (hW : ∀ W : Prestack k, IsSymmetricMonoidal (dmodProj W))
        (hq : ∀ W : Prestack k, Quasicategory (QCoh (deRham W) : SSet.{u + 1}))
        (L : (⟨QCoh (deRham Y), hq Y⟩ : QCat.{u + 1}) ⟶ ⟨QCoh (deRham (point k)), hq _⟩)
        (_ : InfinityCat.Adjunction L
          (ObjectProperty.homMk (underlyingPullback (deRhamMap (toPoint Y)))))
        (one : (QCoh (deRham Y) : SSet.{u + 1}) _⦋0⦌),
        IsUnitObject (⟨_, dmodProj Y, hW Y⟩ : SymmetricMonoidalInfinityCategory) one →
        (∀ (i : ℤ) (m : ℕ), (m : ℤ) = i + 2 * d →
          HasPointCohomology (L.hom.app _ one) i
            ((ClassicalLanglands.deRhamCohomology Y₀ m).obj (DModule.structureSheaf Y₀).obj)) ∧
        ∀ i : ℤ, i < -2 * (d : ℤ) →
          HasPointCohomology (L.hom.app _ one) i (ModuleCat.of k PUnit)) :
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
            HasPointCohomology (L.hom.app _ one) i (ModuleCat.of k PUnit) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := dmodPullback_clauses_indProper_of_line hP
  exact ⟨h₁, h₂, h₃, h₄, fun hW hq => ⟨h₅ hW hq, fun Y Y₀ d e _ he _ _ _ =>
    ⟨exists_adjunction_toPoint_of_line hP he (hq Y) (hq _),
      fun L adj one h1 => hpoint Y Y₀ d e he hW hq L adj one h1⟩⟩⟩

end DerivedGeometry

end
