import Canon.ClassicalLanglands.DeRhamCohomology
import Canon.DerivedGeometry.DG.Comparison
import Canon.DerivedGeometry.DeRhamHomotopy
import Canon.DerivedGeometry.IndProperMap
import Canon.DerivedGeometry.LocallyAlmostFiniteType
import Canon.DerivedGeometry.PointCohomology
import Canon.DerivedGeometry.UnderlyingScheme
import Canon.InfinityCat.LeftBaseChange
import Canon.InfinityCat.LeftProjectionMap
import Canon.InfinityCat.UnitAndTensor

/-!
# Pushforward of D-modules along ind-proper maps

The step of geometric Langlands that gives `f_!` for maps which are ind-proper on reduced points.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry

namespace DerivedGeometry

open Prestack SymmetricMonoidalInfinityCategory

/-- Pushforward along ind-proper maps.  Let `k` be a field of characteristic zero, the dg algebras
being a model of the animated algebras; D-modules on prestacks form symmetric monoidal
infinity-categories and their pullbacks are symmetric monoidal functors.  Let `f : Y ⟶ Z` be a
map of prestacks locally almost of finite type that is ind-proper on reduced algebras.  Then `f^*`
has a left adjoint `f_!`.  For
`g : Z' ⟶ Z` with `Z'` locally almost of finite type the base change `f'` has one as well, and
the exchange maps `f'_! g'^* → g^* f_!`, the mates of the transformation of pullbacks to the
fibre product, are equivalences; so are the projection maps `f_! (F ⊗ f^* G) → f_! F ⊗ G`.  For
`Z` the point and a prestack `Y` with underlying scheme `Y₀` smooth and proper of pure dimension
`d`, the complex `f_! 1` has in degree `i` the algebraic de Rham cohomology of `Y₀` in degree
`i + 2d`, and nothing below degree `-2d`.

Catalogue: qt-thm-w-gl-left-adjoint-along-ind-proper-maps
First proved or stated (we believe): Gaitsgory (2013), Contractibility of the space of rational maps. -/
theorem dmod_leftAdjoint_indProper (k : Type u) [Field k] [CharZero k] :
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
            HasPointCohomology (L.hom.app _ one) i (ModuleCat.of k PUnit) := sorry

end DerivedGeometry
