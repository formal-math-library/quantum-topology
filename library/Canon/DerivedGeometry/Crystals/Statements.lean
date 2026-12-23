import Canon.DerivedGeometry.CrystalComparison
import Canon.DerivedGeometry.DerivedStack
import Canon.DerivedGeometry.SchemeStack
import Canon.DerivedGeometry.SmoothVarieties
import Canon.InfinityCat.EquivalentOver
import Canon.InfinityCat.UnitAndTensor

/-!
# Crystals on smooth varieties

The step of geometric Langlands that identifies D-modules, as sheaves on de Rham prestacks, with
complexes of modules over the sheaf of differential operators.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry

namespace DerivedGeometry

open Prestack

/-- Crystals on smooth varieties are D-modules.  Over a field `k` of characteristic zero take the
derived stacks `F X` of smooth separated schemes `X` of finite type, functorially in `X`: they
exist, and for every choice of them the following holds.  Tuples of complexes of left
`D_X`-modules with K-flat quasi-coherent underlying complexes have coCartesian maps along all
maps of schemes and pointed finite sets, the inverse images and tensor products with their
induced action.  One family of modules over the dg points of the `(F X)_dR` compares them with
D-modules: on each `X` it is a localisation at quasi-isomorphisms with values in `D-mod(F X)`
over pointed finite sets, so a symmetric monoidal, in particular `k`-linear, equivalence, and it
carries inverse images to pullback coherently.  Likewise for K-flat quasi-coherent complexes and
`QCoh`, and pullback to `QCoh (F X)` along the natural map is the forgetful functor.  All
complexes of quasi-coherent left `D_X`-modules localise at quasi-isomorphisms to the underlying
infinity-category, compatibly, and `O_X` with its usual action goes to the unit.

Catalogue: qt-thm-w-gl-crystals-on-smooth-varieties
First proved or stated (we believe): Grothendieck (1968), Crystals and the de Rham cohomology of schemes; Gaitsgory–Rozenblyum (2014), Crystals and D-modules. -/
theorem crystals_equiv_dModules (k : Type u) [Field k] [CharZero k] :
    let P := smoothSeparatedFiniteType k
    (∃ (F : P.FullSubcategory ⥤ Prestack k)
      (η : P.ι ⋙ schemeAnimatedPoints k ⟶ F ⋙ ObjectProperty.ι _),
      ∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) ∧
    ∀ (F : P.FullSubcategory ⥤ Prestack k)
      (η : P.ι ⋙ schemeAnimatedPoints k ⟶ F ⋙ ObjectProperty.ι _),
      (∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) →
      HasInverseImagesAndTensors P ∧
      ∃ Φ Λ Φ₀ Λ₀, IsCrystalComparison F Φ Λ ∧ IsQCohComparison F Φ₀ Λ₀ ∧
        ∀ X : P.FullSubcategory,
          (∃ q, IsToDeRham (Y := F.obj X) q) ∧
          (∀ q, IsToDeRham (Y := F.obj X) q → IsForgetfulPullback q (Λ X) (Λ₀ X)) ∧
          ∃ L, IsDModuleLocalization (Λ X) L ∧
            ∃ h K, Nonempty (((isQuasicoherentDModule X.obj).ι.mapHomologicalComplex
                (ComplexShape.up ℤ)).obj K ≅
                  (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
                    (DModule.structureSheaf X.obj).obj) ∧
              SymmetricMonoidalInfinityCategory.IsUnitObject
                ⟨_, qcohProj (deRham (F.obj X)), h⟩ (L.app _ (ComposableArrows.mk₀ K)) := by
  sorry

end DerivedGeometry
