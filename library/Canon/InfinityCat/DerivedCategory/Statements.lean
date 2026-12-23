import Canon.InfinityCat.AccessibleTStructure
import Canon.InfinityCat.DerivedCategory
import Canon.InfinityCat.EquivalentOver
import Canon.InfinityCat.Localization
import Canon.InfinityCat.RightComplete
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic

/-!
# The derived infinity-category of a Grothendieck abelian category

## Main statements

* `InfinityCat.derivedInfinityCategory_localization_and_tStructure`: it is the localisation of
  chain complexes at quasi-isomorphisms, it is presentable and stable, and homology gives it a
  t-structure whose heart is the abelian category.
-/

universe w v u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- For a Grothendieck abelian category `A` the differential graded nerve of the fibrant chain
complexes is the localisation of the nerve of all chain complexes at quasi-isomorphisms,
compatibly with the inclusion of the fibrant ones.  It is presentable and stable; the objects
without homology in negative degrees and those without homology in positive degrees form a
t-structure that is accessible, right complete and has coconnective part closed under small
filtered colimits; homology in degree `0` identifies its heart with `A`.

Catalogue: qt-thm-w-gl-derived-category-with-t-structure
First proved or stated (we believe): Beke (2000), Sheafifiable homotopy model categories; Lurie (2017), Higher Algebra. -/
theorem derivedInfinityCategory_localization_and_tStructure (A : Type u) [Category.{v} A]
    [Abelian A] [IsGrothendieckAbelian.{w} A] :
    ∃ _ : Quasicategory (derivedInfinityCategory A),
      (∃ L : nerve (ChainComplex A ℤ) ⟶ derivedInfinityCategory A,
        IsLocalization L {e | QuasiIso (e : ComposableArrows (ChainComplex A ℤ) 1).hom} ∧
          AreNaturallyEquivalentOver (stdSimplex.isTerminalObj₀.from (derivedInfinityCategory A))
            (nerveMap (IsFibrantComplex A).ι ≫ L) (derivedOfFibrant A)) ∧
      IsPresentable.{w} (derivedInfinityCategory A) ∧
      IsStableCategory (derivedInfinityCategory A) ∧
      IsTStructure (derivedInfinityCategory A) (derivedGE A 0) (derivedLE A 0) ∧
      IsAccessibleTStructure.{w} (derivedInfinityCategory A) (derivedGE A 0)
        (derivedLE A 0) ∧
      IsRightComplete (derivedInfinityCategory A) (derivedGE A 0) (derivedLE A 0) ∧
      IsClosedUnderFilteredColimits.{w} (derivedInfinityCategory A) (derivedLE A 0) ∧
      IsEquivalence ((fullSubcomplex (derivedInfinityCategory A)
        (derivedGE A 0 ∩ derivedLE A 0)).ι ≫ derivedHomologyZero A) := sorry

end InfinityCat
