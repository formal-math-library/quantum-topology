import Canon.InfinityCat.DerivedCategory.Proofs.ChainLocalization
import Canon.Lemmas.DerivedGeometry.DGModule.DerivedEquivalence
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic

/-!
# Localised semifree modules are the derived infinity-category of homology in degree zero

For a commutative dg algebra `R` without negative degrees whose homology is that in degree zero,
every localisation of semifree `R`-modules at quasi-isomorphisms is equivalent to the derived
infinity-category of `H₀(R)`.

## Main results

* `DerivedGeometry.exists_isEquivalence_derivedInfinityCategory`.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

/-- A localisation of semifree modules at quasi-isomorphisms is the derived infinity-category of
`H₀(R)`, if that is all the homology of `R`. -/
theorem exists_isEquivalence_derivedInfinityCategory (hA : ∀ m < 0, R.obj.deg m = ⊥)
    (hR : ∀ i : ℤ, i ≠ 0 → (DGModule.self R.obj).HomologyVanishes i)
    {L : SSet.{u + 1}} [Quasicategory L] {i : nerve (SemifreeModuleCat R.obj) ⟶ L}
    (hi : IsLocalizationAt (nerveEdges (SemifreeModuleCat.quasiIsomorphisms R.obj)) i) :
    ∃ E : L ⟶ derivedInfinityCategory (ModuleCat.{u} (CommDGAlgCat.zeroHomology R)),
      InfinityCat.IsEquivalence E := by
  obtain ⟨q, hq⟩ := exists_isLocalizationAt_derivedInfinityCategory.{u}
    (ModuleCat.{u} (CommDGAlgCat.zeroHomology R))
  obtain ⟨e, he, -⟩ := exists_isEquivalence_zeroBaseChange hA hR hi hq
  exact ⟨e, he⟩

end DerivedGeometry
