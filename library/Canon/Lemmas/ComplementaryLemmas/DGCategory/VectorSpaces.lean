import Canon.Lemmas.ComplementaryLemmas.DGCategory.NoncompactAdjoint
import Canon.Lemmas.DerivedGeometry.ZeroSheafPoint
import Canon.Lemmas.FurtherTheory.InfinityCat.InfiniteCopower
import Canon.Lemmas.FurtherNotions.PerfectStacks.DGCategories

/-!
# An exact functor between complexes that does not preserve infinite sums

Over a nonzero ring that contains the rational numbers the sum of infinitely many copies of the ring
is not compact.  The right adjoint of tensoring with it, an infinite product, is an exact and
accessible functor from complexes to complexes that commutes with tensoring by perfect complexes and
does not preserve infinite sums.

## Main results

* `ComplementaryLemmas.DGCategory.exists_not_isCardinalCompact_vect`
* `ComplementaryLemmas.DGCategory.exists_isLinearFunctor_vect_not_preservesSmallColimits`
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat DerivedGeometry FurtherNotions.PerfectModules Cardinal

namespace ComplementaryLemmas.DGCategory

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Over a nonzero ring some complex is not compact. -/
theorem exists_not_isCardinalCompact_vect [Nontrivial k] :
    ∃ x : (underlying (vectProj k) : SSet.{u + 1}) _⦋0⦌, ¬ SSet.IsCardinalCompact.{u} ℵ₀ x := by
  have := locallySmall_moduleCategory (groundSemifree k)
  obtain ⟨x, -, hx⟩ := FurtherTheory.exists_copower_not_isCardinalCompact
    (isStableCategory_moduleCategory (groundSemifree k))
    (isCocomplete_moduleCategory (groundSemifree k))
    (factorsFiniteSums_unit (groundSemifree k))
    (fun _ hX => isZero_of_forall_isShift_unit (groundSemifree k) hX)
    fun h => Prestack.ZeroOnPoint.not_subsingleton_end_ground (k := k) ⟨h.eq_of_src⟩
  exact ⟨x, hx⟩

/-- **Linear functors between DG categories need not be continuous**: an exact accessible functor
from complexes to complexes that commutes with tensoring by perfect complexes and does not preserve
small colimits. -/
theorem exists_isLinearFunctor_vect_not_preservesSmallColimits [Nontrivial k] :
    ∃ (G : commutativeModuleRestriction ((dualFamilies (V := modTensorCategory (groundSemifree k))
          (selfModule.toAlgebra (vectProj k))).ι ≫ selfModule.toBase (vectProj k)) ⟶
        commutativeModuleRestriction ((dualFamilies (V := modTensorCategory (groundSemifree k))
          (selfModule.toAlgebra (vectProj k))).ι ≫ selfModule.toBase (vectProj k)))
      (hG : IsLinearFunctor (associativeMonoidal (dualisables (modTensorCategory
          (groundSemifree k))).proj)
        (dualAction (selfModule.toAlgebra_comp (vectProj k)))
        (dualAction (selfModule.toAlgebra_comp (vectProj k))) G),
      SSet.IsRightExact hG.underlying ∧ IsAccessibleFunctor.{u} hG.underlying ∧
        ¬ SSet.PreservesSmallColimits.{u} hG.underlying := by
  obtain ⟨x, hx⟩ := exists_not_isCardinalCompact_vect (k := k)
  exact exists_isAccessibleFunctor_not_preservesSmallColimits
    (isPresentablySymmetricMonoidal_modTensorCategory (groundSemifree k))
    (isStableCategory_moduleCategory (groundSemifree k))
    (fun u hu => ((compactlyGenerated_modTensorCategory (groundSemifree k)).2 u).2
      (Operators.isDualisable_of_isUnitObject hu)) hx

end ComplementaryLemmas.DGCategory
