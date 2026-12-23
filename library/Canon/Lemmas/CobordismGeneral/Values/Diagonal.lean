import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# The diagonal of a contractible simplicial set

A simplicial set weakly equivalent to the point is weakly equivalent to its square by the
diagonal.

## Main results

* `HigherCat.IsWeakEquivalence.lift_id_self`: the diagonal is a weak equivalence.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-- The diagonal of a simplicial set weakly equivalent to the point is a weak equivalence. -/
theorem IsWeakEquivalence.lift_id_self {A : SSet.{u}} (hA : IsWeakEquivalence (toUnit A)) :
    IsWeakEquivalence (lift (𝟙 A) (𝟙 A)) := by
  have hfst : IsWeakEquivalence (fst A A) := by
    rw [← whiskerLeft_toUnit_comp_rightUnitor_hom]
    exact (hA.tensor_left A).comp (isWeakEquivalence_of_isIso _)
  refine IsWeakEquivalence.of_comp_right hfst ?_
  rw [lift_fst]
  exact isWeakEquivalence_id A

end HigherCat
