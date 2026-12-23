/-
The coefficients of a fundamental cycle of a signed point add up to its sign.
-/
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.Bordism.IntervalBordism
import Canon.Lemmas.Bordism.SignedCountInvariant

/-!
# Fundamental cycles of the two signed points

The coefficients of a fundamental cycle of a closed oriented manifold of dimension zero add up
to the sum of the signs of its points.  For the positive point the sum is `1` and for the
negative point it is `-1`; in particular the chain is not zero, and it is not a fundamental
cycle for the opposite orientation.

## Main results

* `BordismB.linearCombination_one_of_isFundamentalCycle_point`,
  `BordismB.linearCombination_one_of_isFundamentalCycle_negPoint`: the two sums.
* `BordismB.exists_isFundamentalCycle_point_ne_zero`: the positive point has a fundamental cycle,
  and it is not the zero chain.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology

namespace BordismB

/-- The coefficients of a fundamental cycle of the positive point add up to `1`. -/
theorem linearCombination_one_of_isFundamentalCycle_point {y : singularChain point.carrier 0}
    (hy : Manifold.IsFundamentalCycle point.orientation y) :
    Finsupp.linearCombination ℤ
      (fun _ : (TopCat.toSSet.obj (TopCat.of point.carrier)) _⦋0⦌ => (1 : ℤ)) y = 1 := by
  classical
  rw [linearCombination_one_of_isFundamentalCycle point hy]
  have : Unique point.carrier := inferInstanceAs (Unique (EuclideanSpace ℝ (Fin 0)))
  rw [finsum_unique, if_pos]
  exact congrArg _ (Subsingleton.elim _ _)

/-- The coefficients of a fundamental cycle of the negative point add up to `-1`. -/
theorem linearCombination_one_of_isFundamentalCycle_negPoint
    {y : singularChain negPoint.carrier 0}
    (hy : Manifold.IsFundamentalCycle negPoint.orientation y) :
    Finsupp.linearCombination ℤ
      (fun _ : (TopCat.toSSet.obj (TopCat.of negPoint.carrier)) _⦋0⦌ => (1 : ℤ)) y = -1 := by
  classical
  rw [linearCombination_one_of_isFundamentalCycle negPoint hy]
  have : Unique negPoint.carrier := inferInstanceAs (Unique (EuclideanSpace ℝ (Fin 0)))
  rw [finsum_unique, if_neg]
  intro h
  have h0 : (default : negPoint.carrier) = (0 : EuclideanSpace ℝ (Fin 0)) :=
    Subsingleton.elim _ _
  rw [h0] at h
  exact Module.Ray.ne_neg_self _ h.symm

/-- The positive point has a fundamental cycle, and it is not the zero chain. -/
theorem exists_isFundamentalCycle_point_ne_zero :
    ∃ y : singularChain point.carrier 0,
      Manifold.IsFundamentalCycle point.orientation y ∧ y ≠ 0 := by
  obtain ⟨y, hy⟩ := point.exists_isFundamentalCycle
  refine ⟨y, hy, fun h => ?_⟩
  have h1 := linearCombination_one_of_isFundamentalCycle_point hy
  rw [h, map_zero] at h1
  exact zero_ne_one h1

end BordismB
