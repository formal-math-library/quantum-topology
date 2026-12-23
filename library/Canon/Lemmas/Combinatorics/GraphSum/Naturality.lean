/-
Ring homomorphisms and sums over gatherings.
-/
import Canon.Lemmas.Combinatorics.GraphSum.SetPartition

/-!
# Ring homomorphisms and sums over gatherings
-/

open Finset

namespace GraphSum

/-- Homomorphisms pass through the sums over gatherings. -/
theorem map_setPartitionSum {R R' A H : Type*} [CommRing R] [Algebra ℚ R] [CommRing R']
    [Algebra ℚ R'] [Fintype H] (f : R →+* R') (φ : Multiset A → R) (w : H → A) :
    f (setPartitionSum φ w) = setPartitionSum (fun M => f (φ M)) w := by
  classical
  simp only [setPartitionSum, labelledSum, weight, map_sum, map_mul, map_prod, invFactorial]
  refine sum_congr rfl fun a _ => congrArg (· * _) ?_
  exact RingHom.congr_fun (RingHom.ext_rat (f.comp (algebraMap ℚ R)) (algebraMap ℚ R')) _

end GraphSum
