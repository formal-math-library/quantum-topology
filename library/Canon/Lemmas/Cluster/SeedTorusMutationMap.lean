import Canon.Cluster.SeedTorusMutation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.Basic

/-!
# The mutation formulas of seed tori commute with homomorphisms of fields

The formulas of the mutations of seed `X`-tori and of seed `A`-tori are rational expressions in
the coordinates, so a homomorphism of fields carries the value of a formula at a family of
coordinates to its value at the images of the coordinates.
-/

namespace Cluster

namespace CoordinateSeed

variable {I : Type*} [Fintype I] [DecidableEq I] {K L : Type*} [Field K] [Field L]

/-- A homomorphism of fields commutes with the formula of the mutation of seed `X`-tori. -/
theorem IsSeedTorusMap.map_xMutation (f : K →+* L) (s : CoordinateSeed I) (k : I) (x : I → K)
    (i : I) :
    f (IsSeedTorusMap.xMutation s k x i) = IsSeedTorusMap.xMutation s k (fun j => f (x j)) i := by
  unfold IsSeedTorusMap.xMutation
  split_ifs
  · rw [map_inv₀]
  · rw [map_mul, map_zpow₀, map_add, map_one, map_zpow₀]

/-- A homomorphism of fields commutes with the formula of the mutation of seed `A`-tori. -/
theorem IsSeedTorusMap.map_aMutation (f : K →+* L) (s : CoordinateSeed I) (k : I) (a : I → K)
    (i : I) :
    f (IsSeedTorusMap.aMutation s k a i) = IsSeedTorusMap.aMutation s k (fun j => f (a j)) i := by
  unfold IsSeedTorusMap.aMutation
  by_cases hi : i = k
  · subst hi
    rw [Function.update_self, Function.update_self, map_div₀, map_add, map_prod, map_prod]
    simp only [map_pow]
  · rw [Function.update_of_ne hi, Function.update_of_ne hi]

end CoordinateSeed

end Cluster
