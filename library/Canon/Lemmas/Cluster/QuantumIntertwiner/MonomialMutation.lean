/-
The monomial part of a mutation on the positive points of the feed `A`-torus.
-/
import Canon.Cluster.FeedAMutationParts
import Canon.Cluster.QuantumIntertwiner
import Canon.Cluster.QuantumXVariety

/-!
# The monomial part of a mutation in logarithms

Fock and Goncharov write the mutation `μ_k` of the feed `A`-torus as an automorphism followed by
the monomial map `μ'_k`.  On the points with positive coordinates `A_j = exp a_j` the latter is
linear in the logarithms `a_j`.

## Main results

* `Cluster.Feed.eq_logMutationPrime_iff`: `Cluster.RationalFeed.logMutationPrime` is the linear map
  of logarithms that `μ'_k` induces.
-/

namespace Cluster.Feed

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A linear map of logarithmic coordinates is `Cluster.RationalFeed.logMutationPrime` if and only
if it becomes the monomial part `μ'_k` of the mutation of the feed `A`-torus on exponentials. -/
theorem eq_logMutationPrime_iff (f : Feed I) (k : I) (L : (I → ℝ) →ₗ[ℝ] (I → ℝ)) :
    L = f.toRationalFeed.logMutationPrime k ↔
      ∀ a, (fun j => Real.exp (L a j)) = (f.aMutationParts k fun j => Real.exp (a j)).2.2 := by
  have h (a : I → ℝ) : (f.aMutationParts k fun j => Real.exp (a j)).2.2 =
      fun j => Real.exp (f.toRationalFeed.logMutationPrime k a j) := by
    refine Eq.trans (congrArg (Function.update _ k) ?_)
      (Function.comp_update Real.exp a k (f.toRationalFeed.logMonomialMinus k a - a k)).symm
    simp only [Real.exp_sub, RationalFeed.logMonomialMinus, FunLike.coe_sum, Finset.sum_apply,
      Real.exp_sum]
    refine congrArg (· / Real.exp (a k)) (Finset.prod_congr rfl fun j _ => ?_)
    change _ = Real.exp (((max (-f.ε k j) 0 : ℤ) : ℝ) * a j)
    rw [← Int.toNat_eq_max, Int.cast_natCast, Real.exp_nat_mul]
  simp only [h, funext_iff, Real.exp_eq_exp]
  exact ⟨fun hL a j => by rw [hL], fun hL => LinearMap.ext fun a => funext (hL a)⟩

end Cluster.Feed
