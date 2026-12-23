/-
The Poincaré polynomial of the configurations of points of the plane.
-/
import Canon.Lemmas.ConfigurationSpace.ConfigurationBetti

/-!
# Forms of the Poincaré polynomial

The coefficients of `(1 + X) (1 + 2 X) ⋯ (1 + (n - 1) X)` are the elementary symmetric functions
of `1, …, n - 1`, so the ranks of the cohomology of configurations of the plane take both forms.

## Main results

* `ConfigurationSpace.finrank_cohomology_esymm`, `ConfigurationSpace.finrank_cohomology_intCast`.
-/

universe w

open Polynomial AlgebraicTopology

noncomputable section

namespace ConfigurationSpace

/-- The coefficient of a product of linear factors as a sum over subsets. -/
theorem coeff_prod_one_add_C_mul_X (s : Finset ℕ) (k : ℕ) :
    (∏ i ∈ s, (1 + C i * X : ℕ[X])).coeff k = ∑ t ∈ s.powersetCard k, ∏ i ∈ t, i := by
  have h : ∀ t : Finset ℕ, ∏ i ∈ t, (C i * X : ℕ[X]) = C (∏ i ∈ t, i) * X ^ t.card := fun t => by
    rw [Finset.prod_mul_distrib, map_prod, Finset.prod_const]
  rw [Finset.prod_one_add, finsetSum_coeff, Finset.powersetCard_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [h, coeff_C_mul_X_pow]
  exact if_congr eq_comm rfl rfl

variable (R : Type w) [CommRing R] [Nontrivial R] (n k : ℕ)

/-- The rank in degree `k` is the elementary symmetric function of degree `k` of `1, …, n - 1`. -/
theorem finrank_cohomology_esymm :
    Module.finrank R (singularCohomologyB R (Tuples n) R k) =
      ∑ s ∈ (Finset.Icc 1 (n - 1)).powersetCard k, ∏ i ∈ s, i := by
  rw [finrank_cohomology, ← coeff_prod_one_add_C_mul_X]
  refine congrArg (fun p : ℕ[X] => p.coeff k) (Finset.prod_subset ?_ ?_).symm
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact Finset.mem_range.2 (by omega)
  · intro i hi hi'
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc] at hi'
    obtain rfl : i = 0 := by omega
    simp

/-- The rank in degree `k` is the coefficient of `X ^ k` in `∏ (1 + (i + 1) X)`, `i < n - 1`. -/
theorem finrank_cohomology_intCast :
    (Module.finrank R (singularCohomologyB R (Tuples n) R k) : ℤ) =
      (∏ i ∈ Finset.range (n - 1), (1 + C ((i : ℤ) + 1) * X)).coeff k := by
  have e : (∏ i ∈ Finset.range (n - 1), (1 + C ((i : ℤ) + 1) * X)) =
      (∏ i ∈ Finset.range n, (1 + C i * X : ℕ[X])).map (Nat.castRingHom ℤ) := by
    rw [Polynomial.map_prod]
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.prod_range_succ', Nat.add_sub_cancel]
      simp
  rw [e, coeff_map, finrank_cohomology]
  rfl

/-- The cohomology vanishes from degree `n` on. -/
theorem finrank_cohomology_eq_zero (hn : 1 ≤ n) (hk : n ≤ k) :
    Module.finrank R (singularCohomologyB R (Tuples n) R k) = 0 := by
  rw [finrank_cohomology_esymm, Finset.powersetCard_eq_empty.2 (by rw [Nat.card_Icc]; omega),
    Finset.sum_empty]

end ConfigurationSpace
