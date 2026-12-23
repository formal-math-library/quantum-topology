/-
The Betti numbers of the configurations of points of the plane.
-/
import Canon.Lemmas.ConfigurationSpace.ConfigurationCohomology
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Freeness and ranks of the cohomology of configurations of the plane

By induction on the number of points each cohomology group of the ordered configurations of the
plane is free of finite rank, and the ranks are the coefficients of `∏ (1 + i X)` over `i < n`.

## Main results

* `ConfigurationSpace.free_finite_cohomology`: freeness and finiteness.
* `ConfigurationSpace.finrank_cohomology`: the ranks.
-/

universe w

open CategoryTheory Simplicial Opposite DirectSum AlgebraicTopology Polynomial

noncomputable section

namespace ConfigurationSpace

variable (R : Type w) [CommRing R]

/-- The configurations of no point have no cohomology of positive degree. -/
theorem subsingleton_cohomology_zero (k : ℕ) :
    Subsingleton (singularCohomologyB R (Tuples 0) R (k + 1)) := by
  have : Subsingleton (Tuples 0) := ⟨fun x y => Subtype.ext (funext fun i => i.elim0)⟩
  exact subsingleton_singularCohomology_of_subsingleton R _ R k.succ_ne_zero

/-- The step in degree `k + 1`, as a linear equivalence. -/
def addPointEquiv (n k : ℕ) :
    (singularCohomologyB R (Tuples n) R (k + 1) ×
        (Fin n → singularCohomologyB R (Tuples n) R k)) ≃ₗ[R]
      singularCohomologyB R (Tuples (n + 1)) R (k + 1) :=
  LinearEquiv.ofBijective (addPointDegree R n k) (bijective_addPointDegree R n k)

/-- **Every cohomology group of the configurations is free of finite rank.** -/
theorem free_finite_cohomology (n k : ℕ) :
    Module.Free R (singularCohomologyB R (Tuples n) R k) ∧
      Module.Finite R (singularCohomologyB R (Tuples n) R k) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      have := pathConnectedSpace 0
      exact ⟨Module.Free.of_equiv (singularCohomologyZeroEquivOfPathConnected R (Tuples 0) R).symm,
        Module.Finite.equiv (singularCohomologyZeroEquivOfPathConnected R (Tuples 0) R).symm⟩
    | succ k =>
      have := subsingleton_cohomology_zero R k
      exact ⟨inferInstance, inferInstance⟩
  | succ n ih =>
    cases k with
    | zero =>
      have := pathConnectedSpace (n + 1)
      exact ⟨Module.Free.of_equiv
          (singularCohomologyZeroEquivOfPathConnected R (Tuples (n + 1)) R).symm,
        Module.Finite.equiv (singularCohomologyZeroEquivOfPathConnected R (Tuples (n + 1)) R).symm⟩
    | succ k =>
      have h1 := (ih (k + 1)).1
      have h2 := (ih (k + 1)).2
      have h3 := (ih k).1
      have h4 := (ih k).2
      exact ⟨Module.Free.of_equiv (addPointEquiv R n k), Module.Finite.equiv (addPointEquiv R n k)⟩

/-- The coefficients of the product with one more linear factor. -/
theorem coeff_prod_range_succ (n k : ℕ) :
    (∏ i ∈ Finset.range (n + 1), (1 + C i * X : ℕ[X])).coeff (k + 1) =
      (∏ i ∈ Finset.range n, (1 + C i * X : ℕ[X])).coeff (k + 1) +
        n * (∏ i ∈ Finset.range n, (1 + C i * X : ℕ[X])).coeff k := by
  rw [Finset.prod_range_succ, mul_add, mul_one, coeff_add, ← mul_assoc, coeff_mul_X,
    coeff_mul_C, mul_comm _ n]

/-- **The ranks are the coefficients of `∏ (1 + i X)`, `i < n`.** -/
theorem finrank_cohomology [Nontrivial R] (n k : ℕ) :
    Module.finrank R (singularCohomologyB R (Tuples n) R k) =
      (∏ i ∈ Finset.range n, (1 + C i * X : ℕ[X])).coeff k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      have := pathConnectedSpace 0
      rw [(singularCohomologyZeroEquivOfPathConnected R (Tuples 0) R).finrank_eq,
        Module.finrank_self, Finset.range_zero, Finset.prod_empty, coeff_one_zero]
    | succ k =>
      have := subsingleton_cohomology_zero R k
      rw [Module.finrank_zero_of_subsingleton, Finset.range_zero, Finset.prod_empty, coeff_one,
        if_neg k.succ_ne_zero]
  | succ n ih =>
    cases k with
    | zero =>
      have := pathConnectedSpace (n + 1)
      rw [(singularCohomologyZeroEquivOfPathConnected R (Tuples (n + 1)) R).finrank_eq,
        Module.finrank_self, coeff_zero_eq_eval_zero, eval_prod,
        Finset.prod_eq_one fun i _ => by simp]
    | succ k =>
      have h1 := (free_finite_cohomology R n (k + 1)).1
      have h2 := (free_finite_cohomology R n (k + 1)).2
      have h3 := (free_finite_cohomology R n k).1
      have h4 := (free_finite_cohomology R n k).2
      rw [← (addPointEquiv R n k).finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ih (k + 1), ih k,
        coeff_prod_range_succ]

end ConfigurationSpace
