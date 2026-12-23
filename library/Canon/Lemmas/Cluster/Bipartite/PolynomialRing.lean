/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Data.Fintype.Sum

/-!
# The polynomial ring of a cluster and its neighbours

In the polynomial ring in `x_i` and `x'_i` let `f_k = x_k x'_k - ∏ x_j`, the product over a set of
vertices `j` without `k`.  An element that is a Laurent polynomial in the `x_i` and, for each `k`,
in the `x_i` (`i ≠ k`), `x'_k` and the `f_i`, is a polynomial.

## Main definitions

* `Cluster.frozenElement`: the element `f_k`.
* `Cluster.clusterToNeighbours`: the substitution of `f_k` for the second variables.

## Main statements

* `Cluster.prod_X_pow_dvd_of_neighbours`.
* `Cluster.exists_prod_X_pow_mul_mem_range`.
-/

namespace Cluster

open MvPolynomial

/-- A monomial divides a polynomial exactly when it is below all its monomials. -/
theorem monomial_one_dvd_iff_forall_le {σ R : Type*} [CommSemiring R] {e : σ →₀ ℕ}
    {p : MvPolynomial σ R} : monomial e (1 : R) ∣ p ↔ ∀ d ∈ p.support, e ≤ d := by
  classical
  rw [monomial_one_dvd_iff_modMonomial_eq_zero]
  constructor
  · intro h d hd
    by_contra hle
    refine mem_support_iff.1 hd ?_
    rw [← coeff_modMonomial_of_not_le p hle, h, coeff_zero]
  · intro h
    ext d
    rw [coeff_zero]
    by_cases hle : e ≤ d
    · exact coeff_modMonomial_of_le p hle
    · rw [coeff_modMonomial_of_not_le p hle]
      exact notMem_support_iff.1 fun hd => hle (h d hd)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ι → Finset ι)

/-- The element `f_k = x_k x'_k - ∏ x_j`. -/
noncomputable def frozenElement (k : ι) : MvPolynomial (ι ⊕ ι) ℤ :=
  X (Sum.inl k) * X (Sum.inr k) - ∏ j ∈ N k, X (Sum.inl j)

/-- The substitution of the `f_k` for the second variables. -/
noncomputable def clusterToNeighbours : MvPolynomial (ι ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial (ι ⊕ ι) ℤ :=
  aeval (Sum.elim (fun i => X (Sum.inl i)) (frozenElement N))

/-- Every polynomial times a monomial in the first variables is one in the first variables and
the `f_k`. -/
theorem exists_prod_X_pow_mul_mem_range (p : MvPolynomial (ι ⊕ ι) ℤ) :
    ∃ M : ℕ, (∏ i, (X (Sum.inl i) : MvPolynomial (ι ⊕ ι) ℤ)) ^ M * p ∈
      (clusterToNeighbours N).range := by
  have hU : (∏ i, (X (Sum.inl i) : MvPolynomial (ι ⊕ ι) ℤ)) ∈ (clusterToNeighbours N).range :=
    prod_mem fun i _ => ⟨X (Sum.inl i), by simp [clusterToNeighbours]⟩
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, by rw [pow_zero, one_mul]; exact ⟨C a, by simp [clusterToNeighbours]⟩⟩
  | add a b ha hb =>
    obtain ⟨M, hM⟩ := ha
    obtain ⟨M', hM'⟩ := hb
    refine ⟨M + M', ?_⟩
    rw [mul_add, pow_add, mul_comm (_ ^ M) (_ ^ M'), mul_assoc, mul_comm (_ ^ M') (_ ^ M),
      mul_assoc]
    exact add_mem (mul_mem (pow_mem hU _) hM) (mul_mem (pow_mem hU _) hM')
  | mul_X a s ha =>
    obtain ⟨M, hM⟩ := ha
    rcases s with i | k
    · exact ⟨M, by
        rw [← mul_assoc]
        exact mul_mem hM ⟨X (Sum.inl i), by simp [clusterToNeighbours]⟩⟩
    · refine ⟨M + 1, ?_⟩
      have h : (∏ i, (X (Sum.inl i) : MvPolynomial (ι ⊕ ι) ℤ)) ^ (M + 1) * (a * X (Sum.inr k)) =
          ((∏ i, X (Sum.inl i)) ^ M * a) * ((∏ i ∈ Finset.univ.erase k, X (Sum.inl i)) *
            (frozenElement N k + ∏ j ∈ N k, X (Sum.inl j))) := by
        rw [frozenElement, sub_add_cancel, pow_succ,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        ring
      rw [h]
      exact mul_mem hM (mul_mem (prod_mem fun i _ => ⟨X (Sum.inl i), by simp [clusterToNeighbours]⟩)
        (add_mem ⟨X (Sum.inr k), by simp [clusterToNeighbours]⟩
          (prod_mem fun i _ => ⟨X (Sum.inl i), by simp [clusterToNeighbours]⟩)))

/-- **Polynomiality.** If `r` divided by a monomial in the `x_i` is, for each `k`, also a quotient
by a monomial in the `x_i` (`i ≠ k`), `x'_k` and the `f_i`, then the monomial divides `r`. -/
theorem prod_X_pow_dvd_of_neighbours (hN : ∀ k, k ∉ N k) {r : MvPolynomial (ι ⊕ ι) ℤ} {M : ℕ}
    (h : ∀ k, ∃ (L : ℕ) (r' : MvPolynomial (ι ⊕ ι) ℤ),
      r * ((∏ j ∈ Finset.univ.erase k, X (Sum.inl j)) * X (Sum.inr k) *
        ∏ j, frozenElement N j) ^ L = r' * (∏ j, X (Sum.inl j)) ^ M) :
    (∏ i, X (Sum.inl i) : MvPolynomial (ι ⊕ ι) ℤ) ^ M ∣ r := by
  have hmon : (∏ i, (X (Sum.inl i) : MvPolynomial (ι ⊕ ι) ℤ)) ^ M =
      monomial (∑ i, Finsupp.single (Sum.inl i) M) 1 := by
    rw [← Finset.prod_pow, monomial_sum_one]
    exact Finset.prod_congr rfl fun i _ => X_pow_eq_monomial
  rw [hmon, monomial_one_dvd_iff_forall_le]
  intro d hd s
  rcases s with k | k
  swap
  · simp [Finsupp.finsetSum_apply]
  obtain ⟨L, r', hr'⟩ := h k
  have hk : (X (Sum.inl k) : MvPolynomial (ι ⊕ ι) ℤ) ^ M ∣ r := by
    refine (X_prime (i := Sum.inl k)).pow_dvd_of_dvd_mul_right M (fun hdvd => ?_)
      ⟨r' * (∏ j ∈ Finset.univ.erase k, X (Sum.inl j)) ^ M, hr'.trans ?_⟩
    · -- a point on the hyperplane `x_k = 0` off the zeros of the other factors
      let v : ι ⊕ ι → ℤ := Sum.elim (fun i => if i = k then 0 else 1) fun _ => 2
      obtain ⟨c, hc⟩ := (X_prime (i := Sum.inl k)).dvd_of_dvd_pow hdvd
      have h0 := congrArg (MvPolynomial.eval v) hc
      rw [map_mul (MvPolynomial.eval v) (X _), eval_X, show v (Sum.inl k) = 0 by simp [v],
        zero_mul, map_mul, map_mul, map_prod, map_prod, eval_X] at h0
      refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j hj => ?_) (by simp [v]))
        (Finset.prod_ne_zero_iff.2 fun j _ => ?_) h0
      · simp [v, Finset.ne_of_mem_erase hj]
      · rw [frozenElement, map_sub, map_mul, eval_X, eval_X, map_prod]
        simp only [eval_X, v, Sum.elim_inl, Sum.elim_inr]
        rcases eq_or_ne j k with rfl | hjk
        · rw [if_pos rfl, Finset.prod_eq_one fun i hi =>
              if_neg fun (e : i = j) => hN j (by rwa [e] at hi)]
          norm_num
        · rw [if_neg hjk]
          intro h2
          have hle : ∀ T : Finset ι, (∏ i ∈ T, if i = k then (0 : ℤ) else 1) ≤ 1 := fun T =>
            Finset.prod_le_one (fun i _ => by split_ifs <;> norm_num)
              fun i _ => by split_ifs <;> norm_num
          have := hle (N j)
          omega
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      ring
  rw [X_pow_eq_monomial, monomial_one_dvd_iff_forall_le] at hk
  have hd' := hk d hd (Sum.inl k)
  rw [Finsupp.single_eq_same] at hd'
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single k]
  · rwa [Finsupp.single_eq_same]
  · intro i _ hik
    exact Finsupp.single_eq_of_ne fun e => hik (Sum.inl_injective e).symm
  · exact fun h => absurd (Finset.mem_univ k) h

end Cluster
