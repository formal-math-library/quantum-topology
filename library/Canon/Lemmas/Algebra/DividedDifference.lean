/-
Linear forms on polynomials that kill the divided differences of a monic polynomial.
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.Ring

/-!
# Divided differences of a monic polynomial

* `Polynomial.eq_zero_of_dividedDifference`: a linear form that kills the multiples of a monic
  `p` and its divided differences at all but finitely many points is zero.
-/

open Filter

namespace Polynomial

variable {k : Type*} [Field k] [Infinite k]

/-- A linear form on polynomials that kills the divided differences of a monic polynomial at all
but finitely many points, and its multiples, is zero. -/
theorem eq_zero_of_dividedDifference {p : k[X]} (hp : p.Monic) (κ : k[X] →ₗ[k] k)
    (hmul : ∀ h, κ (p * h) = 0)
    (hdd : ∀ᶠ u : k in cofinite, ∀ g, p - C (p.eval u) = (X - C u) * g → κ g = 0) : κ = 0 := by
  set d := p.natDegree with hd
  set Q : k[X] := ∑ j ∈ Finset.range (d + 1),
    ∑ i ∈ Finset.range j, C (p.coeff j * κ (X ^ i)) * X ^ (j - 1 - i) with hQ
  have hQ0 : Q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    have hinf : {u : k | ∀ g, p - C (p.eval u) = (X - C u) * g → κ g = 0}.Infinite :=
      Set.infinite_of_finite_compl (Filter.eventually_cofinite.1 hdd)
    refine hinf.mono fun u hu => ?_
    have hg : p - C (p.eval u) = (X - C u) * ∑ j ∈ Finset.range (d + 1),
        C (p.coeff j) * ∑ i ∈ Finset.range j, X ^ i * C u ^ (j - 1 - i) := by
      rw [Finset.mul_sum]
      have h : ∀ j, (X - C u) * (C (p.coeff j) *
          ∑ i ∈ Finset.range j, X ^ i * C u ^ (j - 1 - i)) =
          C (p.coeff j) * X ^ j - C (p.coeff j * u ^ j) := fun j => by
        rw [mul_left_comm, mul_comm (X - C u), geom_sum₂_mul, mul_sub, C_mul, C_pow]
      rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_sub_distrib, hd,
        ← p.as_sum_range_C_mul_X_pow, eval_eq_sum_range, map_sum]
    have h := hu _ hg
    rw [map_sum] at h
    show Q.eval u = 0
    rw [← h, hQ, eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_finsetSum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, ← C_pow,
      show C (p.coeff j) * (X ^ i * C (u ^ (j - 1 - i))) =
        (p.coeff j * u ^ (j - 1 - i)) • X ^ i by
        rw [smul_eq_C_mul, C_mul]; ring, map_smul, smul_eq_mul]
    ring
  have hlow : ∀ m, m < d → κ (X ^ m) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      have h := congrArg (fun t => t.coeff (d - 1 - m)) hQ0
      simp only [hQ, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at h
      rw [Finset.sum_eq_single d] at h
      · rw [Finset.sum_eq_single m] at h
        · rw [if_pos rfl, hd, hp.coeff_natDegree, one_mul] at h
          exact h
        · intro i hi hne
          rw [if_neg]
          simp only [Finset.mem_range] at hi
          omega
        · intro hmem
          exact absurd (Finset.mem_range.mpr hm) hmem
      · intro j hj hne
        refine Finset.sum_eq_zero fun i hi => ?_
        simp only [Finset.mem_range] at hi hj
        split_ifs with heq
        · rw [ih i (by omega) (by omega), mul_zero]
        · rfl
      · intro hmem
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hmem
  refine LinearMap.ext fun h => ?_
  rw [← Polynomial.modByMonic_add_div h p, map_add, hmul, add_zero, LinearMap.zero_apply]
  rcases eq_or_ne (h %ₘ p) 0 with h0 | h0
  · rw [h0, map_zero]
  have hdeg : (h %ₘ p).natDegree < d :=
    (Polynomial.natDegree_lt_natDegree_iff h0).mpr (Polynomial.degree_modByMonic_lt h hp)
  rw [(h %ₘ p).as_sum_range_C_mul_X_pow, map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [← smul_eq_C_mul, map_smul, hlow i (by simp only [Finset.mem_range] at hi; omega),
    smul_zero]

end Polynomial
