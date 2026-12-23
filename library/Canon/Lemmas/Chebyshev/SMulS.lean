import Mathlib.Data.Nat.Dist
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The product of two Chebyshev polynomials `S`

The rescaled Chebyshev polynomials of the second kind, `S₀ = 1`, `S₁ = X`,
`S_{n+2} = X S_{n+1} - S_n`, multiply by the Clebsch–Gordan rule
`S_m S_n = S_{|m-n|} + S_{|m-n|+2} + ⋯ + S_{m+n}`, and they form a basis of the module of
polynomials over any commutative ring: they are linearly independent and span it.
-/

namespace Polynomial

section Triangular

variable {A : Type*} [CommRing A]

/-- Polynomials `p n`, `n ≥ 0`, of degree at most `n` in which the coefficient of `X ^ n` is `1`
are linearly independent, over any commutative ring. -/
theorem linearIndependent_of_coeff_self {p : ℕ → A[X]} (hd : ∀ n, (p n).natDegree ≤ n)
    (hc : ∀ n, (p n).coeff n = 1) : LinearIndependent A p := by
  classical
  rw [linearIndependent_iff']
  intro s g hg
  by_contra hne
  push Not at hne
  obtain ⟨i, hi, hgi⟩ := hne
  have htne : (s.filter fun i => g i ≠ 0).Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, hgi⟩⟩
  have hi₀ := (s.filter fun i => g i ≠ 0).max'_mem htne
  have h0 := congrArg (fun f => f.coeff ((s.filter fun i => g i ≠ 0).max' htne)) hg
  simp only [finsetSum_coeff, coeff_smul, smul_eq_mul, coeff_zero] at h0
  rw [Finset.sum_eq_single ((s.filter fun i => g i ≠ 0).max' htne)] at h0
  · rw [hc, mul_one] at h0
    exact (Finset.mem_filter.1 hi₀).2 h0
  · intro j hj hne'
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hd j) hlt), mul_zero]
    · have : g j = 0 := by
        by_contra hgj
        exact absurd ((s.filter fun i => g i ≠ 0).le_max' j (Finset.mem_filter.2 ⟨hj, hgj⟩))
          (not_le.2 hgt)
      rw [this, zero_mul]
  · intro h
    exact absurd (Finset.mem_filter.1 hi₀).1 h

/-- Polynomials `p n`, `n ≥ 0`, of degree at most `n` in which the coefficient of `X ^ n` is `1`
span the module of all polynomials, over any commutative ring. -/
theorem span_range_eq_top_of_coeff_self {p : ℕ → A[X]} (hd : ∀ n, (p n).natDegree ≤ n)
    (hc : ∀ n, (p n).coeff n = 1) : Submodule.span A (Set.range p) = ⊤ := by
  have hX : ∀ n, (X : A[X]) ^ n ∈ Submodule.span A (Set.range p) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have e : (X : A[X]) ^ n = p n - (p n - X ^ n) := by ring
      rw [e]
      refine Submodule.sub_mem _ (Submodule.subset_span ⟨n, rfl⟩) ?_
      have hq : p n - X ^ n = ∑ i ∈ Finset.range n, (p n).coeff i • (X : A[X]) ^ i := by
        ext k
        simp only [coeff_sub, coeff_X_pow, finsetSum_coeff, coeff_smul, smul_eq_mul, mul_ite,
          mul_one, mul_zero]
        rcases lt_trichotomy k n with hk | rfl | hk
        · rw [if_neg hk.ne, sub_zero, Finset.sum_ite_eq, if_pos (Finset.mem_range.2 hk)]
        · rw [if_pos rfl, hc, sub_self, Finset.sum_ite_eq, if_neg (by simp)]
        · rw [if_neg hk.ne', sub_zero, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hd n) hk),
            Finset.sum_ite_eq, if_neg (by simp [hk.le])]
      rw [hq]
      exact Submodule.sum_mem _ fun i hi =>
        Submodule.smul_mem _ _ (ih i (Finset.mem_range.1 hi))
  rw [eq_top_iff]
  intro f _
  rw [f.as_sum_range_C_mul_X_pow]
  exact Submodule.sum_mem _ fun i _ => by
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (hX i)

end Triangular

end Polynomial

namespace Polynomial.Chebyshev

variable (R : Type*) [CommRing R]

/-- For a natural number `m` and an integer `n`, `S_m S_n = ∑_{j=0}^{m} S_{n+m-2j}`. -/
theorem S_mul_S_int (m : ℕ) (n : ℤ) :
    S R m * S R n = ∑ j ∈ Finset.range (m + 1), S R (n + m - 2 * j) := by
  induction m using Nat.twoStepInduction generalizing n with
  | zero => simp
  | one =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h := S_add_one R n
    push_cast
    rw [S_one, show n + 1 - 2 = n - 1 by ring, sub_zero, h]
    ring
  | more m ih0 ih1 =>
    have e : S R ((m + 2 : ℕ) : ℤ) = X * S R ((m + 1 : ℕ) : ℤ) - S R (m : ℤ) := by
      push_cast
      exact S_add_two R m
    rw [e, sub_mul, mul_assoc, ih1, ih0, Finset.mul_sum]
    have hX : ∀ j : ℕ, X * S R (n + (m + 1 : ℕ) - 2 * j) =
        S R (n + (m + 2 : ℕ) - 2 * j) + S R (n + m - 2 * j) := fun j => by
      have h := S_add_one R (n + (m + 1 : ℕ) - 2 * j)
      push_cast at h ⊢
      rw [show n + (m + 2) - 2 * (j : ℤ) = n + (m + 1) - 2 * j + 1 by ring,
        show n + m - 2 * (j : ℤ) = n + (m + 1) - 2 * j - 1 by ring, h]
      ring
    rw [Finset.sum_congr rfl fun j _ => hX j, Finset.sum_add_distrib,
      Finset.sum_range_succ (fun j => S R (n + m - 2 * j)) (m + 1),
      Finset.sum_range_succ (fun j => S R (n + (m + 2 : ℕ) - 2 * j)) (m + 2)]
    have e2 : S R (n + m - 2 * ((m + 1 : ℕ) : ℤ)) =
        S R (n + ((m + 2 : ℕ) : ℤ) - 2 * ((m + 2 : ℕ) : ℤ)) := by
      congr 1
      push_cast
      ring
    rw [e2]
    ring

/-- The Clebsch–Gordan rule for the polynomials `S`: for natural numbers `m` and `n`,
`S_m S_n = S_{|m-n|} + S_{|m-n|+2} + ⋯ + S_{m+n}`, a sum of `min m n + 1` terms. -/
theorem S_mul_S (m n : ℕ) :
    S R m * S R n = ∑ j ∈ Finset.range (min m n + 1), S R ((Nat.dist m n + 2 * j : ℕ) : ℤ) := by
  wlog h : m ≤ n generalizing m n
  · rw [mul_comm, this n m (le_of_not_ge h), min_comm, Nat.dist_comm]
  rw [min_eq_left h, S_mul_S_int, Nat.dist_eq_sub_of_le h,
    ← Finset.sum_range_reflect (fun j => S R ((n - m + 2 * j : ℕ) : ℤ))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  congr 1
  omega

/-- The polynomial `S_n` has degree at most `n`, and its coefficient of `X ^ n` is `1`. -/
theorem natDegree_S_le_and_coeff_S (n : ℕ) :
    ((S R n).natDegree ≤ n ∧ (S R n).coeff n = 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => exact ⟨by simpa using natDegree_X_le, by simp⟩
  | more n ih0 ih1 =>
    have e : S R ((n + 2 : ℕ) : ℤ) = X * S R ((n + 1 : ℕ) : ℤ) - S R (n : ℤ) := by
      push_cast
      exact S_add_two R n
    rw [e]
    constructor
    · refine (natDegree_sub_le _ _).trans (max_le ?_ (ih0.1.trans (by omega)))
      exact natDegree_mul_le.trans ((add_le_add natDegree_X_le ih1.1).trans (by omega))
    · rw [coeff_sub, coeff_X_mul, ih1.2,
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ih0.1 (by omega)), sub_zero]

/-- The polynomials `S_n`, `n ≥ 0`, are linearly independent. -/
theorem linearIndependent_S : LinearIndependent R fun n : ℕ => S R n :=
  linearIndependent_of_coeff_self (fun n => (natDegree_S_le_and_coeff_S R n).1)
    fun n => (natDegree_S_le_and_coeff_S R n).2

/-- The polynomials `S_n`, `n ≥ 0`, span the module of polynomials. -/
theorem span_range_S : Submodule.span R (Set.range fun n : ℕ => S R n) = ⊤ :=
  span_range_eq_top_of_coeff_self (fun n => (natDegree_S_le_and_coeff_S R n).1)
    fun n => (natDegree_S_le_and_coeff_S R n).2

end Polynomial.Chebyshev
