import Canon.Cluster.NonnegativeLaurent
import Canon.Cluster.SemifieldSeed.PositiveLaurent
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Tactic

/-!
# Tests of Laurent polynomials with non-negative integer coefficients

For a finite family of non-zero elements they are the sums of natural multiples of monomials with
integer exponents; for the cluster of a seed with trivial coefficients they are its positive
Laurent polynomials.  In one indeterminate `x`: `x⁻¹`, `x` and `(x + 1) / x` are among them, while
`-1`, `1 / 3`, `(x + 1)⁻¹` and `x ^ 2 - x + 1`, which is positive at every positive number, are not.
-/

noncomputable section

namespace Cluster.NonnegativeLaurentTest

section General

variable {ι F : Type*} [Field F]

/-- The members of the family and their inverses are such polynomials. -/
theorem mem_self (u : ι → F) (i : ι) :
    u i ∈ nonnegativeLaurent u ∧ (u i)⁻¹ ∈ nonnegativeLaurent u :=
  ⟨Subsemiring.subset_closure (.inl ⟨i, rfl⟩), Subsemiring.subset_closure (.inr ⟨i, rfl⟩)⟩

/-- The monomials with integer exponents are such polynomials. -/
theorem prod_zpow_mem [Fintype ι] (u : ι → F) (e : ι → ℤ) :
    ∏ i, u i ^ e i ∈ nonnegativeLaurent u := by
  refine Subsemiring.prod_mem _ fun i _ => ?_
  obtain ⟨n, h | h⟩ := (e i).eq_nat_or_neg
  · rw [h, zpow_natCast]
    exact pow_mem (mem_self u i).1 n
  · rw [h, zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_mem (mem_self u i).2 n

/-- For non-zero members these are the sums of natural multiples of the monomials. -/
theorem mem_iff [Fintype ι] (u : ι → F) (hu : ∀ i, u i ≠ 0) (z : F) :
    z ∈ nonnegativeLaurent u ↔
      ∃ c : (ι → ℤ) →₀ ℕ, z = c.sum fun e n => (n : F) * ∏ i, u i ^ e i := by
  classical
  constructor
  · intro h
    have hadd : ∀ c c' : (ι → ℤ) →₀ ℕ, ((c + c').sum fun e n => (n : F) * ∏ i, u i ^ e i) =
        (c.sum fun e n => (n : F) * ∏ i, u i ^ e i) +
          c'.sum fun e n => (n : F) * ∏ i, u i ^ e i := fun c c' =>
      Finsupp.sum_add_index' (fun e => by simp) fun e a b => by rw [Nat.cast_add, add_mul]
    have hone : ∀ e : ι → ℤ, ((Finsupp.single e (1 : ℕ)).sum fun e n => (n : F) * ∏ i, u i ^ e i) =
        ∏ i, u i ^ e i := fun e => by rw [Finsupp.sum_single_index (by simp)]; simp
    induction h using Subsemiring.closure_induction with
    | mem z hz =>
      rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · refine ⟨Finsupp.single (Pi.single i 1) 1, ?_⟩
        rw [hone, Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
        simp
      · refine ⟨Finsupp.single (Pi.single i (-1)) 1, ?_⟩
        rw [hone, Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
        simp
    | zero => exact ⟨0, by simp⟩
    | one => exact ⟨Finsupp.single 0 1, by rw [hone]; simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨c, rfl⟩ := ha
      obtain ⟨c', rfl⟩ := hb
      exact ⟨c + c', (hadd c c').symm⟩
    | mul a b _ _ ha hb =>
      obtain ⟨c, rfl⟩ := ha
      obtain ⟨c', rfl⟩ := hb
      refine ⟨c.sum fun e n => c'.sum fun e' n' => Finsupp.single (e + e') (n * n'), ?_⟩
      rw [Finsupp.sum_sum_index (fun e => by simp) fun e a b => by rw [Nat.cast_add, add_mul],
        Finsupp.sum_mul]
      refine Finsupp.sum_congr fun e _ => ?_
      rw [Finsupp.sum_sum_index (fun e => by simp) fun e a b => by rw [Nat.cast_add, add_mul],
        Finsupp.mul_sum]
      refine Finsupp.sum_congr fun e' _ => ?_
      rw [Finsupp.sum_single_index (by simp)]
      simp only [Pi.add_apply, zpow_add₀ (hu _), Finset.prod_mul_distrib]
      push_cast
      ring
  · rintro ⟨c, rfl⟩
    exact Subsemiring.sum_mem _ fun e _ => mul_mem (natCast_mem _ _) (prod_zpow_mem u e)

/-- With trivial coefficients the positive Laurent polynomials of a seed are those of its
cluster. -/
theorem positiveLaurent_eq {P : Type*} [ClusterAlgebra.CoefficientSemifield P] [Subsingleton P]
    [Algebra (MonoidAlgebra ℤ P) F] (S : SemifieldSeed P F ι) :
    S.positiveLaurent = nonnegativeLaurent S.x := by
  refine le_antisymm (Subsemiring.closure_le.2 ?_) (Subsemiring.closure_le.2 ?_)
  · rintro z ((⟨p, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · rw [Subsingleton.elim p 1]
      simp [SemifieldSeed.coeff, ← MonoidAlgebra.one_def]
    · exact (mem_self S.x i).1
    · exact (mem_self S.x i).2
  · rintro z (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact Subsemiring.subset_closure (.inl (.inr ⟨i, rfl⟩))
    · exact Subsemiring.subset_closure (.inr ⟨i, rfl⟩)

end General

/-- Over `ℚ` the inverse of the member `2` is one, and `-1` is none. -/
theorem values_rat :
    (2⁻¹ : ℚ) ∈ nonnegativeLaurent ![(2 : ℚ)] ∧ (-1 : ℚ) ∉ nonnegativeLaurent ![(2 : ℚ)] := by
  refine ⟨Subsemiring.subset_closure (.inr ⟨0, rfl⟩), fun h => ?_⟩
  have h0 : ∀ z ∈ nonnegativeLaurent ![(2 : ℚ)], 0 ≤ z := fun z hz => by
    induction hz using Subsemiring.closure_induction with
    | mem z hz => rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> fin_cases i <;> norm_num
    | zero => exact le_rfl
    | one => exact zero_le_one
    | add a b _ _ ha hb => exact add_nonneg ha hb
    | mul a b _ _ ha hb => exact mul_nonneg ha hb
  exact absurd (h0 _ h) (by norm_num)

/-- The indeterminate. -/
abbrev x : RatFunc ℚ :=
  RatFunc.X

/-- Times a power of `x` every such polynomial is a polynomial with natural coefficients. -/
theorem exists_polynomial {z : RatFunc ℚ} (hz : z ∈ nonnegativeLaurent ![x]) :
    ∃ (N : ℕ) (p : Polynomial ℕ),
      z * x ^ N = algebraMap (Polynomial ℚ) (RatFunc ℚ) (p.map (Nat.castRingHom ℚ)) := by
  induction hz using Subsemiring.closure_induction with
  | mem z hz =>
    rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · fin_cases i
      exact ⟨0, Polynomial.X, by simp [x]⟩
    · fin_cases i
      exact ⟨1, 1, by simp [x, RatFunc.X_ne_zero]⟩
  | zero => exact ⟨0, 0, by simp⟩
  | one => exact ⟨0, 1, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨N, p, hp⟩ := ha
    obtain ⟨M, q, hq⟩ := hb
    refine ⟨N + M, p * Polynomial.X ^ M + q * Polynomial.X ^ N, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      map_add, map_mul, map_pow, RatFunc.algebraMap_X, ← hp, ← hq]
    ring
  | mul a b _ _ ha hb =>
    obtain ⟨N, p, hp⟩ := ha
    obtain ⟨M, q, hq⟩ := hb
    refine ⟨N + M, p * q, ?_⟩
    rw [Polynomial.map_mul, map_mul, ← hp, ← hq]
    ring

/-- A polynomial is such a Laurent polynomial only if a multiple by a power of `x` has natural
coefficients. -/
theorem exists_map_eq {r : Polynomial ℚ}
    (hr : algebraMap (Polynomial ℚ) (RatFunc ℚ) r ∈ nonnegativeLaurent ![x]) :
    ∃ (N : ℕ) (p : Polynomial ℕ), r * Polynomial.X ^ N = p.map (Nat.castRingHom ℚ) := by
  obtain ⟨N, p, hp⟩ := exists_polynomial hr
  refine ⟨N, p, RatFunc.algebraMap_injective ℚ ?_⟩
  rw [map_mul, map_pow, RatFunc.algebraMap_X]
  exact hp

/-- `x` and `(x + 1) / x`, the exchange variable of type `A₁` with a frozen variable, are such
polynomials. -/
theorem variable_mem :
    x ∈ nonnegativeLaurent ![x] ∧ (x + 1) / x ∈ nonnegativeLaurent ![x] := by
  have h1 : x ∈ nonnegativeLaurent ![x] := (mem_self ![x] 0).1
  exact ⟨h1, div_eq_mul_inv (x + 1) x ▸
    mul_mem (add_mem h1 (one_mem _)) (mem_self ![x] 0).2⟩

/-- Positive values do not suffice: `x ^ 2 - x + 1` is none. -/
theorem positive_values_notMem : x ^ 2 - x + 1 ∉ nonnegativeLaurent ![x] := by
  intro h
  obtain ⟨N, p, hp⟩ := exists_map_eq (r := Polynomial.X ^ 2 - Polynomial.X + 1) (by simpa using h)
  have h1 := congrArg (fun q : Polynomial ℚ => q.coeff (1 + N)) hp
  simp [Polynomial.coeff_mul_X_pow, Polynomial.coeff_one, Polynomial.coeff_X] at h1
  have h2 : (0 : ℚ) ≤ (p.coeff (1 + N) : ℚ) := Nat.cast_nonneg _
  linarith

/-- The coefficients are integers: `1 / 3` is none. -/
theorem third_notMem : (1 / 3 : RatFunc ℚ) ∉ nonnegativeLaurent ![x] := by
  intro h
  obtain ⟨N, p, hp⟩ := exists_map_eq (r := Polynomial.C (1 / 3 : ℚ)) (by simpa using h)
  have h1 := congrArg (fun q : Polynomial ℚ => q.coeff (0 + N)) hp
  simp [Polynomial.coeff_mul_X_pow] at h1
  have h2 : (3 : ℚ) * p.coeff N = 1 := by rw [← h1]; norm_num
  have h3 : 3 * p.coeff N = 1 := by exact_mod_cast h2
  omega

/-- Only monomials are inverted: `(x + 1)⁻¹` is none. -/
theorem inv_add_one_notMem : (x + 1)⁻¹ ∉ nonnegativeLaurent ![x] := by
  intro h
  obtain ⟨N, p, hp⟩ := exists_polynomial h
  have hne : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X + 1) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).2 fun h0 => by
      simpa using congrArg (fun q : Polynomial ℚ => q.eval 0) h0
  have h1 : Polynomial.X ^ N = (Polynomial.X + 1) * p.map (Nat.castRingHom ℚ) := by
    apply RatFunc.algebraMap_injective ℚ
    rw [map_mul, ← hp, map_pow, RatFunc.algebraMap_X, ← mul_assoc,
      show algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X + 1) = x + 1 by simp [x],
      mul_inv_cancel₀ (by simpa [x] using hne), one_mul]
  have h2 := congrArg (fun q : Polynomial ℚ => q.eval (-1)) h1
  simp at h2

end Cluster.NonnegativeLaurentTest

end
