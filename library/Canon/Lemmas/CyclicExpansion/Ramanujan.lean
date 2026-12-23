import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Basic

/-!
# Sums over the primitive roots of unity

The sum of the `k`-th powers of the complex primitive `n`-th roots of unity (a sum of Ramanujan)
is bounded independently of `n` when `k ≠ 0`, while the number `φ(n)` of these roots tends to
infinity with `n`.  Hence a trigonometric polynomial `Q(ζ) = ∑_i κ_i ζ ^ (ε i)` with distinct
exponents has the mean square `∑_i κ_i ^ 2` over the primitive `n`-th roots of unity, up to
`O(1/φ(n))`.
-/

namespace CyclicExpansion

open Finset Polynomial ArithmeticFunction

open scoped ArithmeticFunction.Moebius

/-- The sum of the `k`-th powers of all complex `n`-th roots of unity is `n` if `n` divides `k`
and `0` otherwise. -/
theorem sum_nthRootsFinset_zpow (n : ℕ) (hn : 0 < n) (k : ℤ) :
    ∑ ζ ∈ nthRootsFinset n (1 : ℂ), ζ ^ k = if (n : ℤ) ∣ k then (n : ℂ) else 0 := by
  have hω := Complex.isPrimitiveRoot_exp n hn.ne'
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / n) with hωdef
  split_ifs with hdvd
  · have hone : ∀ ζ ∈ nthRootsFinset n (1 : ℂ), ζ ^ k = 1 := by
      intro ζ hζ
      rw [mem_nthRootsFinset hn] at hζ
      obtain ⟨m, rfl⟩ := hdvd
      rw [zpow_mul, zpow_natCast, hζ, one_zpow]
    rw [sum_congr rfl hone, sum_const, hω.card_nthRootsFinset, nsmul_eq_mul, mul_one]
  · have hω0 : ω ≠ 0 := hω.ne_zero hn.ne'
    have hωk : ω ^ k ≠ 1 := fun h => hdvd ((hω.zpow_eq_one_iff_dvd k).mp h)
    have hperm : ∑ ζ ∈ nthRootsFinset n (1 : ℂ), ζ ^ k =
        ∑ ζ ∈ nthRootsFinset n (1 : ℂ), (ω * ζ) ^ k := by
      refine (sum_nbij' (fun ζ => ω * ζ) (fun ζ => ω⁻¹ * ζ) ?_ ?_ ?_ ?_ ?_).symm
      · intro ζ hζ
        rw [mem_nthRootsFinset hn] at hζ ⊢
        rw [mul_pow, hζ, hω.pow_eq_one, one_mul]
      · intro ζ hζ
        rw [mem_nthRootsFinset hn] at hζ ⊢
        rw [mul_pow, hζ, inv_pow, hω.pow_eq_one, inv_one, one_mul]
      · intro ζ _
        rw [← mul_assoc, inv_mul_cancel₀ hω0, one_mul]
      · intro ζ _
        rw [← mul_assoc, mul_inv_cancel₀ hω0, one_mul]
      · intro ζ _
        rfl
    have hmul : ∑ ζ ∈ nthRootsFinset n (1 : ℂ), (ω * ζ) ^ k =
        ω ^ k * ∑ ζ ∈ nthRootsFinset n (1 : ℂ), ζ ^ k := by
      rw [mul_sum]
      exact sum_congr rfl fun ζ _ => mul_zpow _ _ _
    have h0 : (1 - ω ^ k) * ∑ ζ ∈ nthRootsFinset n (1 : ℂ), ζ ^ k = 0 := by
      rw [sub_mul, one_mul, ← hmul, ← hperm, sub_self]
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (Ne.symm hωk))

/-- Hölder's formula for the sums of Ramanujan: the sum of the `k`-th powers of the complex
primitive `n`-th roots of unity is `∑_{d ∣ n, d ∣ k} μ(n/d) d`. -/
theorem sum_primitiveRoots_zpow (n : ℕ) (hn : 0 < n) (k : ℤ) :
    ∑ ζ ∈ primitiveRoots n ℂ, ζ ^ k =
      ∑ x ∈ n.divisorsAntidiagonal,
        (μ x.1 : ℂ) * (if (x.2 : ℤ) ∣ k then (x.2 : ℂ) else 0) := by
  have key := (sum_eq_iff_sum_mul_moebius_eq
    (f := fun d : ℕ => ∑ ζ ∈ primitiveRoots d ℂ, ζ ^ k)
    (g := fun d : ℕ => if (d : ℤ) ∣ k then (d : ℂ) else 0)).mp ?_ n hn
  · exact key.symm
  · intro m hm
    rw [← sum_nthRootsFinset_zpow m hm k, IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots,
      sum_biUnion]
    intro a _ b _ hab
    exact IsPrimitiveRoot.disjoint hab

/-- A sum of Ramanujan with `k ≠ 0` is bounded by `k ^ 2`, whatever `n` is. -/
theorem norm_sum_primitiveRoots_zpow_le (n : ℕ) (hn : 0 < n) {k : ℤ} (hk : k ≠ 0) :
    ‖∑ ζ ∈ primitiveRoots n ℂ, ζ ^ k‖ ≤ (k.natAbs : ℝ) ^ 2 := by
  rw [sum_primitiveRoots_zpow n hn k]
  have hterm : ∀ x ∈ n.divisorsAntidiagonal,
      ‖(μ x.1 : ℂ) * (if (x.2 : ℤ) ∣ k then (x.2 : ℂ) else 0)‖ ≤
        if (x.2 : ℤ) ∣ k then (k.natAbs : ℝ) else 0 := by
    intro x _
    split_ifs with hdvd
    · rw [norm_mul, Complex.norm_intCast, Complex.norm_natCast]
      have h1 : |((μ x.1 : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := x.1)
      have h2 : (x.2 : ℝ) ≤ k.natAbs := by
        have : x.2 ≤ k.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hk) (Int.natCast_dvd.mp hdvd)
        exact_mod_cast this
      calc |((μ x.1 : ℤ) : ℝ)| * (x.2 : ℝ) ≤ 1 * (k.natAbs : ℝ) :=
            mul_le_mul h1 h2 (Nat.cast_nonneg _) zero_le_one
        _ = k.natAbs := one_mul _
    · rw [mul_zero, norm_zero]
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [Nat.sum_divisorsAntidiagonal' (f := fun _ d => if (d : ℤ) ∣ k then (k.natAbs : ℝ) else 0),
    ← sum_filter, sum_const, nsmul_eq_mul, sq]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : (n.divisors.filter fun d : ℕ => (d : ℤ) ∣ k) ⊆ Finset.Icc 1 k.natAbs := by
    intro d hd
    rw [mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_Icc]
    exact ⟨Nat.pos_of_ne_zero fun h0 => hd.1.2 (by rw [h0] at hd; exact Nat.eq_zero_of_zero_dvd hd.1.1),
      Nat.le_of_dvd (Int.natAbs_pos.mpr hk) (Int.natCast_dvd.mp hd.2)⟩
  have hcard := card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  exact_mod_cast hcard

/-- Euler's totient function tends to infinity: every bound `K` is exceeded by `φ(n)` for all
large `n`. -/
theorem exists_forall_lt_totient (K : ℕ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → K < Nat.totient n := by
  refine ⟨(K + 1).factorial ^ K + 1, fun n hn => ?_⟩
  by_contra hle
  rw [not_lt] at hle
  have hn0 : n ≠ 0 := by omega
  have hm0 : (K + 1).factorial ^ K ≠ 0 := pow_ne_zero _ (Nat.factorial_ne_zero _)
  have hdvd : n ∣ (K + 1).factorial ^ K := by
    rw [← Nat.factorization_prime_le_iff_dvd hn0 hm0]
    intro q hq
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hqn : q ∣ n
    · have ha : 0 < n.factorization q := hq.factorization_pos_of_dvd hn0 hqn
      have h1 : Nat.totient (q ^ n.factorization q) ≤ K :=
        (Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn0))
          (Nat.totient_dvd_of_dvd (Nat.ordProj_dvd n q))).trans hle
      rw [Nat.totient_prime_pow hq ha] at h1
      have hq2 : 2 ≤ q := hq.two_le
      have hpow : 1 ≤ q ^ (n.factorization q - 1) := Nat.one_le_pow _ _ (by omega)
      have hqK : q ≤ K + 1 := by
        have : q - 1 ≤ q ^ (n.factorization q - 1) * (q - 1) := Nat.le_mul_of_pos_left _ hpow
        omega
      have haK : n.factorization q ≤ K := by
        have h2 : n.factorization q - 1 < 2 ^ (n.factorization q - 1) := Nat.lt_two_pow_self
        have h3 : 2 ^ (n.factorization q - 1) ≤ q ^ (n.factorization q - 1) :=
          Nat.pow_le_pow_left hq2 _
        have h4 : q ^ (n.factorization q - 1) ≤ q ^ (n.factorization q - 1) * (q - 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hfac : 0 < (K + 1).factorial.factorization q :=
        hq.factorization_pos_of_dvd (Nat.factorial_ne_zero _) (Nat.dvd_factorial hq.pos hqK)
      calc n.factorization q ≤ K := haK
        _ ≤ K * (K + 1).factorial.factorization q := Nat.le_mul_of_pos_right _ hfac
    · rw [Nat.factorization_eq_zero_of_not_dvd hqn]
      exact Nat.zero_le _
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd
  omega

/-- The mean square over the primitive `n`-th roots of unity of a trigonometric polynomial
`ζ ↦ ∑_{i ∈ I} κ_i ζ ^ (ε i)` with real coefficients and distinct exponents, any two of which
differ by at most `K`: the sum of `‖∑_i κ_i ζ ^ (ε i)‖ ^ 2` over these roots differs from
`φ(n) ∑_i κ_i ^ 2` by at most `(∑_i |κ_i|) ^ 2 K ^ 2`, whatever `n` is. -/
theorem abs_sum_primitiveRoots_norm_sq_sub_le {ι : Type*} (I : Finset ι) (κ : ι → ℝ) (ε : ι → ℤ)
    (hε : Set.InjOn ε I) (K : ℕ) (hK : ∀ i ∈ I, ∀ j ∈ I, (ε i - ε j).natAbs ≤ K) (n : ℕ)
    (hn : 0 < n) :
    |∑ ζ ∈ primitiveRoots n ℂ, ‖∑ i ∈ I, κ i • ζ ^ ε i‖ ^ 2 -
        (Nat.totient n : ℝ) * ∑ i ∈ I, κ i ^ 2| ≤ (∑ i ∈ I, |κ i|) ^ 2 * (K : ℝ) ^ 2 := by
  classical
  have hpoint : ∀ ζ ∈ primitiveRoots n ℂ, ((‖∑ i ∈ I, κ i • ζ ^ ε i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ I, ∑ j ∈ I, ((κ i * κ j : ℝ) : ℂ) * ζ ^ (ε i - ε j) := by
    intro ζ hζ
    have hζ1 : ‖ζ‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one ((mem_primitiveRoots hn).mp hζ).pow_eq_one hn.ne'
    have hζ0 : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζ1; exact zero_ne_one hζ1
    have hconj : (starRingEnd ℂ) (∑ i ∈ I, κ i • ζ ^ ε i) = ∑ j ∈ I, κ j • ζ ^ (-ε j) := by
      rw [map_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Complex.real_smul, map_mul, Complex.conj_ofReal, map_zpow₀, ← Complex.inv_eq_conj hζ1,
        inv_zpow', Complex.real_smul]
    rw [Complex.ofReal_pow, ← Complex.mul_conj', hconj, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [Complex.real_smul, Complex.real_smul, sub_eq_add_neg, zpow_add₀ hζ0, Complex.ofReal_mul]
    ring
  have hrow : ∀ i ∈ I, ∑ ζ ∈ primitiveRoots n ℂ, ∑ j ∈ I, ((κ i * κ j : ℝ) : ℂ) * ζ ^ (ε i - ε j) =
      ((κ i ^ 2 : ℝ) : ℂ) * (Nat.totient n : ℂ) + ∑ j ∈ I.erase i, ((κ i * κ j : ℝ) : ℂ) *
        ∑ ζ ∈ primitiveRoots n ℂ, ζ ^ (ε i - ε j) := by
    intro i hi
    rw [sum_comm, ← add_sum_erase I _ hi, sub_self]
    congr 1
    · simp only [zpow_zero, mul_one, sum_const, Complex.card_primitiveRoots, nsmul_eq_mul, sq]
      ring
    · exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm
  have hsum : ((∑ ζ ∈ primitiveRoots n ℂ, ‖∑ i ∈ I, κ i • ζ ^ ε i‖ ^ 2 -
      (Nat.totient n : ℝ) * ∑ i ∈ I, κ i ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ I, ∑ j ∈ I.erase i, ((κ i * κ j : ℝ) : ℂ) *
        ∑ ζ ∈ primitiveRoots n ℂ, ζ ^ (ε i - ε j) := by
    rw [Complex.ofReal_sub, Complex.ofReal_sum, sum_congr rfl hpoint, sum_comm,
      sum_congr rfl hrow, sum_add_distrib, Complex.ofReal_mul, Complex.ofReal_sum, ← sum_mul,
      Complex.ofReal_natCast, mul_comm, add_sub_cancel_left]
  have habs : ∀ r : ℝ, |r| = ‖(r : ℂ)‖ := fun r => by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [habs, hsum]
  calc ‖∑ i ∈ I, ∑ j ∈ I.erase i, ((κ i * κ j : ℝ) : ℂ) *
        ∑ ζ ∈ primitiveRoots n ℂ, ζ ^ (ε i - ε j)‖
      ≤ ∑ i ∈ I, ∑ j ∈ I.erase i, |κ i| * |κ j| * (K : ℝ) ^ 2 := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun i hi =>
          (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        have hne : ε i - ε j ≠ 0 := sub_ne_zero.mpr fun h =>
          ne_of_mem_erase hj (hε (mem_of_mem_erase hj) hi h.symm)
        refine mul_le_mul_of_nonneg_left
          ((norm_sum_primitiveRoots_zpow_le n hn hne).trans ?_) (by positivity)
        exact pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast hK i hi j (mem_of_mem_erase hj)) 2
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, |κ i| * |κ j| * (K : ℝ) ^ 2 :=
        sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
          fun _ _ _ => by positivity
    _ = (∑ i ∈ I, |κ i|) ^ 2 * (K : ℝ) ^ 2 := by
        rw [pow_two (∑ i ∈ I, |κ i|), sum_mul_sum, sum_mul]
        exact sum_congr rfl fun i _ => (sum_mul _ _ _).symm

end CyclicExpansion
