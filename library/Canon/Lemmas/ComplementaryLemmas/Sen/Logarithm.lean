import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic.NoncommRing

/-!
# The logarithm of an element close to a root of unity

In a complete ultrametric algebra over `ℚ_p` the quotients `(a^n - 1)/n` converge to the logarithm
of `a` when `n` tends to `0` in `ℚ_p`, if `a` is close to `1`.
-/

open Filter Topology

namespace ComplementaryLemmas.Sen

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A]
  [IsUltrametricDist A]

omit [NormedAlgebra ℚ_[p] A] in
/-- The powers of an element close to `1` are as close to `1`. -/
theorem norm_pow_sub_one_le {a : A} (ha : ‖a - 1‖ ≤ 1) (n : ℕ) : ‖a ^ n - 1‖ ≤ ‖a - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a ^ (n + 1) - 1 = (a ^ n - 1) * (a - 1) + (a - 1) + (a ^ n - 1) by
      rw [pow_succ]; noncomm_ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_mul_le _ _).trans ?_) le_rfl)) ih)
    exact mul_le_of_le_one_left (norm_nonneg _) (ih.trans ha)

/-- The `p`-th power of an element close to `1` is closer to `1` by a factor `p`. -/
theorem norm_pow_prime_sub_one_le {a : A} (ha : ‖a - 1‖ ≤ ‖(p : ℚ_[p])‖) :
    ‖a ^ p - 1‖ ≤ ‖(p : ℚ_[p])‖ * ‖a - 1‖ := by
  have h1 : ‖a - 1‖ ≤ 1 := ha.trans Padic.norm_p_lt_one.le
  have h : a ^ p - 1 = (p : ℚ_[p]) • (a - 1) + (∑ i ∈ Finset.range p, (a ^ i - 1)) * (a - 1) := by
    rw [Finset.sum_sub_distrib, sub_mul, geom_sum_mul, Finset.sum_const, Finset.card_range,
      nsmul_one, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    abel
  rw [h]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_smul_le _ _)
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))))
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ =>
    (norm_pow_sub_one_le h1 i).trans ha

/-- If `a` is close to `1`, then `a^n - 1` is divisible by `n (a - 1)`, up to a bounded factor. -/
theorem norm_pow_sub_one_le_mul {a : A} (ha : ‖a - 1‖ ≤ ‖(p : ℚ_[p])‖) (n : ℕ) :
    ‖a ^ n - 1‖ ≤ ‖(n : ℚ_[p])‖ * ‖a - 1‖ := by
  have h1 : ‖a - 1‖ ≤ 1 := ha.trans Padic.norm_p_lt_one.le
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    by_cases h : p ∣ n
    · obtain ⟨m, rfl⟩ := h
      have hm := ih m (lt_mul_of_one_lt_left (Nat.pos_of_mul_pos_left hn) hp.out.one_lt)
      have hm' : ‖a ^ m - 1‖ ≤ ‖(p : ℚ_[p])‖ := (norm_pow_sub_one_le h1 m).trans ha
      rw [mul_comm p m, pow_mul, Nat.cast_mul, norm_mul, mul_comm ‖(m : ℚ_[p])‖, mul_assoc]
      exact (norm_pow_prime_sub_one_le hm').trans (mul_le_mul_of_nonneg_left hm (norm_nonneg _))
    · rw [Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 h), one_mul]
      exact norm_pow_sub_one_le h1 n

/-- The quotient `(a^n - 1)/n` changes little if `n` is replaced by a multiple. -/
theorem norm_quotient_mul_sub_le {a : A} (ha : ‖a - 1‖ ≤ ‖(p : ℚ_[p])‖) {j : ℕ} (hj : j ≠ 0) :
    ∀ n : ℕ, n ≠ 0 → ‖((n * j : ℕ) : ℚ_[p])⁻¹ • (a ^ (n * j) - 1) - (n : ℚ_[p])⁻¹ • (a ^ n - 1)‖ ≤
      ‖(n : ℚ_[p])‖ * (‖a - 1‖ * ‖a - 1‖ / ‖(p : ℚ_[p])‖) := by
  have hp0 : 0 < ‖(p : ℚ_[p])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have h1 : ‖a - 1‖ ≤ 1 := ha.trans Padic.norm_p_lt_one.le
  have hle (n : ℕ) : ‖(n : ℚ_[p])‖ ≤ 1 := by exact_mod_cast Padic.norm_int_le_one n
  -- the quotient changes by a factor close to `1`
  have key (n q : ℕ) (hn : n ≠ 0) (hq : q ≠ 0) :
      ‖((n * q : ℕ) : ℚ_[p])⁻¹ • (a ^ (n * q) - 1) - (n : ℚ_[p])⁻¹ • (a ^ n - 1)‖ ≤
        ‖(q : ℚ_[p])‖⁻¹ * (‖(n : ℚ_[p])‖ * (‖a - 1‖ * ‖a - 1‖)) := by
    have hn0 : (n : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hn
    have hq0 : (q : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hq
    have h : ((n * q : ℕ) : ℚ_[p])⁻¹ • (a ^ (n * q) - 1) - (n : ℚ_[p])⁻¹ • (a ^ n - 1) =
        (q : ℚ_[p])⁻¹ • ((∑ i ∈ Finset.range q, ((a ^ n) ^ i - 1)) *
          ((n : ℚ_[p])⁻¹ • (a ^ n - 1))) := by
      rw [Finset.sum_sub_distrib, sub_mul, mul_smul_comm, geom_sum_mul, Finset.sum_const,
        Finset.card_range, nsmul_one, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ_[p],
        smul_sub (q : ℚ_[p])⁻¹, inv_smul_smul₀ hq0, smul_smul, ← mul_inv, ← pow_mul, Nat.cast_mul, mul_comm (q : ℚ_[p])]
    have hs : ‖∑ i ∈ Finset.range q, ((a ^ n) ^ i - 1)‖ ≤ ‖(n : ℚ_[p])‖ * ‖a - 1‖ := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
      rw [← pow_mul]
      refine (norm_pow_sub_one_le_mul ha _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [Nat.cast_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hle i)
    have hg : ‖(n : ℚ_[p])⁻¹ • (a ^ n - 1)‖ ≤ ‖a - 1‖ := by
      rw [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hn0)]
      exact norm_pow_sub_one_le_mul ha n
    rw [h, norm_smul, norm_inv]
    refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (by positivity)
    rw [← mul_assoc]
    exact mul_le_mul hs hg (norm_nonneg _) (by positivity)
  induction j using Nat.recOnMul with
  | zero => exact absurd rfl hj
  | one =>
    intro n _
    rw [mul_one, sub_self, norm_zero]
    positivity
  | prime q hq =>
    intro n hn
    refine (key n q hn hq.ne_zero).trans ?_
    rw [← mul_div_assoc, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right (inv_anti₀ hp0 ?_) (by positivity)
    by_cases h : q = p
    · rw [h]
    · rw [Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.out hq).2 (Ne.symm h))]
      exact hle p
  | mul j k ihj ihk =>
    intro n hn
    have hj0 : j ≠ 0 := left_ne_zero_of_mul hj
    have hk := ihk (right_ne_zero_of_mul hj) (n * j) (mul_ne_zero hn hj0)
    rw [mul_assoc] at hk
    rw [← sub_add_sub_cancel _ (((n * j : ℕ) : ℚ_[p])⁻¹ • (a ^ (n * j) - 1))]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hk.trans ?_) (ihj hj0 n hn))
    rw [Nat.cast_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (hle j)) (by positivity)

/-- An element `a` close to `1` has a logarithm, the limit of `(a^n - 1)/n` for `n` tending to `0`
in `ℚ_p`. -/
theorem exists_logarithm [CompleteSpace A] {a : A} (ha : ‖a - 1‖ ≤ ‖(p : ℚ_[p])‖) :
    ∃ L : A, ∀ n : ℕ, n ≠ 0 → ‖(n : ℚ_[p])⁻¹ • (a ^ n - 1) - L‖ ≤
      ‖(n : ℚ_[p])‖ * (‖a - 1‖ * ‖a - 1‖ / ‖(p : ℚ_[p])‖) := by
  let g (n : ℕ) : A := (n : ℚ_[p])⁻¹ • (a ^ n - 1)
  have hg {n j : ℕ} (hn : n ≠ 0) (hj : j ≠ 0) : ‖g (n * j) - g n‖ ≤
      ‖(n : ℚ_[p])‖ * (‖a - 1‖ * ‖a - 1‖ / ‖(p : ℚ_[p])‖) := norm_quotient_mul_sub_le ha hj n hn
  generalize ‖a - 1‖ * ‖a - 1‖ / ‖(p : ℚ_[p])‖ = c at hg ⊢
  have hpk (k : ℕ) : p ^ k ≠ 0 := pow_ne_zero k hp.out.ne_zero
  have hC : CauchySeq fun k : ℕ => g (p ^ k) := by
    refine cauchySeq_of_le_geometric ‖(p : ℚ_[p])‖ c Padic.norm_p_lt_one fun k => ?_
    rw [dist_comm, dist_eq_norm, pow_succ, mul_comm c, ← norm_pow, ← Nat.cast_pow]
    exact hg (hpk k) hp.out.ne_zero
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨L, fun n hn => ?_⟩
  have h (k : ℕ) : ‖g n - g (p ^ k)‖ ≤ max (‖(n : ℚ_[p])‖ * c) (‖(p : ℚ_[p])‖ ^ k * c) := by
    rw [← sub_add_sub_cancel _ (g (n * p ^ k))]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
    · rw [norm_sub_rev]
      exact hg hn (hpk k)
    · rw [mul_comm n, ← norm_pow, ← Nat.cast_pow]
      exact hg (hpk k) hn
  have h0 : Tendsto (fun k : ℕ => ‖(p : ℚ_[p])‖ ^ k * c) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
      (Padic.norm_p_lt_one (p := p))).mul_const c
  have hc : 0 ≤ ‖(n : ℚ_[p])‖ * c := (norm_nonneg _).trans (hg hn one_ne_zero)
  have := le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub hL).norm (tendsto_const_nhds.max h0) h
  rwa [max_eq_left hc] at this

/-- The factorials tend to `0` in `ℚ_p`. -/
theorem tendsto_factorial : Tendsto (fun m : ℕ => ((m.factorial : ℕ) : ℚ_[p])) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun m : ℕ => ‖(p : ℚ_[p])‖ ^ Nat.log p m) ?_ ?_
  · filter_upwards [eventually_ne_atTop 0] with m hm
    obtain ⟨j, hj⟩ := Nat.dvd_factorial (pow_pos hp.out.pos (Nat.log p m)) (Nat.pow_log_le_self p hm)
    rw [hj, Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (by exact_mod_cast Padic.norm_int_le_one j)
  · exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one).comp
      (tendsto_atTop.2 fun k => (eventually_ge_atTop (p ^ k)).mono fun m hm =>
        Nat.le_log_of_pow_le hp.out.one_lt hm)

omit [IsUltrametricDist A] in
/-- If a power `a^N` is close to `1` and has the logarithm `L`, then `(a^{m!} - 1)/m!` converges to
`L/N`. -/
theorem tendsto_quotient_factorial {a L : A} {N : ℕ} (hN : N ≠ 0) {c : ℝ}
    (hL : ∀ n : ℕ, n ≠ 0 → ‖(n : ℚ_[p])⁻¹ • ((a ^ N) ^ n - 1) - L‖ ≤ ‖(n : ℚ_[p])‖ * c) :
    Tendsto (fun m : ℕ => ((m.factorial : ℕ) : ℚ_[p])⁻¹ • (a ^ m.factorial - 1)) atTop
      (𝓝 ((N : ℚ_[p])⁻¹ • L)) := by
  have hN0 : (N : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hN
  have h0 := (((tendsto_factorial (p := p)).norm.const_mul (‖(N : ℚ_[p])‖⁻¹ * ‖(N : ℚ_[p])‖⁻¹)
    ).mul_const c)
  rw [norm_zero, mul_zero, zero_mul] at h0
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' ?_ h0)
  filter_upwards [eventually_ge_atTop N] with m hm
  obtain ⟨j, hj⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero hN) hm
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact m.factorial_ne_zero (by rw [hj, mul_zero])
  rw [norm_norm, hj, pow_mul, Nat.cast_mul, mul_inv, mul_smul, ← smul_sub, norm_smul, norm_inv,
    norm_mul, mul_assoc, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [inv_mul_cancel_left₀ (norm_ne_zero_iff.2 hN0)]
  exact hL j hj0

/-- An element close to `1` with logarithm `0` is `1`. -/
theorem eq_one_of_tendsto_zero [CompleteSpace A] {a : A} (ha : ‖a - 1‖ < ‖(p : ℚ_[p])‖)
    (h : Tendsto (fun m : ℕ => ((m.factorial : ℕ) : ℚ_[p])⁻¹ • (a ^ m.factorial - 1)) atTop (𝓝 0)) :
    a = 1 := by
  obtain ⟨L, hL⟩ := exists_logarithm ha.le
  have hL0 : L = 0 := by
    have := tendsto_quotient_factorial one_ne_zero (a := a) (L := L) (by rwa [pow_one])
    rw [Nat.cast_one, inv_one, one_smul] at this
    exact tendsto_nhds_unique this h
  have h1 := hL 1 one_ne_zero
  rw [Nat.cast_one, inv_one, one_smul, pow_one, norm_one, one_mul, hL0, sub_zero,
    le_div_iff₀ ((norm_nonneg _).trans_lt ha)] at h1
  by_contra h0
  exact (mul_lt_mul_of_pos_left ha (norm_pos_iff.2 (sub_ne_zero.2 h0))).not_ge h1

end ComplementaryLemmas.Sen
