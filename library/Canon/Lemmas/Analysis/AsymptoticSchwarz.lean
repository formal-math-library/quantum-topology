/-
Uniform asymptotic expansions whose coefficients are known from the Taylor expansions at `0`.
-/
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Asymptotic expansions in `θ / n` from expansions in `1 / n`

Let functions `f n` on a disc about `0` have an asymptotic expansion in powers of `1 / n`,
uniformly on the disc, and let `R k` be holomorphic functions such that
`f n θ - ∑ k ≤ M, R k θ * (θ / n) ^ k` is divisible by `θ ^ (M + 1)` for all `M` and `n`.  Then
the coefficients of the expansion are `R k θ * θ ^ k`, and on each smaller disc the error after
`M` steps is at most a constant times `(‖θ‖ / n) ^ (M + 1)`.  Both follow from the maximum
principle.

## Main results

* `eq_pow_mul_of_uniform_expansion`
* `exists_forall_norm_sub_sum_le_norm_div_pow`
-/

open Finset Filter Metric Topology

/-- **Schwarz's lemma for a zero of higher order.** If `θ ^ L * q θ` is bounded by `B` on a
circle of radius `r` and `q` is holomorphic on a larger disc, then it is bounded by
`B * (‖θ‖ / r) ^ L` inside. -/
theorem norm_pow_mul_le_of_forall_sphere {q : ℂ → ℂ} {ε r B : ℝ} {L : ℕ}
    (hq : DifferentiableOn ℂ q (ball 0 ε)) (hr0 : 0 < r) (hr : r < ε)
    (hB : ∀ z ∈ sphere (0 : ℂ) r, ‖z ^ L * q z‖ ≤ B) {θ : ℂ} (hθ : ‖θ‖ ≤ r) :
    ‖θ ^ L * q θ‖ ≤ B * (‖θ‖ / r) ^ L := by
  have h : ‖q θ‖ ≤ B / r ^ L := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ((hq.mono ?_).diffContOnCl (s := ball 0 r)) (fun z hz => ?_) ?_
    · exact closure_ball_subset_closedBall.trans (closedBall_subset_ball hr)
    · rw [frontier_ball 0 hr0.ne'] at hz
      have h1 := hB z hz
      rw [norm_mul, norm_pow, mem_sphere_zero_iff_norm.mp hz] at h1
      rwa [le_div_iff₀' (pow_pos hr0 L)]
    · rw [closure_ball 0 hr0.ne']
      exact mem_closedBall_zero_iff.mpr hθ
  rw [norm_mul, norm_pow, div_pow]
  calc ‖θ‖ ^ L * ‖q θ‖ ≤ ‖θ‖ ^ L * (B / r ^ L) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = B * (‖θ‖ ^ L / r ^ L) := by ring

variable {f : ℕ → ℂ → ℂ} {R a : ℕ → ℂ → ℂ} {ε : ℝ}

/-- **The coefficients of a uniform expansion.** Under the hypotheses of the file header the
coefficient of `1 / n ^ k` at `θ` is `R k θ * θ ^ k`. -/
theorem eq_pow_mul_of_uniform_expansion (hf : ∀ n, ContinuousOn (f n) (ball 0 ε))
    (hR : ∀ k, DifferentiableOn ℂ (R k) (ball 0 ε))
    (ha : ∀ M : ℕ, ∃ C : ℝ, ∀ θ ∈ ball (0 : ℂ) ε, ∀ n : ℕ, 1 ≤ n →
      ‖f n θ - ∑ k ∈ range (M + 1), a k θ * ((n : ℂ)⁻¹) ^ k‖ ≤ C * ((n : ℝ)⁻¹) ^ (M + 1))
    (hdvd : ∀ M n : ℕ, 1 ≤ n → ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (ball 0 ε) ∧
      ∀ θ ∈ ball (0 : ℂ) ε,
        f n θ - ∑ k ∈ range (M + 1), R k θ * (θ / n) ^ k = θ ^ (M + 1) * q θ)
    (K : ℕ) : ∀ θ ∈ ball (0 : ℂ) ε, a K θ = R K θ * θ ^ K := by
  induction K using Nat.strong_induction_on with
  | _ K ih => ?_
  intro θ hθ
  obtain ⟨r, hθr, hr⟩ := exists_between (mem_ball_zero_iff.mp hθ)
  have hr0 : 0 < r := (norm_nonneg θ).trans_lt hθr
  have hsub : sphere (0 : ℂ) r ⊆ ball 0 ε :=
    sphere_subset_closedBall.trans (closedBall_subset_ball hr)
  set A : ℕ → ℂ → ℂ := fun k z => R k z * z ^ k with hA
  have hAc : ∀ k, ContinuousOn (A k) (sphere 0 r) := fun k =>
    ((hR k).continuousOn.mono hsub).mul (continuous_pow k).continuousOn
  choose S hS using fun k => (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn (hAc k)
  set g : ℕ → ℂ → ℂ := fun n z =>
    (n : ℂ) ^ K * (f n z - ∑ i ∈ range K, A i z * ((n : ℂ)⁻¹) ^ i) with hg
  obtain ⟨C, hC⟩ := ha K
  -- the rescaled remainders tend to the coefficient, uniformly
  have hgK : ∀ z ∈ ball (0 : ℂ) ε, ∀ n : ℕ, 1 ≤ n → ‖g n z - a K z‖ ≤ C * (n : ℝ)⁻¹ := by
    intro z hz n hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn0' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h := hC z hz n hn
    rw [sum_range_succ, sum_congr rfl fun i hi => by rw [ih i (mem_range.mp hi) z hz]] at h
    calc ‖g n z - a K z‖ = (n : ℝ) ^ K * ‖f n z - (∑ i ∈ range K, A i z * ((n : ℂ)⁻¹) ^ i +
          a K z * ((n : ℂ)⁻¹) ^ K)‖ := by
          rw [← Complex.norm_natCast n, ← norm_pow, ← norm_mul]
          congr 1
          simp only [hg, A]
          rw [← sub_sub, mul_sub _ (f n z - _), mul_left_comm, ← mul_pow, mul_inv_cancel₀ hn0,
            one_pow, mul_one]
      _ ≤ (n : ℝ) ^ K * (C * ((n : ℝ)⁻¹) ^ (K + 1)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = C * (n : ℝ)⁻¹ := by
          rw [pow_succ, inv_pow]
          field_simp
  have hg1 : ContinuousOn (g 1) (sphere 0 r) :=
    continuousOn_const.mul (((hf 1).mono hsub).sub
      (continuousOn_finsetSum _ fun i _ => (hAc i).mul continuousOn_const))
  obtain ⟨S₁, hS₁⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn hg1
  -- comparison with the Taylor expansion of higher order
  have hM : ∀ M, K ≤ M → ‖a K θ - A K θ‖ ≤ (S₁ + 2 * C + S K + 1) * (‖θ‖ / r) ^ (M + 1) := by
    intro M hKM
    have hsplit : ∀ (n : ℕ) (z : ℂ), 1 ≤ n → ∑ i ∈ range (M + 1), R i z * (z / n) ^ i =
        ∑ i ∈ range K, A i z * ((n : ℂ)⁻¹) ^ i +
          ((n : ℂ)⁻¹) ^ K * ∑ j ∈ range (M + 1 - K), A (K + j) z * ((n : ℂ)⁻¹) ^ j := by
      intro n z _
      have e : ∀ i, R i z * (z / n) ^ i = A i z * ((n : ℂ)⁻¹) ^ i := fun i => by
        simp only [A]
        rw [div_eq_mul_inv, mul_pow]
        ring
      simp only [e]
      rw [← sum_range_add_sum_Ico _ (by omega : K ≤ M + 1), sum_Ico_eq_sum_range, mul_sum]
      congr 1
      exact sum_congr rfl fun j _ => by ring
    have hlimz : ∀ z, Tendsto (fun n : ℕ => ∑ j ∈ range (M + 1 - K), A (K + j) z *
        ((n : ℂ)⁻¹) ^ j) atTop (𝓝 (A K z)) := by
      intro z
      have h := tendsto_finsetSum (range (M + 1 - K)) fun j _ =>
        ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).pow j).const_mul (A (K + j) z)
      rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))
        (fun j _ hj => by rw [zero_pow hj, mul_zero]), pow_zero, mul_one, add_zero] at h
      exact h
    have hev : ∀ᶠ n : ℕ in atTop, ‖g n θ - ∑ j ∈ range (M + 1 - K), A (K + j) θ *
        ((n : ℂ)⁻¹) ^ j‖ ≤ (S₁ + 2 * C + S K + 1) * (‖θ‖ / r) ^ (M + 1) := by
      have hsmall : Tendsto (fun n : ℕ => ∑ j ∈ range (M + 1 - K), S (K + j) * ((n : ℝ)⁻¹) ^ j)
          atTop (𝓝 (S K)) := by
        have h := tendsto_finsetSum (range (M + 1 - K)) fun j _ =>
          ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).pow j).const_mul (S (K + j))
        rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))
          (fun j _ hj => by rw [zero_pow hj, mul_zero]), pow_zero, mul_one, add_zero] at h
        exact h
      filter_upwards [eventually_ge_atTop 1,
        hsmall.eventually (eventually_le_nhds (lt_add_one (S K)))] with n hn hnS
      obtain ⟨q, hq, hqe⟩ := hdvd M n hn
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have he : ∀ z ∈ ball (0 : ℂ) ε, g n z - ∑ j ∈ range (M + 1 - K), A (K + j) z *
          ((n : ℂ)⁻¹) ^ j = z ^ (M + 1) * ((n : ℂ) ^ K * q z) := by
        intro z hz
        rw [mul_left_comm, ← hqe z hz, hsplit n z hn, hg, ← sub_sub, mul_sub, mul_sub, ← mul_assoc,
          ← mul_pow, mul_inv_cancel₀ hn0, one_pow, one_mul, ← mul_sub]
      rw [he θ hθ]
      refine norm_pow_mul_le_of_forall_sphere (hq.const_mul _) hr0 hr (fun z hz => ?_) hθr.le
      rw [← he z (hsub hz)]
      refine (norm_sub_le _ _).trans ?_
      have h1 := hgK z (hsub hz) n hn
      have h2 := hgK z (hsub hz) 1 le_rfl
      have hC0 : 0 ≤ C := by
        have := (norm_nonneg _).trans h2
        simpa using this
      have hn1 : C * (n : ℝ)⁻¹ ≤ C := mul_le_of_le_one_right hC0
        (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hn))
      rw [Nat.cast_one, inv_one, mul_one] at h2
      have h3 : ‖∑ j ∈ range (M + 1 - K), A (K + j) z * ((n : ℂ)⁻¹) ^ j‖ ≤ S K + 1 := by
        refine ((norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)).trans hnS
        rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right (hS _ z hz) (by positivity)
      have h4 := norm_le_norm_add_norm_sub' (g n z) (a K z)
      have h5 := norm_le_norm_add_norm_sub' (a K z) (g 1 z)
      rw [norm_sub_rev] at h5
      linarith [hS₁ z hz]
    refine le_of_tendsto ((Tendsto.sub ?_ (hlimz θ)).norm) hev
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _)
      ((eventually_ge_atTop 1).mono fun n hn => hgK θ hθ n hn) ?_
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
  have hlim : Tendsto (fun M : ℕ => (S₁ + 2 * C + S K + 1) * (‖θ‖ / r) ^ (M + 1)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one hr0).mpr hθr)).comp (tendsto_add_atTop_nat 1)
    simpa using h.const_mul (S₁ + 2 * C + S K + 1)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (ge_of_tendsto hlim ((eventually_ge_atTop K).mono hM)))

/-- **The expansion in powers of `θ / n`.** Under the hypotheses of the file header, on a disc of
radius `r < ε` the error after `M` steps is at most a constant times `(‖θ‖ / n) ^ (M + 1)`. -/
theorem exists_forall_norm_sub_sum_le_norm_div_pow (hf : ∀ n, ContinuousOn (f n) (ball 0 ε))
    (hR : ∀ k, DifferentiableOn ℂ (R k) (ball 0 ε))
    (ha : ∀ M : ℕ, ∃ C : ℝ, ∀ θ ∈ ball (0 : ℂ) ε, ∀ n : ℕ, 1 ≤ n →
      ‖f n θ - ∑ k ∈ range (M + 1), a k θ * ((n : ℂ)⁻¹) ^ k‖ ≤ C * ((n : ℝ)⁻¹) ^ (M + 1))
    (hdvd : ∀ M n : ℕ, 1 ≤ n → ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (ball 0 ε) ∧
      ∀ θ ∈ ball (0 : ℂ) ε,
        f n θ - ∑ k ∈ range (M + 1), R k θ * (θ / n) ^ k = θ ^ (M + 1) * q θ)
    {r : ℝ} (hr0 : 0 < r) (hr : r < ε) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ θ ∈ ball (0 : ℂ) r, ∀ n : ℕ, 1 ≤ n →
      ‖f n θ - ∑ k ∈ range (M + 1), R k θ * (θ / n) ^ k‖ ≤ C * (‖θ‖ / n) ^ (M + 1) := by
  obtain ⟨C, hC⟩ := ha M
  refine ⟨max C 1 / r ^ (M + 1), div_pos (lt_max_of_lt_right one_pos) (pow_pos hr0 _),
    fun θ hθ n hn => ?_⟩
  obtain ⟨q, hq, hqe⟩ := hdvd M n hn
  have hθ' : θ ∈ ball (0 : ℂ) ε := ball_subset_ball hr.le hθ
  have hsub : sphere (0 : ℂ) r ⊆ ball 0 ε :=
    sphere_subset_closedBall.trans (closedBall_subset_ball hr)
  rw [hqe θ hθ']
  refine (norm_pow_mul_le_of_forall_sphere hq hr0 hr (B := max C 1 * ((n : ℝ)⁻¹) ^ (M + 1))
    (fun z hz => ?_) (mem_ball_zero_iff.mp hθ).le).trans_eq ?_
  · rw [← hqe z (hsub hz)]
    refine le_trans (le_of_eq ?_) ((hC z (hsub hz) n hn).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)))
    congr 2
    refine sum_congr rfl fun k _ => ?_
    rw [eq_pow_mul_of_uniform_expansion hf hR ha hdvd k z (hsub hz), div_eq_mul_inv, mul_pow]
    ring
  · simp only [div_pow, inv_pow]
    field_simp
