import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.ZMod.Basic

/-!
# The series `∑ n ^ j ψ(n) exp (π i n² τ / M)` of a function on `ℤ/M`

For `j = 1` and `ψ` odd this is a unary theta series of weight `3/2`, for `j = 0` and `ψ` odd an
Eichler integral of one.

## Main results

* `EichlerIntegral.differentiableOn_series`
* `EichlerIntegral.series_add_one`
* `EichlerIntegral.eq_zero_of_series_eq_zero`: the series determines the function.
-/

noncomputable section

open Complex Filter Topology Set

namespace EichlerIntegral

variable {M : ℕ} [NeZero M] (j : ℕ) (ψ : ZMod M → ℂ)

/-- The series `∑ n ^ j ψ(n) exp (π i n² τ / M)` over the natural numbers. -/
def series (τ : ℂ) : ℂ :=
  ∑' n : ℕ, (n : ℂ) ^ j * ψ n * cexp (Real.pi * I * (n : ℂ) ^ 2 * τ / M)

/-- The period is a positive real. -/
theorem natCast_pos' : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)

/-- A value is at most the sum of all absolute values. -/
theorem norm_le_sum (r : ZMod M) : ‖ψ r‖ ≤ ∑ s, ‖ψ s‖ :=
  Finset.single_le_sum (f := fun s => ‖ψ s‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ r)

/-- A term is bounded by a geometric bound above a height. -/
theorem norm_term_le {δ : ℝ} (hδ : 0 ≤ δ) {τ : ℂ} (hτ : δ ≤ τ.im) (n : ℕ) :
    ‖(n : ℂ) ^ j * ψ n * cexp (Real.pi * I * (n : ℂ) ^ 2 * τ / M)‖ ≤
      (∑ s, ‖ψ s‖) * ((n : ℝ) ^ j * Real.exp (-(Real.pi * δ / M) * n)) := by
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [← Nat.cast_pow, Nat.cast_le]
    exact Nat.le_self_pow two_ne_zero n
  have he : ‖cexp (Real.pi * I * (n : ℂ) ^ 2 * τ / M)‖ ≤
      Real.exp (-(Real.pi * δ / M) * n) := by
    rw [norm_exp, Real.exp_le_exp, ← ofReal_natCast n, ← ofReal_natCast M, ← ofReal_pow,
      div_ofReal_re]
    simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    ring_nf
    have := mul_le_mul hn hτ hδ (by positivity)
    have h' := mul_le_mul_of_nonneg_right this
      (show (0 : ℝ) ≤ Real.pi * (M : ℝ)⁻¹ by positivity)
    nlinarith
  rw [norm_mul, norm_mul, norm_pow, norm_natCast]
  calc (n : ℝ) ^ j * ‖ψ n‖ * ‖cexp (Real.pi * I * (n : ℂ) ^ 2 * τ / M)‖
      ≤ (n : ℝ) ^ j * (∑ s, ‖ψ s‖) * Real.exp (-(Real.pi * δ / M) * n) := by
        gcongr
        exact norm_le_sum ψ _
    _ = _ := by ring

/-- The bound is summable. -/
theorem summable_bound {δ : ℝ} (hδ : 0 < δ) :
    Summable fun n : ℕ => (∑ s, ‖ψ s‖) * ((n : ℝ) ^ j * Real.exp (-(Real.pi * δ / M) * n)) :=
  (Real.summable_pow_mul_exp_neg_nat_mul j
    (div_pos (mul_pos Real.pi_pos hδ) natCast_pos')).mul_left _

/-- The series converges absolutely on the upper half plane. -/
theorem summable_series {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n : ℕ => (n : ℂ) ^ j * ψ n * cexp (Real.pi * I * (n : ℂ) ^ 2 * τ / M) :=
  .of_norm_bounded (summable_bound j ψ hτ) (norm_term_le j ψ hτ.le le_rfl)

/-- The series is holomorphic on the upper half plane. -/
theorem differentiableOn_series : DifferentiableOn ℂ (series j ψ) {τ | 0 < τ.im} := by
  intro τ hτ
  have hU : IsOpen {z : ℂ | τ.im / 2 < z.im} := isOpen_lt continuous_const continuous_im
  have h2 : 0 < τ.im / 2 := half_pos hτ
  have hmem : τ ∈ {z : ℂ | τ.im / 2 < z.im} := half_lt_self (a := τ.im) hτ
  refine ((differentiableOn_tsum_of_summable_norm (summable_bound j ψ h2)
    (fun n => ?_) hU fun n z hz => norm_term_le j ψ h2.le (le_of_lt hz) n).differentiableAt
      (hU.mem_nhds hmem)).differentiableWithinAt
  exact (((differentiable_id.const_mul _).div_const _).cexp.const_mul _).differentiableOn

/-- The function `ψ(r) exp (π i r² / M)`; its phase has period `M` for even `M`. -/
def phase (ψ : ZMod M → ℂ) (r : ZMod M) : ℂ := ψ r * cexp (Real.pi * I * (r.val : ℂ) ^ 2 / M)

/-- For even `M` the phase `exp (π i n² / M)` depends on `n` modulo `M` only. -/
theorem exp_sq_eq (hM : Even M) (n : ℤ) :
    cexp (Real.pi * I * (n : ℂ) ^ 2 / M) =
      cexp (Real.pi * I * ((n : ZMod M).val : ℂ) ^ 2 / M) := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  obtain ⟨h, hh⟩ := hM
  obtain ⟨q, hq⟩ : ∃ q : ℤ, n = ((n : ZMod M).val : ℤ) + M * q := by
    refine ⟨n / M, ?_⟩
    rw [ZMod.val_intCast, Int.emod_add_mul_ediv]
  rw [exp_eq_exp_iff_exists_int]
  refine ⟨((n : ZMod M).val : ℤ) * q + h * q ^ 2, ?_⟩
  have hM' : (M : ℂ) = h + h := by exact_mod_cast hh
  conv_lhs => rw [hq]
  push_cast
  field_simp
  rw [hM']
  ring

/-- A translation by one multiplies the function by its phase. -/
theorem series_add_one (hM : Even M) (τ : ℂ) :
    series j ψ (τ + 1) = series j (phase ψ) τ := by
  refine tsum_congr fun n => ?_
  have h := exp_sq_eq hM (n : ℤ)
  rw [Int.cast_natCast, Int.cast_natCast] at h
  rw [phase, ← h, mul_assoc, mul_assoc ((n : ℂ) ^ j), mul_assoc (ψ n), ← Complex.exp_add]
  congr 3
  ring

/-- A function is determined by its series. -/
theorem eq_zero_of_series_eq_zero (h : ∀ t : ℝ, 1 ≤ t → series j ψ (t * I) = 0) : ψ = 0 := by
  have hc : ∀ n : ℕ, (n : ℂ) ^ j * ψ n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have hC : ∀ t : ℝ, cexp (Real.pi * (n : ℂ) ^ 2 * t / M) * series j ψ (t * I) =
          ∑' m : ℕ, (n : ℂ) ^ 0 * ((m : ℂ) ^ j * ψ m *
            cexp (-(Real.pi * t / M) * ((m : ℂ) ^ 2 - (n : ℂ) ^ 2))) := by
        intro t
        rw [series, ← tsum_mul_left]
        refine tsum_congr fun m => ?_
        rw [pow_zero, one_mul, mul_left_comm, ← Complex.exp_add]
        congr 2
        ring_nf
        rw [I_sq]
        ring
      have hlim : Tendsto (fun t : ℝ => ∑' m : ℕ, (n : ℂ) ^ 0 * ((m : ℂ) ^ j * ψ m *
            cexp (-(Real.pi * t / M) * ((m : ℂ) ^ 2 - (n : ℂ) ^ 2)))) atTop
          (𝓝 (∑' m : ℕ, if m = n then (n : ℂ) ^ j * ψ n else 0)) := by
        refine tendsto_tsum_of_dominated_convergence
          (bound := fun m => Real.exp (Real.pi * (n : ℝ) ^ 2 / M) *
            ((∑ s, ‖ψ s‖) * ((m : ℝ) ^ j * Real.exp (-(Real.pi * 1 / M) * m))))
          ((summable_bound j ψ one_pos).mul_left _) (fun m => ?_) ?_
        · rcases lt_trichotomy m n with hm | rfl | hm
          · simp [ih m hm, hm.ne]
          · simp
          · rw [if_neg hm.ne']
            refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
            simp only [pow_zero, one_mul, norm_mul, norm_exp]
            rw [← mul_zero (‖(m : ℂ) ^ j‖ * ‖ψ m‖)]
            refine (Real.tendsto_exp_atBot.comp ?_).const_mul _
            have he : ∀ t : ℝ, (-(Real.pi * t / M) * ((m : ℂ) ^ 2 - (n : ℂ) ^ 2) : ℂ).re =
                -(Real.pi / M * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2)) * t := fun t => by
              rw [show (-(Real.pi * t / M) * ((m : ℂ) ^ 2 - (n : ℂ) ^ 2) : ℂ) =
                ((-(Real.pi / M * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2)) * t : ℝ) : ℂ) by push_cast; ring]
              exact ofReal_re _
            simp only [he]
            refine tendsto_id.const_mul_atTop_of_neg ?_
            have : (n : ℝ) ^ 2 < (m : ℝ) ^ 2 := by gcongr
            have := mul_pos (div_pos Real.pi_pos (natCast_pos' (M := M))) (sub_pos.2 this)
            linarith
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht m
          by_cases hm : m < n
          · rw [ih m hm]
            simp only [zero_mul, mul_zero, norm_zero]
            positivity
          push Not at hm
          rw [pow_zero, one_mul]
          have hz : ∀ s : ℝ, (m : ℂ) ^ j * ψ m *
              cexp (-(Real.pi * s / M) * ((m : ℂ) ^ 2 - (n : ℂ) ^ 2)) =
              cexp (Real.pi * (n : ℂ) ^ 2 * s / M) *
                ((m : ℂ) ^ j * ψ m * cexp (Real.pi * I * (m : ℂ) ^ 2 * (s * I) / M)) := by
            intro s
            rw [mul_left_comm, ← Complex.exp_add]
            congr 2
            ring_nf
            rw [I_sq]
            ring
          have hmono : ‖(m : ℂ) ^ j * ψ m *
              cexp (-(Real.pi * t / M) * ((m : ℂ) ^ 2 - (n : ℂ) ^ 2))‖ ≤ ‖(m : ℂ) ^ j * ψ m *
              cexp (-(Real.pi * (1 : ℝ) / M) * ((m : ℂ) ^ 2 - (n : ℂ) ^ 2))‖ := by
            rw [norm_mul, norm_mul ((m : ℂ) ^ j * ψ m)]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            rw [norm_exp, norm_exp, Real.exp_le_exp]
            have he : ∀ s : ℝ, (-(Real.pi * s / M) * ((m : ℂ) ^ 2 - (n : ℂ) ^ 2) : ℂ).re =
                -(Real.pi / M * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2)) * s := fun s => by
              rw [show (-(Real.pi * s / M) * ((m : ℂ) ^ 2 - (n : ℂ) ^ 2) : ℂ) =
                ((-(Real.pi / M * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2)) * s : ℝ) : ℂ) by push_cast; ring]
              exact ofReal_re _
            rw [he, he]
            have : 0 ≤ Real.pi / M * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) :=
              mul_nonneg (by positivity) (sub_nonneg.2 (by gcongr))
            nlinarith
          refine hmono.trans ?_
          rw [hz 1, norm_mul]
          refine mul_le_mul (le_of_eq ?_) (norm_term_le j ψ zero_le_one (by simp) m)
            (norm_nonneg _) (Real.exp_pos _).le
          rw [show (Real.pi * (n : ℂ) ^ 2 * (1 : ℝ) / M : ℂ) =
            ((Real.pi * (n : ℝ) ^ 2 / M : ℝ) : ℂ) by push_cast; ring, norm_exp, ofReal_re]
      rw [tsum_ite_eq] at hlim
      refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [← hC, h t ht, mul_zero]
  funext r
  have := hc (r.val + M)
  rw [Nat.cast_add r.val M (R := ZMod M), ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val,
    mul_eq_zero, pow_eq_zero_iff', Nat.cast_eq_zero] at this
  rcases this with ⟨h0, -⟩ | h0
  · exact absurd h0 (by have := NeZero.pos M; omega)
  · exact h0

end EichlerIntegral
