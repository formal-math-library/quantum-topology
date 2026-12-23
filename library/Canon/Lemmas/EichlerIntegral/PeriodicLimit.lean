/-
Limits of sums of a periodic sequence of mean zero against slowly varying weights.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Periodic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.LinearCombination

/-!
# Periodic sequences against slowly varying weights

Let `u : ℕ → ℂ` be periodic with period `L` and let its sum over a period be `0`.  For a family of
weights `g i : ℕ → ℂ` whose values and first differences at `0` tend to `a` and `b`, whose second
difference at `0` tends to `0` and whose third differences have absolute sums tending to `0`, the
sums `∑ u n * g i n` tend to `a M₀ - b M₁`, where
`M₀ = -(1/L) ∑_{n<L} n u n` and `M₁ = (1/(2L)) ∑_{n<L} (n² - L n) u n`.
This is summation by parts three times; it gives the radial limits of Eichler integrals.

* `EichlerIntegral.tendsto_tsum_mul_of_sum_eq_zero`: the statement above.
-/

open Filter Topology Finset

namespace EichlerIntegral

/-- The forward difference of a sequence. -/
def diff (g : ℕ → ℂ) (n : ℕ) : ℂ := g (n + 1) - g n

/-- The partial sums `∑_{j<n} u j` of a sequence. -/
def partialSum (u : ℕ → ℂ) (n : ℕ) : ℂ := ∑ j ∈ range n, u j

/-- The mean over a period `L` of the partial sums of `u`. -/
noncomputable def meanSum (u : ℕ → ℂ) (L : ℕ) : ℂ := (∑ n ∈ range L, partialSum u n) / L

/-- The partial sums of `u`, shifted by one and centred at their mean over a period. -/
noncomputable def centred (u : ℕ → ℂ) (L : ℕ) (n : ℕ) : ℂ := partialSum u (n + 1) - meanSum u L

variable {u : ℕ → ℂ} {L : ℕ}

/-- The partial sums of a periodic sequence with sum `0` over a period are periodic. -/
theorem partialSum_periodic (hu : Function.Periodic u L) (h0 : ∑ j ∈ range L, u j = 0) :
    Function.Periodic (partialSum u) L := by
  intro n
  induction n with
  | zero => simp [partialSum, h0]
  | succ n ih =>
    rw [show n + 1 + L = n + L + 1 by omega]
    simp only [partialSum, sum_range_succ] at ih ⊢
    rw [ih, hu n]

/-- The centred partial sums are periodic. -/
theorem centred_periodic (hu : Function.Periodic u L) (h0 : ∑ j ∈ range L, u j = 0) :
    Function.Periodic (centred u L) L := fun n => by
  simp only [centred]
  rw [show n + L + 1 = n + 1 + L by omega, partialSum_periodic hu h0 (n + 1)]

/-- The sum of the centred partial sums over a period is `0`. -/
theorem sum_centred (hu : Function.Periodic u L) (h0 : ∑ j ∈ range L, u j = 0) :
    ∑ j ∈ range L, centred u L j = 0 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  have hshift : ∑ j ∈ range L, partialSum u (j + 1) = ∑ j ∈ range L, partialSum u j := by
    have h1 := Finset.sum_range_succ (partialSum u) L
    have h2 := Finset.sum_range_succ' (partialSum u) L
    rw [show partialSum u L = partialSum u 0 by simpa using partialSum_periodic hu h0 0] at h1
    linear_combination h1 - h2
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  simp only [centred, sum_sub_distrib, hshift, sum_const, card_range, nsmul_eq_mul, meanSum]
  field_simp
  ring

/-- A periodic sequence is bounded. -/
theorem exists_norm_le_of_periodic (hu : Function.Periodic u L) (hL : 0 < L) :
    ∃ B, ∀ n, ‖u n‖ ≤ B :=
  ⟨∑ j ∈ range L, ‖u j‖, fun n => by
    rw [← hu.map_mod_nat n]
    exact single_le_sum (f := fun j => ‖u j‖) (fun j _ => norm_nonneg _)
      (mem_range.2 (Nat.mod_lt _ hL))⟩

/-- The difference of an absolutely summable sequence is absolutely summable. -/
theorem summable_norm_diff {g : ℕ → ℂ} (hg : Summable fun n => ‖g n‖) :
    Summable fun n => ‖diff g n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_sub_le (g (n + 1)) (g n))
    (((_root_.summable_nat_add_iff 1).2 hg).add hg)

/-- One step of summation by parts for a periodic sequence with sum `0` over a period. -/
theorem tsum_mul_eq_meanSum_sub (hL : 0 < L) (hu : Function.Periodic u L)
    (h0 : ∑ j ∈ range L, u j = 0) {g : ℕ → ℂ} (hg : Summable fun n => ‖g n‖) :
    ∑' n, u n * g n = meanSum u L * g 0 - ∑' n, centred u L n * diff g n := by
  obtain ⟨B, hB⟩ := exists_norm_le_of_periodic hu hL
  obtain ⟨B', hB'⟩ := exists_norm_le_of_periodic (centred_periodic hu h0) hL
  obtain ⟨B'', hB''⟩ := exists_norm_le_of_periodic (partialSum_periodic hu h0) hL
  have hs : Summable fun n => u n * g n := .of_norm <| Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun n => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB n) (norm_nonneg _)) (hg.mul_left B)
  have hs' : Summable fun n => centred u L n * diff g n := .of_norm <| Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun n => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB' n) (norm_nonneg _))
    ((summable_norm_diff hg).mul_left B')
  have hid : ∀ N : ℕ, ∑ n ∈ range N, centred u L n * diff g n =
      partialSum u N * g N - meanSum u L * (g N - g 0) - ∑ n ∈ range N, u n * g n := by
    intro N
    induction N with
    | zero => simp [partialSum]
    | succ N ih =>
      rw [sum_range_succ, sum_range_succ, ih]
      simp only [centred, diff, partialSum, sum_range_succ]
      ring
  have hlim : Tendsto (fun N => g N) atTop (𝓝 0) := hg.of_norm.tendsto_atTop_zero
  have hp : Tendsto (fun N => partialSum u N * g N) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_) (by simpa using hlim.norm.const_mul B'')
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB'' N) (norm_nonneg _)
  have h2 := ((hp.sub ((hlim.sub_const (g 0)).const_mul (meanSum u L))).sub
    hs.hasSum.tendsto_sum_nat)
  have := tendsto_nhds_unique hs'.hasSum.tendsto_sum_nat (h2.congr fun N => (hid N).symm)
  rw [this]
  ring

/-- The mean of the partial sums is `-(1/L) ∑ n u n`. -/
theorem meanSum_eq (h0 : ∑ j ∈ range L, u j = 0) :
    meanSum u L = -(∑ n ∈ range L, (n : ℂ) * u n) / L := by
  have h : ∀ N : ℕ, ∑ n ∈ range N, partialSum u n =
      (N : ℂ) * partialSum u N - ∑ n ∈ range N, ((n : ℂ) + 1) * u n := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, sum_range_succ, ih]
      simp only [partialSum, sum_range_succ]
      push_cast
      ring
  rw [meanSum, h L]
  simp only [add_mul, one_mul, sum_add_distrib, partialSum, h0]
  ring

/-- The second mean is `(1/(2L)) ∑ (n² - L n) u n`. -/
theorem meanSum_centred_eq (hL : 0 < L) (hu : Function.Periodic u L)
    (h0 : ∑ j ∈ range L, u j = 0) :
    meanSum (centred u L) L =
      (∑ n ∈ range L, ((n : ℂ) ^ 2 - L * n) * u n) / (2 * L) := by
  have h : ∀ N : ℕ, 2 * ∑ n ∈ range N, (n : ℂ) * centred u L n =
      (N : ℂ) * (N - 1) * (partialSum u N - meanSum u L) -
        ∑ n ∈ range N, (n : ℂ) * (n - 1) * u n := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, sum_range_succ, mul_add, ih]
      simp only [centred, partialSum, sum_range_succ]
      push_cast
      ring
  have hs : ∑ n ∈ range L, (n : ℂ) * (n - 1) * u n =
      (∑ n ∈ range L, ((n : ℂ) ^ 2 - L * n) * u n) +
        ((L : ℂ) - 1) * ∑ n ∈ range L, (n : ℂ) * u n := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun n _ => by ring
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  have h2 := h L
  rw [hs, show partialSum u L = 0 from h0, meanSum_eq h0] at h2
  rw [meanSum_eq (sum_centred hu h0)]
  field_simp at h2 ⊢
  linear_combination -h2

/-- **Periodic sums against slowly varying weights.**  If the values and differences of the
weights at `0` tend to `a`, `b`, `0` and the absolute sums of their third differences tend to `0`,
the sums `∑ u n g n` tend to `a M₀ - b M₁`. -/
theorem tendsto_tsum_mul_of_sum_eq_zero {ι : Type*} {l : Filter ι} (hL : 0 < L)
    (hu : Function.Periodic u L) (h0 : ∑ j ∈ range L, u j = 0) {g : ι → ℕ → ℂ} {a b : ℂ}
    (hs : ∀ᶠ i in l, Summable fun n => ‖g i n‖)
    (ha : Tendsto (fun i => g i 0) l (𝓝 a)) (hb : Tendsto (fun i => diff (g i) 0) l (𝓝 b))
    (hc : Tendsto (fun i => diff (diff (g i)) 0) l (𝓝 0))
    (hd : Tendsto (fun i => ∑' n, ‖diff (diff (diff (g i))) n‖) l (𝓝 0)) :
    Tendsto (fun i => ∑' n, u n * g i n) l
      (𝓝 (a * (-(∑ n ∈ range L, (n : ℂ) * u n) / L) -
        b * ((∑ n ∈ range L, ((n : ℂ) ^ 2 - L * n) * u n) / (2 * L)))) := by
  set v := centred u L
  have hv := centred_periodic hu h0
  have hv0 := sum_centred hu h0
  set w := centred v L
  have hw := centred_periodic hv hv0
  have hw0 := sum_centred hv hv0
  obtain ⟨B, hB⟩ := exists_norm_le_of_periodic (centred_periodic hw hw0) hL
  rw [← meanSum_eq h0, ← meanSum_centred_eq hL hu h0]
  have hr : Tendsto (fun i => ∑' n, centred w L n * diff (diff (diff (g i))) n) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hd.const_mul B)
    filter_upwards [hs] with i hi
    have h3 := summable_norm_diff (summable_norm_diff (summable_norm_diff hi))
    exact tsum_of_norm_bounded (h3.hasSum.mul_left B) fun n => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB n) (norm_nonneg _)
  have := (ha.const_mul (meanSum u L)).sub
    ((hb.const_mul (meanSum v L)).sub ((hc.const_mul (meanSum w L)).sub hr))
  rw [mul_zero, sub_zero, sub_zero, mul_comm (meanSum u L), mul_comm (meanSum v L)] at this
  refine this.congr' ?_
  filter_upwards [hs] with i hi
  rw [tsum_mul_eq_meanSum_sub hL hu h0 hi,
    tsum_mul_eq_meanSum_sub hL hv hv0 (summable_norm_diff hi),
    tsum_mul_eq_meanSum_sub hL hw hw0 (summable_norm_diff (summable_norm_diff hi))]

end EichlerIntegral
