/-
Polygonal lines with rounded corners.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polygonal lines with rounded corners

The polygonal line through the points `w 0, …, w M` is run through with constant speed on each edge.
Its corners are rounded: near a corner the velocity changes smoothly from one edge to the next.

## Main definitions and results

* `Checks.StringLinkMoves.soft`, `Checks.StringLinkMoves.bend`
* `Checks.StringLinkMoves.contDiff_bend`, `Checks.StringLinkMoves.bend_edge`
-/

open Set Filter Real AffineMap
open scoped ContDiff Topology

namespace Checks.StringLinkMoves

/-- A smooth increasing function that vanishes up to `-1` and is the identity from `1` on. -/
noncomputable def ramp (x : ℝ) : ℝ := ∫ y in (-1 : ℝ)..x, smoothTransition ((y + 1) / 2)

/-- The slope of the ramp. -/
theorem hasDerivAt_ramp (x : ℝ) : HasDerivAt ramp (smoothTransition ((x + 1) / 2)) x := by
  have hc : Continuous fun y : ℝ => smoothTransition ((y + 1) / 2) :=
    smoothTransition.continuous.comp (by fun_prop)
  exact (hc.integral_hasStrictDerivAt (-1) x).hasDerivAt

/-- The ramp is smooth. -/
theorem contDiff_ramp : ContDiff ℝ ∞ ramp := by
  refine contDiff_infty_iff_deriv.2 ⟨fun x => (hasDerivAt_ramp x).differentiableAt, ?_⟩
  have : deriv ramp = fun x => smoothTransition ((x + 1) / 2) :=
    funext fun x => (hasDerivAt_ramp x).deriv
  rw [this]
  exact smoothTransition.contDiff.comp (by fun_prop)

/-- The ramp is increasing, with slope at most one. -/
theorem ramp_sub_mem {x y : ℝ} (h : x ≤ y) : ramp y - ramp x ∈ Icc 0 (y - x) := by
  have h1 : Monotone ramp := monotone_of_deriv_nonneg
    (fun x => (hasDerivAt_ramp x).differentiableAt) fun x => by
      rw [(hasDerivAt_ramp x).deriv]
      exact smoothTransition.nonneg _
  have hd : ∀ x, HasDerivAt (fun x => x - ramp x) (1 - smoothTransition ((x + 1) / 2)) x :=
    fun x => (hasDerivAt_id x).sub (hasDerivAt_ramp x)
  have h2 : Monotone fun x => x - ramp x := monotone_of_deriv_nonneg
    (fun x => (hd x).differentiableAt) fun x => by
      rw [(hd x).deriv]
      exact sub_nonneg.2 (smoothTransition.le_one _)
  exact ⟨sub_nonneg.2 (h1 h), by linarith [h2 h]⟩

/-- The ramp vanishes up to `-1`. -/
theorem ramp_of_le {x : ℝ} (h : x ≤ -1) : ramp x = 0 := by
  rw [ramp, intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
  intro y hy
  rw [uIcc_of_ge h] at hy
  exact smoothTransition.zero_of_nonpos (by linarith [hy.2])

/-- The ramp is the identity from `1` on. -/
theorem ramp_of_ge {x : ℝ} (h : 1 ≤ x) : ramp x = x := by
  have hc : Continuous fun y : ℝ => smoothTransition ((y + 1) / 2) :=
    smoothTransition.continuous.comp (by fun_prop)
  have h1 : ramp 1 = 1 := by
    have e1 : ∫ y in (-1 : ℝ)..1, smoothTransition ((-y + 1) / 2) = ramp 1 := by
      rw [intervalIntegral.integral_comp_neg fun y => smoothTransition ((y + 1) / 2), neg_neg, ramp]
    have e2 : ramp 1 + ramp 1 = 2 := by
      have hc' : Continuous fun y : ℝ => smoothTransition ((-y + 1) / 2) :=
        smoothTransition.continuous.comp (by fun_prop)
      nth_rw 2 [← e1]
      rw [ramp, ← intervalIntegral.integral_add (hc.intervalIntegrable _ _)
        (hc'.intervalIntegrable _ _),
        intervalIntegral.integral_congr (g := fun _ => 1), intervalIntegral.integral_const]
      · norm_num
      · intro y _
        dsimp only
        rw [show (-y + 1) / 2 = 1 - (y + 1) / 2 by ring, smoothTransition_one_sub]
        ring
    linarith
  have h2 : ramp x = ramp 1 + ∫ y in (1 : ℝ)..x, smoothTransition ((y + 1) / 2) :=
    (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)).symm
  rw [h2, h1, intervalIntegral.integral_congr (g := fun _ => 1), intervalIntegral.integral_const,
    smul_eq_mul, mul_one]
  · ring
  · intro y hy
    rw [uIcc_of_le h] at hy
    exact smoothTransition.one_of_one_le (by linarith [hy.1])

/-- The positive part of `x`, rounded at `0` within the distance `ε`. -/
noncomputable def soft (ε x : ℝ) : ℝ := if ε = 0 then max x 0 else ε * ramp (x / ε)

variable {ε : ℝ}

/-- The rounded positive part vanishes for negative numbers away from `0`. -/
theorem soft_of_le (hε : 0 ≤ ε) {x : ℝ} (h : x ≤ -ε) : soft ε x = 0 := by
  rcases hε.eq_or_lt with rfl | hε
  · rw [soft, if_pos rfl, max_eq_right (by linarith)]
  · rw [soft, if_neg hε.ne', ramp_of_le, mul_zero]
    rw [div_le_iff₀ hε]
    linarith

/-- The rounded positive part is the identity for positive numbers away from `0`. -/
theorem soft_of_ge (hε : 0 ≤ ε) {x : ℝ} (h : ε ≤ x) : soft ε x = x := by
  rcases hε.eq_or_lt with rfl | hε
  · rw [soft, if_pos rfl, max_eq_left h]
  · rw [soft, if_neg hε.ne', ramp_of_ge, mul_div_cancel₀ _ hε.ne']
    rwa [le_div_iff₀ hε, one_mul]

/-- The rounded positive part is smooth. -/
theorem contDiff_soft (hε : ε ≠ 0) : ContDiff ℝ ∞ (soft ε) := by
  have : soft ε = fun x => ε * ramp (x / ε) := funext fun x => if_neg hε
  rw [this]
  exact contDiff_const.mul (contDiff_ramp.comp (contDiff_id.div_const ε))

/-- The rounded positive part is increasing, with slope at most one. -/
theorem exists_soft_sub (hε : 0 ≤ ε) (x y : ℝ) :
    ∃ r ∈ Icc (0 : ℝ) 1, soft ε x - soft ε y = r * (x - y) := by
  have hmono : ∀ x y, x < y → soft ε y - soft ε x ∈ Icc 0 (y - x) := fun x y h => by
    rcases hε.eq_or_lt with rfl | hε
    · rw [soft, soft, if_pos rfl, if_pos rfl]
      rcases le_total x 0 with h1 | h1 <;> rcases le_total y 0 with h2 | h2
      · simp [h1, h2, h.le]
      · simp [h1, h2]
      · exact absurd (h1.trans_lt h) (not_lt.2 h2)
      · simp [h1, h2, h.le]
    · rw [soft, soft, if_neg hε.ne', if_neg hε.ne', ← mul_sub]
      have := ramp_sub_mem (div_le_div_of_nonneg_right h.le hε.le)
      refine ⟨mul_nonneg hε.le this.1, (mul_le_mul_of_nonneg_left this.2 hε.le).trans_eq ?_⟩
      field_simp
  rcases lt_trichotomy x y with h | rfl | h
  · have h1 := hmono x y h
    refine ⟨(soft ε y - soft ε x) / (y - x), ⟨div_nonneg h1.1 (by linarith),
      (div_le_one (by linarith)).2 h1.2⟩, ?_⟩
    have : y - x ≠ 0 := by linarith
    field_simp
    ring
  · exact ⟨0, by simp, by simp⟩
  · have h1 := hmono y x h
    refine ⟨(soft ε x - soft ε y) / (x - y), ⟨div_nonneg h1.1 (by linarith),
      (div_le_one (by linarith)).2 h1.2⟩, ?_⟩
    have : x - y ≠ 0 := by linarith
    field_simp

/-- The rounded positive part is close to the positive part. -/
theorem abs_soft_sub_le (hε : 0 ≤ ε) (x : ℝ) : |soft ε x - soft 0 x| ≤ 2 * ε := by
  rcases le_total x (-ε) with h | h
  · rw [soft_of_le hε h, soft_of_le le_rfl (by linarith), sub_self, abs_zero]
    linarith
  rcases le_total ε x with h' | h'
  · rw [soft_of_ge hε h', soft_of_ge le_rfl (hε.trans h'), sub_self, abs_zero]
    linarith
  · obtain ⟨r, hr, h1⟩ := exists_soft_sub hε x (-ε)
    obtain ⟨r', hr', h2⟩ := exists_soft_sub (le_refl (0 : ℝ)) x (-ε)
    rw [soft_of_le hε le_rfl, sub_zero] at h1
    rw [soft_of_le (x := -ε) le_rfl (by linarith), sub_zero] at h2
    rw [h1, h2, ← sub_mul, abs_mul, abs_of_nonneg (show 0 ≤ x - -ε by linarith)]
    have : |r - r'| ≤ 1 := abs_le.2 ⟨by linarith [hr.1, hr'.2], by linarith [hr.2, hr'.1]⟩
    nlinarith [abs_nonneg (r - r')]

/-! ### Polygonal lines -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M k : ℕ} {w : ℕ → E} {u : ℝ}

/-- The two edges through the vertex `w (k + 1)`, with the corner rounded. -/
noncomputable def corner (ε : ℝ) (w : ℕ → E) (k : ℕ) (u : ℝ) : E :=
  w (k + 1) + (u - (k + 1)) • (w (k + 1) - w k) +
    soft ε (u - (k + 1)) • (w (k + 2) - w (k + 1) - (w (k + 1) - w k))

/-- The polygonal line through the points `w 0, …, w M`, run through with `w k` at the time `k`, and
with its corners rounded within the time `ε`. -/
noncomputable def bend (ε : ℝ) (M : ℕ) (w : ℕ → E) (u : ℝ) : E :=
  corner ε w (min (M - 2) ⌊u - 1 / 2⌋₊) u

/-- Near a vertex only one corner matters. -/
theorem bend_eq_corner (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2) (hk : k + 2 ≤ M) (h0 : k = 0 ∨ k + ε ≤ u)
    (h1 : k + 2 = M ∨ u ≤ k + 2 - ε) : bend ε M w u = corner ε w k u := by
  obtain ⟨l, hl⟩ : ∃ l, min (M - 2) ⌊u - 1 / 2⌋₊ = l := ⟨_, rfl⟩
  rw [bend, hl]
  rcases lt_trichotomy l k with h | rfl | h
  · -- the corner before
    have h2 : ⌊u - 1 / 2⌋₊ = l := by omega
    have h3 : u - 1 / 2 < l + 1 := by
      rw [← h2]
      exact Nat.lt_floor_add_one _
    have h4 := h0.resolve_left (by omega)
    obtain rfl : k = l + 1 := by
      have : (k : ℝ) < l + 2 := by linarith
      have : k < l + 2 := by exact_mod_cast this
      omega
    push_cast at h4
    rw [corner, corner, soft_of_ge hε (by linarith : ε ≤ u - (l + 1)),
      soft_of_le hε (by push_cast; linarith : u - (((l + 1 : ℕ) : ℝ) + 1) ≤ -ε)]
    push_cast
    module
  · rfl
  · -- the corner after
    have h2 : l ≤ ⌊u - 1 / 2⌋₊ := by omega
    have h3 : (l : ℝ) ≤ u - 1 / 2 := (Nat.le_floor_iff' (by omega)).1 h2
    have h4 := h1.resolve_left (by omega)
    obtain rfl : l = k + 1 := by
      have : (l : ℝ) < k + 2 := by linarith
      have : l < k + 2 := by exact_mod_cast this
      omega
    push_cast at h3
    rw [corner, corner, soft_of_ge hε (by linarith : ε ≤ u - (k + 1)),
      soft_of_le hε (by push_cast; linarith : u - (((k + 1 : ℕ) : ℝ) + 1) ≤ -ε)]
    push_cast
    module

/-- Away from the corners the line is straight. -/
theorem bend_edge (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2) (hM : 2 ≤ M) (hk : k < M) {r : ℝ}
    (h0 : k = 0 ∨ ε ≤ r) (h1 : k + 1 = M ∨ r ≤ 1 - ε) :
    bend ε M w (k + r) = lineMap (w k) (w (k + 1)) r := by
  by_cases h : k + 1 = M
  · obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    have h2 := h0.resolve_left (by omega)
    rw [bend_eq_corner (k := l) hε hε' (by omega) (Or.inr (by push_cast; linarith))
      (Or.inl (by omega)), corner, soft_of_ge hε (by push_cast; linarith), lineMap_apply_module']
    push_cast
    module
  · have h2 := h1.resolve_left h
    rw [bend_eq_corner (k := k) hε hε' (by omega) (h0.imp_right fun h => by linarith)
      (Or.inr (by linarith)), corner, soft_of_le hε (by linarith), lineMap_apply_module']
    module

/-- Every time is near a vertex, and not near any other. -/
theorem exists_window (hM : 2 ≤ M) (u : ℝ) :
    ∃ k, k + 2 ≤ M ∧ (k = 0 ∨ k + 1 / 2 ≤ u) ∧ (k + 2 = M ∨ u ≤ k + 3 / 2) := by
  refine ⟨min (M - 2) ⌊u - 1 / 2⌋₊, by omega, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (min (M - 2) ⌊u - 1 / 2⌋₊) with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      have := (Nat.le_floor_iff' (by omega)).1 (min_le_right (M - 2) ⌊u - 1 / 2⌋₊)
      linarith
  · rcases le_or_gt (M - 2) ⌊u - 1 / 2⌋₊ with h | h
    · exact Or.inl (by omega)
    · refine Or.inr ?_
      rw [min_eq_right h.le]
      linarith [Nat.lt_floor_add_one (u - 1 / 2)]

/-- Near every time the line is a single corner. -/
theorem exists_eventuallyEq_corner (hε : 0 ≤ ε) (hε' : ε < 1 / 2) (hM : 2 ≤ M) (w : ℕ → E) (u : ℝ) :
    ∃ k, k + 2 ≤ M ∧ bend ε M w =ᶠ[𝓝 u] corner ε w k := by
  obtain ⟨k, hk, h0, h1⟩ := exists_window hM u
  refine ⟨k, hk, ?_⟩
  filter_upwards [Ioo_mem_nhds (show u - (1 / 2 - ε) < u by linarith)
    (show u < u + (1 / 2 - ε) by linarith)] with x hx
  exact bend_eq_corner hε hε'.le hk (h0.imp_right fun h => by linarith [hx.1])
    (h1.imp_right fun h => by linarith [hx.2])

/-- The line with rounded corners is smooth. -/
theorem contDiff_bend (hε : 0 < ε) (hε' : ε < 1 / 2) (hM : 2 ≤ M) : ContDiff ℝ ∞ (bend ε M w) := by
  refine contDiff_iff_contDiffAt.2 fun u => ?_
  obtain ⟨k, -, h⟩ := exists_eventuallyEq_corner hε.le hε' hM w u
  have hc : ContDiff ℝ ∞ (corner ε w k) := by
    have := contDiff_soft hε.ne'
    unfold corner
    fun_prop
  exact hc.contDiffAt.congr_of_eventuallyEq h

/-- The polygonal line is continuous. -/
theorem continuous_bend_zero (hM : 2 ≤ M) : Continuous (bend 0 M w) := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  obtain ⟨k, -, h⟩ := exists_eventuallyEq_corner le_rfl (by norm_num) hM w u
  have hs : Continuous (soft 0) := by
    have : soft 0 = fun x => max x 0 := funext fun x => if_pos rfl
    rw [this]
    fun_prop
  have hc : Continuous (corner 0 w k) := by
    unfold corner
    fun_prop
  exact hc.continuousAt.congr h.symm

/-- Near a vertex the line advances in a direction between those of the two edges. -/
theorem exists_bend_sub (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2) (hk : k + 2 ≤ M) {u' : ℝ}
    (h0 : k = 0 ∨ k + ε ≤ u) (h1 : k + 2 = M ∨ u ≤ k + 2 - ε) (h0' : k = 0 ∨ k + ε ≤ u')
    (h1' : k + 2 = M ∨ u' ≤ k + 2 - ε) : ∃ r ∈ Icc (0 : ℝ) 1, bend ε M w u - bend ε M w u' =
      (u - u') • lineMap (w (k + 1) - w k) (w (k + 2) - w (k + 1)) r := by
  obtain ⟨r, hr, h⟩ := exists_soft_sub hε (u - (k + 1)) (u' - (k + 1))
  refine ⟨r, hr, ?_⟩
  rw [bend_eq_corner hε hε' hk h0 h1, bend_eq_corner hε hε' hk h0' h1', corner, corner,
    sub_eq_iff_eq_add.1 h, lineMap_apply_module']
  module

/-- Rounding the corners is a small change. -/
theorem norm_bend_sub_le (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2) (hM : 2 ≤ M) {C : ℝ}
    (hC : ∀ k, k + 2 ≤ M → ‖w (k + 2) - w (k + 1) - (w (k + 1) - w k)‖ ≤ C) (u : ℝ) :
    ‖bend ε M w u - bend 0 M w u‖ ≤ 2 * ε * C := by
  obtain ⟨k, hk, h0, h1⟩ := exists_window hM u
  rw [bend_eq_corner hε hε' hk (h0.imp_right fun h => by linarith)
    (h1.imp_right fun h => by linarith), bend_eq_corner le_rfl (by norm_num) hk
    (h0.imp_right fun h => by linarith) (h1.imp_right fun h => by linarith), corner, corner,
    add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (abs_soft_sub_le hε _) (hC k hk) (norm_nonneg _) (by linarith)

/-- The line depends linearly on its vertices. -/
theorem bend_add_smul (ε : ℝ) (M : ℕ) (w w' : ℕ → E) (c u : ℝ) :
    bend ε M (fun k => w k + c • w' k) u = bend ε M w u + c • bend ε M w' u := by
  simp only [bend, corner]
  module

end Checks.StringLinkMoves
