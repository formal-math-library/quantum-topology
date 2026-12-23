import Canon.Lemmas.Braid.ConfLoop
import Canon.Lemmas.Analysis.SmoothTransition

/-!
# Sums of smooth bumps over consecutive intervals

Given consecutive intervals `[lo 0, hi 0]`, `[lo 1, hi 1]`, …, `[lo (M - 1), hi (M - 1)]` of the
line, any two of whose end points are at least `2 * δ` apart, `bumpSum δ lo hi M` is a smooth
function with values in `[0, 1]` that is less than `1 / 2` outside the intervals, equal to
`1 / 2` at their end points and greater than `1 / 2` strictly inside them.  It is used for the
height of a strand that passes over on the complement of the intervals and under on them.
-/

open scoped ContDiff

namespace Braid

/-- The step centred at `c` of half-width `δ` takes the value `1 / 2` at `c`. -/
theorem step_centre {δ : ℝ} (hδ : 0 < δ) (c : ℝ) : step (c - δ) (c + δ) c = 1 / 2 := by
  have h : (c - (c - δ)) / (c + δ - (c - δ)) = 1 / 2 := by
    rw [div_eq_iff (by linarith)]
    ring
  rw [step, h, Real.smoothTransition_half]

/-- Before its centre the centred step is less than `1 / 2`. -/
theorem step_lt_half {δ c θ : ℝ} (hδ : 0 < δ) (h : θ < c) : step (c - δ) (c + δ) θ < 1 / 2 := by
  refine Real.smoothTransition_lt_half ?_
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- After its centre the centred step is greater than `1 / 2`. -/
theorem half_lt_step {δ c θ : ℝ} (hδ : 0 < δ) (h : c < θ) : 1 / 2 < step (c - δ) (c + δ) θ := by
  refine Real.half_lt_smoothTransition ?_
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-- The sum over `u < M` of the smooth bumps that rise around `lo u` and fall around `hi u`,
each within a distance `δ`. -/
noncomputable def bumpSum (δ : ℝ) (lo hi : ℕ → ℝ) (M : ℕ) (θ : ℝ) : ℝ :=
  ∑ u ∈ Finset.range M, (step (lo u - δ) (lo u + δ) θ - step (hi u - δ) (hi u + δ) θ)

/-- The sum of bumps is a smooth function. -/
theorem contDiff_bumpSum (δ : ℝ) (lo hi : ℕ → ℝ) (M : ℕ) :
    ContDiff ℝ ∞ (bumpSum δ lo hi M) :=
  ContDiff.sum fun _ _ => (contDiff_step _ _).sub (contDiff_step _ _)

section

variable {δ : ℝ} {lo hi : ℕ → ℝ} {M : ℕ}

/-- Each interval ends at least `2 * δ` before every later interval begins. -/
theorem hi_add_le_lo_of_lt (hδ : 0 < δ) (h1 : ∀ u < M, lo u + 2 * δ ≤ hi u)
    (h2 : ∀ u, u + 1 < M → hi u + 2 * δ ≤ lo (u + 1)) {u v : ℕ} (huv : u < v) (hv : v < M) :
    hi u + 2 * δ ≤ lo v := by
  induction v with
  | zero => exact absurd huv (Nat.not_lt_zero u)
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 huv with h | rfl
    · have h3 := ih h (by omega)
      have h4 := h1 k (by omega)
      have h5 := h2 k hv
      linarith
    · exact h2 u hv

/-- A bump vanishes up to a distance `δ` before its interval. -/
theorem step_sub_step_of_le (hδ : 0 < δ) {a b θ : ℝ} (hab : a + 2 * δ ≤ b) (hθ : θ ≤ a - δ) :
    step (a - δ) (a + δ) θ - step (b - δ) (b + δ) θ = 0 := by
  rw [step_of_le (by linarith) hθ, step_of_le (by linarith) (by linarith), sub_zero]

/-- A bump vanishes from a distance `δ` after its interval on. -/
theorem step_sub_step_of_ge (hδ : 0 < δ) {a b θ : ℝ} (hab : a + 2 * δ ≤ b) (hθ : b + δ ≤ θ) :
    step (a - δ) (a + δ) θ - step (b - δ) (b + δ) θ = 0 := by
  rw [step_of_ge (by linarith) (by linarith), step_of_ge (by linarith) hθ, sub_self]

/-- At an angle that lies after the intervals before the `u`-th one and before the intervals
after it, each with a margin `δ`, only the `u`-th bump contributes to the sum. -/
theorem bumpSum_eq_single (hδ : 0 < δ) (h1 : ∀ u < M, lo u + 2 * δ ≤ hi u) {u : ℕ} (hu : u < M)
    {θ : ℝ} (h3 : ∀ w < u, hi w + δ ≤ θ) (h4 : ∀ v, u < v → v < M → θ ≤ lo v - δ) :
    bumpSum δ lo hi M θ = step (lo u - δ) (lo u + δ) θ - step (hi u - δ) (hi u + δ) θ := by
  refine Finset.sum_eq_single_of_mem u (Finset.mem_range.2 hu) fun v hv hvu => ?_
  have hvM := Finset.mem_range.1 hv
  rcases lt_or_gt_of_ne hvu with h | h
  · exact step_sub_step_of_ge hδ (h1 v hvM) (h3 v h)
  · exact step_sub_step_of_le hδ (h1 v hvM) (h4 v h hvM)

/-- Before the first interval the sum vanishes. -/
theorem bumpSum_of_le (hδ : 0 < δ) (h1 : ∀ u < M, lo u + 2 * δ ≤ hi u)
    (h2 : ∀ u, u + 1 < M → hi u + 2 * δ ≤ lo (u + 1)) {θ : ℝ} (hθ : θ ≤ lo 0 - δ) :
    bumpSum δ lo hi M θ = 0 := by
  refine Finset.sum_eq_zero fun u hu => ?_
  have huM := Finset.mem_range.1 hu
  refine step_sub_step_of_le hδ (h1 u huM) ?_
  rcases Nat.eq_zero_or_pos u with rfl | h
  · exact hθ
  · have h3 := hi_add_le_lo_of_lt hδ h1 h2 h huM
    have h4 := h1 0 (by omega)
    linarith

/-- After the last interval the sum vanishes. -/
theorem bumpSum_of_ge (hδ : 0 < δ) (h1 : ∀ u < M, lo u + 2 * δ ≤ hi u)
    (h2 : ∀ u, u + 1 < M → hi u + 2 * δ ≤ lo (u + 1)) {θ : ℝ} (hθ : hi (M - 1) + δ ≤ θ) :
    bumpSum δ lo hi M θ = 0 := by
  refine Finset.sum_eq_zero fun u hu => ?_
  have huM := Finset.mem_range.1 hu
  refine step_sub_step_of_ge hδ (h1 u huM) ?_
  rcases Nat.lt_or_ge u (M - 1) with h | h
  · have h3 := hi_add_le_lo_of_lt hδ h1 h2 h (by omega)
    have h4 := h1 (M - 1) (by omega)
    linarith
  · have : u = M - 1 := by omega
    rw [this]
    exact hθ

/-- At the beginning of each interval the sum is `1 / 2`. -/
theorem bumpSum_lo (hδ : 0 < δ) (h1 : ∀ u < M, lo u + 2 * δ ≤ hi u)
    (h2 : ∀ u, u + 1 < M → hi u + 2 * δ ≤ lo (u + 1)) {u : ℕ} (hu : u < M) :
    bumpSum δ lo hi M (lo u) = 1 / 2 := by
  have h5 := h1 u hu
  rw [bumpSum_eq_single hδ h1 hu, step_centre hδ, step_of_le (by linarith) (by linarith),
    sub_zero]
  · intro w hw
    have := hi_add_le_lo_of_lt hδ h1 h2 hw hu
    linarith
  · intro v hv hvM
    have := hi_add_le_lo_of_lt hδ h1 h2 hv hvM
    linarith

/-- At the end of each interval the sum is `1 / 2`. -/
theorem bumpSum_hi (hδ : 0 < δ) (h1 : ∀ u < M, lo u + 2 * δ ≤ hi u)
    (h2 : ∀ u, u + 1 < M → hi u + 2 * δ ≤ lo (u + 1)) {u : ℕ} (hu : u < M) :
    bumpSum δ lo hi M (hi u) = 1 / 2 := by
  have h5 := h1 u hu
  rw [bumpSum_eq_single hδ h1 hu, step_centre hδ, step_of_ge (by linarith) (by linarith)]
  · norm_num
  · intro w hw
    have := hi_add_le_lo_of_lt hδ h1 h2 hw hu
    linarith
  · intro v hv hvM
    have := hi_add_le_lo_of_lt hδ h1 h2 hv hvM
    linarith

/-- Strictly inside each interval the sum is greater than `1 / 2`. -/
theorem half_lt_bumpSum (hδ : 0 < δ) (h1 : ∀ u < M, lo u + 2 * δ ≤ hi u)
    (h2 : ∀ u, u + 1 < M → hi u + 2 * δ ≤ lo (u + 1)) {u : ℕ} (hu : u < M) {θ : ℝ}
    (hθ1 : lo u < θ) (hθ2 : θ < hi u) : 1 / 2 < bumpSum δ lo hi M θ := by
  have h5 := h1 u hu
  rw [bumpSum_eq_single hδ h1 hu]
  · rcases le_or_gt θ (hi u - δ) with h | h
    · rw [step_of_le (by linarith) h, sub_zero]
      exact half_lt_step hδ hθ1
    · rw [step_of_ge (by linarith) (by linarith)]
      have := step_lt_half hδ hθ2
      linarith
  · intro w hw
    have := hi_add_le_lo_of_lt hδ h1 h2 hw hu
    linarith
  · intro v hv hvM
    have := hi_add_le_lo_of_lt hδ h1 h2 hv hvM
    linarith

/-- Before the first interval the sum is less than `1 / 2`. -/
theorem bumpSum_lt_half_of_lt (hδ : 0 < δ) (h1 : ∀ u < M, lo u + 2 * δ ≤ hi u)
    (h2 : ∀ u, u + 1 < M → hi u + 2 * δ ≤ lo (u + 1)) {θ : ℝ} (hθ : θ < lo 0) :
    bumpSum δ lo hi M θ < 1 / 2 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [bumpSum]
  · have h5 := h1 0 hM
    rw [bumpSum_eq_single hδ h1 hM]
    · have h6 := step_lt_half hδ hθ
      have h7 := step_nonneg (hi 0 - δ) (hi 0 + δ) θ
      linarith
    · intro w hw
      exact absurd hw (Nat.not_lt_zero w)
    · intro v hv hvM
      have := hi_add_le_lo_of_lt hδ h1 h2 hv hvM
      linarith

/-- Strictly between two consecutive intervals the sum is less than `1 / 2`. -/
theorem bumpSum_lt_half_of_between (hδ : 0 < δ) (h1 : ∀ u < M, lo u + 2 * δ ≤ hi u)
    (h2 : ∀ u, u + 1 < M → hi u + 2 * δ ≤ lo (u + 1)) {u : ℕ} (hu : u + 1 < M) {θ : ℝ}
    (hθ1 : hi u < θ) (hθ2 : θ < lo (u + 1)) : bumpSum δ lo hi M θ < 1 / 2 := by
  have h5 := h1 u (by omega)
  have h6 := h1 (u + 1) hu
  have h7 := h2 u hu
  rcases le_or_gt θ (lo (u + 1) - δ) with h | h
  · rw [bumpSum_eq_single hδ h1 (show u < M by omega)]
    · have h8 := half_lt_step hδ hθ1
      have h9 := step_le_one (lo u - δ) (lo u + δ) θ
      linarith
    · intro w hw
      have := hi_add_le_lo_of_lt hδ h1 h2 hw (show u < M by omega)
      linarith
    · intro v hv hvM
      rcases Nat.lt_or_ge (u + 1) v with h' | h'
      · have := hi_add_le_lo_of_lt hδ h1 h2 h' hvM
        linarith
      · have : v = u + 1 := by omega
        rw [this]
        exact h
  · rw [bumpSum_eq_single hδ h1 hu]
    · have h8 := step_lt_half hδ hθ2
      have h9 := step_nonneg (hi (u + 1) - δ) (hi (u + 1) + δ) θ
      linarith
    · intro w hw
      rcases Nat.lt_or_ge w u with h' | h'
      · have := hi_add_le_lo_of_lt hδ h1 h2 h' (show u < M by omega)
        linarith
      · have : w = u := by omega
        rw [this]
        linarith
    · intro v hv hvM
      have := hi_add_le_lo_of_lt hδ h1 h2 hv hvM
      linarith

/-- After the last interval the sum is less than `1 / 2`. -/
theorem bumpSum_lt_half_of_gt (hδ : 0 < δ) (h1 : ∀ u < M, lo u + 2 * δ ≤ hi u)
    (h2 : ∀ u, u + 1 < M → hi u + 2 * δ ≤ lo (u + 1)) {θ : ℝ} (hθ : hi (M - 1) < θ) :
    bumpSum δ lo hi M θ < 1 / 2 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [bumpSum]
  · have hu : M - 1 < M := by omega
    have h5 := h1 (M - 1) hu
    rw [bumpSum_eq_single hδ h1 hu]
    · have h6 := half_lt_step hδ hθ
      have h7 := step_le_one (lo (M - 1) - δ) (lo (M - 1) + δ) θ
      linarith
    · intro w hw
      have := hi_add_le_lo_of_lt hδ h1 h2 hw hu
      linarith
    · intro v hv hvM
      omega

end

end Braid
