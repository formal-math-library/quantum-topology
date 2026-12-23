/-
Smooth staircase functions.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Smooth staircase functions

For a sequence `a : ℤ → ℝ` the staircase function `Real.stair a` is the smooth function on the
real line that is constant equal to `a q` on the interval `[2q, 2q + 1]` and moves monotonically
from `a q` to `a (q + 1)` on the interval `[2q + 1, 2q + 2]`, following Mathlib's smooth
transition `Real.smoothTransition`.  Such functions parametrize smooth curves that run along a
polygon with horizontal and vertical edges, stopping at the corners.

## Main results

* `Real.deriv_smoothTransition_pos`: the smooth transition has positive derivative on `(0, 1)`.
* `Real.stair_of_mem_Icc`, `Real.stair_eq`: the values of the staircase function.
* `Real.contDiff_stair`: the staircase function is smooth.
* `Real.hasDerivAt_stair`: its derivative.
* `Real.stair_add`: it is periodic if the sequence is.
-/

open scoped ContDiff

namespace Real

/-- The smooth transition has positive derivative at every point strictly between `0` and `1`. -/
theorem deriv_smoothTransition_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    0 < deriv smoothTransition t := by
  have h1' : 0 < 1 - t := sub_pos.2 h1
  have hf := expNegInvGlue_hasDerivAt_of_pos h0
  have hg : HasDerivAt (fun y : ℝ => expNegInvGlue (1 - y))
      (-(expNegInvGlue (1 - t) * ((1 - t) ^ 2)⁻¹)) t := by
    have h := expNegInvGlue_hasDerivAt_of_pos h1'
    have h' := h.comp t ((hasDerivAt_id t).const_sub 1)
    simpa [Function.comp_def] using h'
  have hA : 0 < expNegInvGlue t := expNegInvGlue.pos_of_pos h0
  have hB : 0 < expNegInvGlue (1 - t) := expNegInvGlue.pos_of_pos h1'
  have hden : expNegInvGlue t + expNegInvGlue (1 - t) ≠ 0 := (add_pos hA hB).ne'
  have h : HasDerivAt (fun y : ℝ => expNegInvGlue y / (expNegInvGlue y + expNegInvGlue (1 - y)))
      _ t := hf.div (hf.add hg) hden
  have h2 : (fun y : ℝ => expNegInvGlue y / (expNegInvGlue y + expNegInvGlue (1 - y)))
      = smoothTransition := rfl
  rw [h2] at h
  rw [h.deriv]
  apply div_pos _ (by positivity)
  have h3 : expNegInvGlue t * (t ^ 2)⁻¹ * (expNegInvGlue t + expNegInvGlue (1 - t)) -
      expNegInvGlue t * (expNegInvGlue t * (t ^ 2)⁻¹ +
        -(expNegInvGlue (1 - t) * ((1 - t) ^ 2)⁻¹)) =
      expNegInvGlue t * expNegInvGlue (1 - t) * (t ^ 2)⁻¹ +
        expNegInvGlue t * expNegInvGlue (1 - t) * ((1 - t) ^ 2)⁻¹ := by ring
  rw [h3]
  positivity

/-- The staircase function of a sequence `a`: constant equal to `a q` on `[2q, 2q + 1]`, and
moving from `a q` to `a (q + 1)` on `[2q + 1, 2q + 2]` along the smooth transition. -/
noncomputable def stair (a : ℤ → ℝ) (τ : ℝ) : ℝ :=
  a ⌊τ / 2⌋ + (a (⌊τ / 2⌋ + 1) - a ⌊τ / 2⌋) * smoothTransition (τ - 2 * ⌊τ / 2⌋ - 1)

/-- On the interval `[2q, 2q + 3]` the staircase function is given by one smooth formula. -/
theorem stair_eq (a : ℤ → ℝ) {q : ℤ} {τ : ℝ} (h1 : 2 * (q : ℝ) ≤ τ) (h2 : τ ≤ 2 * q + 3) :
    stair a τ = a q + (a (q + 1) - a q) * smoothTransition (τ - 2 * q - 1) := by
  have hf : ⌊τ / 2⌋ = q ∨ ⌊τ / 2⌋ = q + 1 := by
    have h3 : q ≤ ⌊τ / 2⌋ := Int.le_floor.2 (by linarith)
    have h4 : ⌊τ / 2⌋ < q + 2 := Int.floor_lt.2 (by push_cast; linarith)
    omega
  rcases hf with hf | hf
  · simp only [stair, hf]
  · have h5 : ((q + 1 : ℤ) : ℝ) ≤ τ / 2 := by
      rw [← hf]
      exact Int.floor_le (τ / 2)
    push_cast at h5
    simp only [stair, hf]
    rw [smoothTransition.zero_of_nonpos (by push_cast; linarith),
      smoothTransition.one_of_one_le (by linarith)]
    ring

/-- The staircase function of `a` is constant equal to `a q` on `[2q, 2q + 1]`. -/
theorem stair_of_mem_Icc (a : ℤ → ℝ) {q : ℤ} {τ : ℝ} (h1 : 2 * (q : ℝ) ≤ τ)
    (h2 : τ ≤ 2 * q + 1) : stair a τ = a q := by
  rw [stair_eq a h1 (by linarith), smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The staircase function is smooth. -/
theorem contDiff_stair (a : ℤ → ℝ) : ContDiff ℝ ∞ (stair a) := by
  rw [contDiff_iff_contDiffAt]
  intro τ
  obtain ⟨q, h1, h2⟩ : ∃ q : ℤ, 2 * (q : ℝ) < τ ∧ τ < 2 * q + 3 := by
    refine ⟨⌈τ / 2⌉ - 1, ?_, ?_⟩
    · have := Int.ceil_lt_add_one (τ / 2)
      push_cast
      linarith
    · have := Int.le_ceil (τ / 2)
      push_cast
      linarith
  have h3 : ContDiffAt ℝ ∞
      (fun τ : ℝ => a q + (a (q + 1) - a q) * smoothTransition (τ - 2 * q - 1)) τ := by
    apply ContDiff.contDiffAt
    exact contDiff_const.add (contDiff_const.mul
      (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).sub contDiff_const)))
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h1 h2] with t ht
  exact stair_eq a ht.1.le ht.2.le

/-- The derivative of the staircase function on the interval `(2q, 2q + 3)`. -/
theorem hasDerivAt_stair (a : ℤ → ℝ) {q : ℤ} {τ : ℝ} (h1 : 2 * (q : ℝ) < τ)
    (h2 : τ < 2 * q + 3) :
    HasDerivAt (stair a) ((a (q + 1) - a q) * deriv smoothTransition (τ - 2 * q - 1)) τ := by
  have hS : HasDerivAt smoothTransition (deriv smoothTransition (τ - 2 * q - 1))
      (τ - 2 * q - 1) :=
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h4 : HasDerivAt (fun τ : ℝ => τ - 2 * q - 1) 1 τ :=
    ((hasDerivAt_id τ).sub_const _).sub_const _
  have h5 := ((hS.comp τ h4).const_mul (a (q + 1) - a q)).const_add (a q)
  rw [mul_one] at h5
  refine h5.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h1 h2] with t ht
  exact stair_eq a ht.1.le ht.2.le

/-- The staircase function of a sequence of period `p` has period `2p`. -/
theorem stair_add (a : ℤ → ℝ) {p : ℤ} (ha : ∀ q, a (q + p) = a q) (τ : ℝ) :
    stair a (τ + 2 * p) = stair a τ := by
  have h : ⌊(τ + 2 * p) / 2⌋ = ⌊τ / 2⌋ + p := by
    rw [show (τ + 2 * (p : ℝ)) / 2 = τ / 2 + p by ring, Int.floor_add_intCast]
  have h' : τ + 2 * (p : ℝ) - 2 * ((⌊τ / 2⌋ + p : ℤ) : ℝ) - 1 = τ - 2 * (⌊τ / 2⌋ : ℝ) - 1 := by
    push_cast
    ring
  simp only [stair, h]
  rw [ha, show ⌊τ / 2⌋ + p + 1 = ⌊τ / 2⌋ + 1 + p by ring, ha, h']

/-- Shifting the sequence by `m` terms shifts its staircase function by `2m`. -/
theorem stair_shift (a : ℤ → ℝ) (m : ℤ) (τ : ℝ) :
    stair (fun q => a (q + m)) τ = stair a (τ + 2 * m) := by
  have h : ⌊(τ + 2 * m) / 2⌋ = ⌊τ / 2⌋ + m := by
    rw [show (τ + 2 * (m : ℝ)) / 2 = τ / 2 + m by ring, Int.floor_add_intCast]
  have h' : τ + 2 * (m : ℝ) - 2 * ((⌊τ / 2⌋ + m : ℤ) : ℝ) - 1 = τ - 2 * (⌊τ / 2⌋ : ℝ) - 1 := by
    push_cast
    ring
  simp only [stair, h]
  rw [h', show ⌊τ / 2⌋ + m + 1 = ⌊τ / 2⌋ + 1 + m by ring]

end Real
