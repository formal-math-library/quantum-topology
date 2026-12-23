/-
Projective maps of the circle that fix a point.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Projective maps of the circle

In the parameter `u = s / (1 + c)` of the points `(c, s)` of the unit circle the map
`u ↦ (u - m) / σ`, with `σ > 0`, is a smooth bijection of the circle with inverse of the same
form.

## Main definitions

* `DefectTQFT.TwoPointDisc.boost`: the map.

## Main results

* `DefectTQFT.TwoPointDisc.boost_boost`: the inverse.
* `DefectTQFT.TwoPointDisc.boost_halfTangent`: the points sent to `(0, ±1)`.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace DefectTQFT.TwoPointDisc

/-- The denominator of the projective map. -/
def boostDen (m σ : ℝ) (e : ℝ × ℝ) : ℝ :=
  σ ^ 2 * (1 + e.1) + (1 - e.1) - 2 * m * e.2 + m ^ 2 * (1 + e.1)

/-- The projective map `u ↦ (u - m) / σ` of the circle, `u = e.2 / (1 + e.1)`. -/
def boost (m σ : ℝ) (e : ℝ × ℝ) : ℝ × ℝ :=
  ((σ ^ 2 * (1 + e.1) - (1 - e.1) + 2 * m * e.2 - m ^ 2 * (1 + e.1)) / boostDen m σ e,
    2 * σ * (e.2 - m * (1 + e.1)) / boostDen m σ e)

theorem boostDen_pos {m σ : ℝ} (hσ : 0 < σ) {e : ℝ × ℝ} (he : e.1 ^ 2 + e.2 ^ 2 = 1) :
    0 < boostDen m σ e := by
  unfold boostDen
  by_cases h : 1 + e.1 = 0
  · have : e.2 = 0 := by nlinarith
    rw [this, h]
    linarith
  · have hc : 0 < 1 + e.1 := lt_of_le_of_ne (by nlinarith) (Ne.symm h)
    have h2 : (σ ^ 2 * (1 + e.1) + (1 - e.1) - 2 * m * e.2 + m ^ 2 * (1 + e.1)) * (1 + e.1) =
        σ ^ 2 * (1 + e.1) ^ 2 + (e.2 - m * (1 + e.1)) ^ 2 := by linear_combination -he
    have : 0 < σ ^ 2 * (1 + e.1) ^ 2 + (e.2 - m * (1 + e.1)) ^ 2 := by positivity
    rw [← h2] at this
    exact pos_of_mul_pos_left this hc.le

theorem boost_sq_add {m σ : ℝ} (hσ : 0 < σ) {e : ℝ × ℝ} (he : e.1 ^ 2 + e.2 ^ 2 = 1) :
    (boost m σ e).1 ^ 2 + (boost m σ e).2 ^ 2 = 1 := by
  have h := (boostDen_pos (m := m) hσ he).ne'
  simp only [boost]
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero _ h)]
  unfold boostDen
  linear_combination 4 * σ ^ 2 * he

/-- **The inverse map.** -/
theorem boost_boost {m σ : ℝ} (hσ : 0 < σ) {e : ℝ × ℝ} (he : e.1 ^ 2 + e.2 ^ 2 = 1) :
    boost (-m / σ) σ⁻¹ (boost m σ e) = e := by
  have h := (boostDen_pos (m := m) hσ he).ne'
  have h1 : 1 + (boost m σ e).1 = 2 * σ ^ 2 * (1 + e.1) / boostDen m σ e := by
    simp only [boost]
    rw [eq_div_iff h, add_mul, div_mul_cancel₀ _ h]
    unfold boostDen
    ring
  have h2 : 1 - (boost m σ e).1 =
      2 * ((1 - e.1) - 2 * m * e.2 + m ^ 2 * (1 + e.1)) / boostDen m σ e := by
    simp only [boost]
    rw [eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]
    unfold boostDen
    ring
  have h3 : (boost m σ e).2 = 2 * σ * (e.2 - m * (1 + e.1)) / boostDen m σ e := rfl
  have hd : boostDen (-m / σ) σ⁻¹ (boost m σ e) = 4 / boostDen m σ e := by
    rw [boostDen, h1, h2, h3]
    field_simp
    ring
  conv_lhs => rw [boost]
  rw [hd, h1, h2, h3]
  refine Prod.ext ?_ ?_
  · show _ / _ = _
    field_simp
    ring
  · show _ / _ = _
    field_simp
    ring

theorem boost_zero_one {e : ℝ × ℝ} : boost 0 1 e = e := by
  refine Prod.ext ?_ ?_ <;> simp [boost, boostDen] <;> ring

/-- The point of half tangent `m ± σ` goes to `(0, ±1)`. -/
theorem boost_halfTangent {m σ t : ℝ} (hσ : 0 < σ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (ht : t ∈ Ioo (-π) π) (h : tan (t / 2) = m + ε * σ) : boost m σ (cos t, sin t) = (0, ε) := by
  have hc : 0 < cos (t / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hs : sin t = 2 * sin (t / 2) * cos (t / 2) := by
    rw [← sin_two_mul]; ring_nf
  have hc' : cos t = 2 * cos (t / 2) ^ 2 - 1 := by
    rw [← cos_two_mul]; ring_nf
  rw [tan_eq_sin_div_cos, div_eq_iff hc.ne'] at h
  have hsq := sin_sq_add_cos_sq (t / 2)
  have hd : boostDen m σ (cos t, sin t) = 4 * σ ^ 2 * cos (t / 2) ^ 2 := by
    simp only [boostDen, hs, hc']
    rw [h] at hsq ⊢
    rcases hε with rfl | rfl <;> linear_combination -2 * hsq
  refine Prod.ext ?_ ?_
  · simp only [boost]
    rw [div_eq_zero_iff]
    left
    simp only [hs, hc']
    rw [h] at hsq ⊢
    rcases hε with rfl | rfl <;> linear_combination 2 * hsq
  · simp only [boost, hd]
    rw [div_eq_iff (by positivity), hs, hc', h]
    rcases hε with rfl | rfl <;> ring

theorem contDiffAt_boost {m σ : ℝ} {e : ℝ × ℝ} (h : boostDen m σ e ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × (ℝ × ℝ) => boost z.1 z.2.1 z.2.2) (m, σ, e) := by
  have hden : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × (ℝ × ℝ) => boostDen z.1 z.2.1 z.2.2) (m, σ, e) := by
    unfold boostDen
    fun_prop
  exact (ContDiffAt.div (by fun_prop) hden h).prodMk (ContDiffAt.div (by fun_prop) hden h)

end DefectTQFT.TwoPointDisc

end
