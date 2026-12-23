/-
Lemmas only: a reading at the two ends of a short piece of a neck.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Comparison at the ends of a short piece

A reading that changes with speed `v ≠ 0` along a curve through a point takes, at any two points
near those of the times `-δ / 2` and `δ / 2` of the curve, values that differ with the sign of
`v`, for every small `δ`.  So only the velocity of the disc decides which end of a short piece of
a neck has the lower value.

## Main results

* `FarFloer.Signs.eventually_exists_mul_sub_pos`: the comparison.
-/

open scoped Topology
open Set Metric Filter Asymptotics

namespace FarFloer.Signs

/-- **The comparison.**  Near the points of the times `-δ / 2` and `δ / 2` the values of a reading
differ with the sign of its speed along the curve, for small `δ`. -/
theorem eventually_exists_mul_sub_pos {Y : Type*} [PseudoMetricSpace Y] {γ : ℝ → Y} {f : Y → ℝ}
    {v : ℝ} (hder : HasDerivAt (fun h => f (γ h)) v 0) (hv : v ≠ 0) (hγ : ContinuousAt γ 0)
    (hf : ∀ᶠ y in 𝓝 (γ 0), ContinuousAt f y) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ ε > 0, ∀ y y', dist y (γ (-(δ / 2))) ≤ ε →
      dist y' (γ (δ / 2)) ≤ ε → 0 < v * (f y' - f y) := by
  have hsmall := ((hasDerivAt_iff_isLittleO.1 hder).def (c := |v| / 4) (by positivity)).and
    (hγ.eventually hf)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hsmall
  filter_upwards [Ioo_mem_nhdsGT hr] with δ ⟨hδ0, hδr⟩
  obtain ⟨hp, hfp⟩ := hball (y := δ / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ0)]
    linarith)
  obtain ⟨hm, hfm⟩ := hball (y := -(δ / 2)) (by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ0)]
    linarith)
  simp only [sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hδ0)] at hp hm
  have hv2 : 0 < |v| := abs_pos.2 hv
  set c : ℝ := |v| * δ / 16 with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨e₁, he₁, h₁⟩ := Metric.continuousAt_iff.1 hfp c hc0
  obtain ⟨e₂, he₂, h₂⟩ := Metric.continuousAt_iff.1 hfm c hc0
  refine ⟨min e₁ e₂ / 2, by positivity, fun y y' hy hy' => ?_⟩
  have hmin : 0 < min e₁ e₂ := lt_min he₁ he₂
  have k₁ := h₁ (hy'.trans_lt (by linarith [min_le_left e₁ e₂]))
  have k₂ := h₂ (hy.trans_lt (by linarith [min_le_right e₁ e₂]))
  rw [Real.dist_eq] at k₁ k₂
  obtain ⟨p₁, p₂⟩ := abs_le.1 hp
  obtain ⟨m₁, m₂⟩ := abs_le.1 hm
  obtain ⟨a₁, a₂⟩ := abs_le.1 k₁.le
  obtain ⟨b₁, b₂⟩ := abs_le.1 k₂.le
  have hb : |f y' - f y - δ * v| ≤ 3 * |v| * δ / 8 := abs_le.2
    ⟨by linarith, by linarith⟩
  have h3 : |v * (f y' - f y - δ * v)| ≤ |v| * (3 * |v| * δ / 8) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hb hv2.le
  have := (abs_le.1 h3).1
  nlinarith [sq_abs v, mul_pos (mul_pos hv2 hv2) hδ0]

end FarFloer.Signs
