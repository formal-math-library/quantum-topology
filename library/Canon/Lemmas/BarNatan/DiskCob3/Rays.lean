/-
The rays through finitely many points of the unit circle.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Basic
import Canon.Lemmas.TopManifold.RegularZero

/-!
# The rays through finitely many points of the circle

## Main results

* `BarNatan.mem_rays_iff`: the points of the rays.
* `BarNatan.exists_linear_rays`: near a point other than the origin they are a line.
* `BarNatan.isClosed_rays`, `BarNatan.hasFlatChartAt_rays`: the rays through finitely many points
  are closed, and locally flat off the origin.
-/

open Set Metric Topology
open TopManifold (HasFlatChartAt)

namespace BarNatan

variable {B : Set ℂ}

theorem mem_rays_iff {z : ℂ} (hz : z ≠ 0) : z ∈ rays B ↔ z / ‖z‖ ∈ B := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  constructor
  · rintro ⟨b, hb, h⟩
    rwa [(div_eq_iff hn).2 (h.trans (mul_comm _ _))]
  · exact fun h => ⟨_, h, (mul_div_cancel₀ z hn).symm⟩

theorem isClosed_rays (hB : B.Finite) : IsClosed (rays B) := by
  have : rays B = ⋃ b ∈ B, {z : ℂ | z = ‖z‖ * b} := by
    ext z
    simp [rays]
  rw [this]
  exact hB.isClosed_biUnion fun b _ => isClosed_eq continuous_id (by fun_prop)

/-- Near a point other than the origin the rays through finitely many points of the circle are the
zeros of a linear form. -/
theorem exists_linear_rays (hB : B.Finite) (hB1 : ∀ b ∈ B, ‖b‖ = 1) {z : ℂ} (hz : z ∈ rays B)
    (hz0 : z ≠ 0) : ∃ L : ℂ →L[ℝ] ℝ, L ≠ 0 ∧ ∀ᶠ w in 𝓝 z, w ∈ rays B ↔ L w = 0 := by
  obtain ⟨b, hb, hzb⟩ := id hz
  have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (by rw [hB1 b hb]; exact one_ne_zero)
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hdiv : ∀ w : ℂ, ‖w / b‖ = ‖w‖ := fun w => by rw [norm_div, hB1 b hb, div_one]
  have hzd : z / b = ‖z‖ := by rw [div_eq_iff hb0]; exact hzb
  let L : ℂ →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ b⁻¹)
  have hL : ∀ w, L w = (w / b).im := fun w => by
    rw [div_eq_inv_mul]
    rfl
  refine ⟨L, fun h => ?_, ?_⟩
  · have := congr($h (b * Complex.I))
    rw [hL, mul_div_cancel_left₀ _ hb0] at this
    simp at this
  have hclosed : IsClosed (rays (B \ {b})) := isClosed_rays (hB.subset sdiff_subset)
  have hzr : z ∉ rays (B \ {b}) := fun h => by
    obtain ⟨c, hc, h⟩ := h
    exact hc.2 (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hn.ne') (h.symm.trans hzb))
  have hre : ∀ᶠ w in 𝓝 z, 0 < (w / b).re :=
    (by fun_prop : Continuous fun w : ℂ => (w / b).re).continuousAt.eventually
      (lt_mem_nhds (by simpa [hzd] using hz0))
  filter_upwards [hclosed.isOpen_compl.mem_nhds hzr, hre] with w hw hw'
  rw [hL]
  constructor
  · rintro ⟨c, hc, h⟩
    obtain rfl : c = b := by_contra fun hcb => hw ⟨c, ⟨hc, hcb⟩, h⟩
    rw [(div_eq_iff hb0).2 h, Complex.ofReal_im]
  · intro h
    refine ⟨b, hb, (div_eq_iff hb0).1 ?_⟩
    have h1 : w / b = (w / b).re := Complex.ext rfl (by simpa using h)
    have h2 := congrArg norm h1
    rw [hdiv, Complex.norm_real, Real.norm_of_nonneg hw'.le] at h2
    rw [h1, h2]

/-- The rays through finitely many points of the circle are locally flat off the origin. -/
theorem hasFlatChartAt_rays (hB : B.Finite) (hB1 : ∀ b ∈ B, ‖b‖ = 1) {z : ℂ} (hz : z ∈ rays B)
    (hz0 : z ≠ 0) : HasFlatChartAt 2 1 (rays B) z := by
  obtain ⟨L, hL, h⟩ := exists_linear_rays hB hB1 hz hz0
  exact TopManifold.hasFlatChartAt_of_fderiv_ne_zero (f := L) Complex.finrank_real_complex
    L.contDiff.contDiffAt (by rwa [L.fderiv]) h

end BarNatan
