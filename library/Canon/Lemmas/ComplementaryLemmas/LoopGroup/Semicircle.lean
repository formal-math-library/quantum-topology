/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The ends of a semicircle

The end points of the lower semicircle are limits of its other points.  So a continuous loop that is
constant on the open lower semicircle is constant on the closed one.

## Main result

* `ComplementaryLemmas.eq_of_im_nonpos`
-/

open Filter Topology

namespace ComplementaryLemmas

/-- The closed lower semicircle lies in the closure of the open one. -/
theorem mem_closure_of_im_nonpos {z : Circle} (hz : (z : ℂ).im ≤ 0) :
    z ∈ closure {w : Circle | (w : ℂ).im < 0} := by
  rcases hz.lt_or_eq with h | h
  · exact subset_closure h
  have hre : (z : ℂ).re * (z : ℂ).re = 1 := by
    have := Circle.normSq_coe z
    rwa [Complex.normSq_apply, h, mul_zero, add_zero] at this
  have hc : Continuous fun t : ℝ => z * Circle.exp (-(z : ℂ).re * t) := by fun_prop
  have h0 : Tendsto (fun t : ℝ => z * Circle.exp (-(z : ℂ).re * t)) (𝓝[>] 0) (𝓝 z) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h0 ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
  have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  rw [Circle.coe_mul, Circle.coe_exp, Complex.mul_im, h, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]
  rcases mul_self_eq_one_iff.1 hre with h1 | h1
  · rw [h1, neg_one_mul, Real.sin_neg]
    linarith
  · rw [h1, neg_neg, one_mul]
    linarith

/-- A continuous map that is constant on the open lower semicircle is constant on the closed one. -/
theorem eq_of_im_nonpos {Y : Type*} [TopologicalSpace Y] [T1Space Y] {f : Circle → Y}
    (hf : Continuous f) {y : Y} (h : ∀ z : Circle, (z : ℂ).im < 0 → f z = y) {z : Circle}
    (hz : (z : ℂ).im ≤ 0) : f z = y :=
  closure_minimal (t := f ⁻¹' {y}) h (isClosed_singleton.preimage hf) (mem_closure_of_im_nonpos hz)

end ComplementaryLemmas
