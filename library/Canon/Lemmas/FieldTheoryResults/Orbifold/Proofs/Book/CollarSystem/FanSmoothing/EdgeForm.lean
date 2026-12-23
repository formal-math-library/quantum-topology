/-
Coordinates along an edge that are linear near both of its ends.
-/
import Canon.Lemmas.Port.Topology.Plane.Smoothing.RegularPoint
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Coordinates along an edge

The point at the place `u` of an edge and at the height `h` above it goes to the point with
abscissa `u + h * k u` and ordinate `c * h`.  A profile `k` that is constant near both ends makes
these coordinates linear there, and they are regular as long as `1 + h * k' u` is positive.

## Main definitions

* `FieldTheoryResults.Orbifold.edgeForm k c`: the coordinates along an edge with the profile `k`.

## Main results

* `FieldTheoryResults.Orbifold.isRegularAt_edgeForm`: where they are regular.
* `FieldTheoryResults.Orbifold.exists_edgeProfile`: a profile with given values near both ends.
* `FieldTheoryResults.Orbifold.edgeForm_injective_on_strip`: they are injective on a thin strip.
-/

open Set Complex
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The point with abscissa `u + h * k u` and ordinate `c * h`. -/
def edgeForm (k : ℝ → ℝ) (c : ℝ) (z : ℝ × ℝ) : ℂ :=
  ((z.1 + z.2 * k z.1 : ℝ) : ℂ) + ((c * z.2 : ℝ) : ℂ) * I

/-- The real part of the coordinates. -/
theorem edgeForm_re (k : ℝ → ℝ) (c : ℝ) (z : ℝ × ℝ) :
    (edgeForm k c z).re = z.1 + z.2 * k z.1 := by
  simp [edgeForm]

/-- The imaginary part of the coordinates. -/
theorem edgeForm_im (k : ℝ → ℝ) (c : ℝ) (z : ℝ × ℝ) : (edgeForm k c z).im = c * z.2 := by
  simp [edgeForm]

/-- The coordinates are smooth with the profile. -/
theorem contDiff_edgeForm {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (c : ℝ) :
    ContDiff ℝ ∞ (edgeForm k c) :=
  (Complex.ofRealCLM.contDiff.comp
    (contDiff_fst.add (contDiff_snd.mul (hk.comp contDiff_fst)))).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul contDiff_const)

/-- The coordinates are regular where the abscissa grows along the edge. -/
theorem isRegularAt_edgeForm {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) {c : ℝ} (hc : c ≠ 0) {z : ℝ × ℝ}
    (hd : 1 + z.2 * deriv k z.1 ≠ 0) : Port.IsRegularAt (edgeForm k c) z := by
  have hk' : HasFDerivAt (fun w : ℝ × ℝ => k w.1)
      (deriv k z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    ((hk.differentiable (by simp)) z.1).hasDerivAt.comp_hasFDerivAt z hasFDerivAt_fst
  have h1 : HasFDerivAt (fun w : ℝ × ℝ => w.1 + w.2 * k w.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + (z.2 • (deriv k z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        k z.1 • ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    hasFDerivAt_fst.add (hasFDerivAt_snd.mul hk')
  have h := (Complex.ofRealCLM.hasFDerivAt.comp z h1).add
    ((Complex.ofRealCLM.hasFDerivAt.comp z
      (hasFDerivAt_snd.const_mul c (x := z))).mul_const I)
  refine Port.IsRegularAt.of_injective ?_ (contDiff_edgeForm hk c).contDiffAt ?_
  · rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]
  · rw [show fderiv ℝ (edgeForm k c) z = _ from h.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hre := congrArg Complex.re hv
    have him := congrArg Complex.im hv
    simp at hre him
    have h2 : v.2 = 0 := by
      rcases him with him | him
      · exact absurd him hc
      · exact him
    rw [h2] at hre
    have h3 : v.1 * (1 + z.2 * deriv k z.1) = 0 := by linear_combination hre
    exact Prod.ext ((mul_eq_zero.1 h3).resolve_right hd) h2

/-- A profile with given values near the two ends, and a height below which the abscissa grows. -/
theorem exists_edgeProfile (c₁ c₂ : ℝ) :
    ∃ (k : ℝ → ℝ) (δ : ℝ), ContDiff ℝ ∞ k ∧ (∀ u ≤ 1 / 4, k u = c₁) ∧
      (∀ u, 3 / 4 ≤ u → k u = c₂) ∧ 0 < δ ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ h ∈ Icc 0 δ, 0 < 1 + h * deriv k u := by
  let k : ℝ → ℝ := fun u => c₁ + (c₂ - c₁) * Real.smoothTransition (2 * u - 1 / 2)
  have hk : ContDiff ℝ ∞ k :=
    contDiff_const.add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hk.continuous_deriv (by simp)).continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨k, 1 / (|M| + 1), hk, fun u hu => ?_, fun u hu => ?_, by positivity, fun u hu h hh => ?_⟩
  · show c₁ + _ = c₁
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]
  · show c₁ + _ = c₂
    rw [Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  · have hd : |deriv k u| ≤ |M| := (Real.norm_eq_abs _ ▸ hM u hu).trans (le_abs_self M)
    have : h * |deriv k u| < 1 := by
      refine (mul_le_mul hh.2 hd (abs_nonneg _) (by positivity)).trans_lt ?_
      rw [one_div, inv_mul_lt_iff₀ (by positivity)]
      linarith
    nlinarith [abs_le.1 (le_refl |deriv k u|), mul_le_mul_of_nonneg_left
      (abs_le.1 (le_refl |deriv k u|)).1 hh.1]

/-- On a thin strip the coordinates determine the place, and the height with the sign. -/
theorem edgeForm_injective_on_strip {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) {δ : ℝ}
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ h ∈ Icc 0 δ, 0 < 1 + h * deriv k u) {c c' : ℝ} (hc : c ≠ 0)
    (hcc : c' = c ∨ c' = -c) {z z' : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 δ)
    (hz' : z' ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 δ) (h : edgeForm k c z = edgeForm k c' z') :
    z = z' ∧ (c' = c ∨ z.2 = 0) := by
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  rw [edgeForm_im, edgeForm_im] at him
  rw [edgeForm_re, edgeForm_re] at hre
  obtain ⟨h2, hsign⟩ : z.2 = z'.2 ∧ (c' = c ∨ z.2 = 0) := by
    rcases hcc with rfl | rfl
    · exact ⟨mul_left_cancel₀ hc him, .inl rfl⟩
    · have : z.2 + z'.2 = 0 := mul_left_cancel₀ hc (by linear_combination him)
      exact ⟨by linarith [hz.2.1, hz'.2.1], .inr (by linarith [hz.2.1, hz'.2.1])⟩
  rw [← h2] at hre
  have hmono : StrictMonoOn (fun u => u + z.2 * k u) (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (continuous_id.add (continuous_const.mul hk.continuous)).continuousOn fun u hu => ?_
    rw [interior_Icc] at hu
    have := ((hasDerivAt_id u).add
      (((hk.differentiable (by simp)) u).hasDerivAt.const_mul z.2)).deriv
    rw [show (fun u => u + z.2 * k u) = (id + fun y => z.2 * k y) from rfl, this]
    exact hd u ⟨hu.1.le, hu.2.le⟩ z.2 hz.2
  exact ⟨Prod.ext (hmono.injOn hz.1 hz'.1 hre) h2, hsign⟩

end FieldTheoryResults.Orbifold
