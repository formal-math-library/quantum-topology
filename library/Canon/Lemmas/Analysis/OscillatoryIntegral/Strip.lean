/-
Holomorphic functions on a strip as Schwartz functions.
-/
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Holomorphic functions on a strip

A function that is holomorphic on a strip about the real axis and decays there like all powers of
the real part is a Schwartz function on the real axis, by Cauchy's estimates.

## Main results

* `OscillatoryIntegral.exists_schwartzMap_eq`
-/

open Complex Metric
open scoped SchwartzMap ContDiff

namespace OscillatoryIntegral

/-- The derivative of a function that decays on a strip decays on a smaller one. -/
theorem exists_norm_deriv_le {f : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ z : ℂ, |z.im| < δ → DifferentiableAt ℂ f z) {r : ℕ} {C : ℝ}
    (hC : ∀ z : ℂ, |z.im| < δ → (1 + |z.re|) ^ r * ‖f z‖ ≤ C) {z : ℂ} (hz : |z.im| < δ / 2) :
    (1 + |z.re|) ^ r * ‖deriv f z‖ ≤ (1 + δ) ^ r * C / (δ / 2) := by
  have him : ∀ w ∈ closedBall z (δ / 2), |w.im| < δ ∧ 1 + |z.re| ≤ (1 + δ) * (1 + |w.re|) := by
    intro w hw
    have hw' : ‖w - z‖ ≤ δ / 2 := by simpa [dist_eq] using hw
    have h1 : |w.im - z.im| ≤ δ / 2 := (sub_im w z ▸ abs_im_le_norm (w - z)).trans hw'
    have h2 : |w.re - z.re| ≤ δ / 2 := (sub_re w z ▸ abs_re_le_norm (w - z)).trans hw'
    refine ⟨by linarith [abs_sub_abs_le_abs_sub w.im z.im], ?_⟩
    have h3 := abs_sub_abs_le_abs_sub z.re w.re
    rw [abs_sub_comm] at h3
    nlinarith [abs_nonneg w.re]
  have hd : DiffContOnCl ℂ f (ball z (δ / 2)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball z (by positivity)]
    exact fun w hw => (hf w (him w hw).1).differentiableWithinAt
  rw [← le_div_iff₀' (by positivity)]
  refine (norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hd
    (C := (1 + δ) ^ r * C / (1 + |z.re|) ^ r) fun w hw => ?_).trans_eq (by ring)
  obtain ⟨h1, h2⟩ := him w (sphere_subset_closedBall hw)
  rw [le_div_iff₀' (by positivity)]
  calc _ ≤ ((1 + δ) * (1 + |w.re|)) ^ r * ‖f w‖ := by gcongr
    _ = (1 + δ) ^ r * ((1 + |w.re|) ^ r * ‖f w‖) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hC w h1) (by positivity)

/-- The real derivatives of a function that decays on a strip decay. -/
theorem contDiff_and_exists_bound (n : ℕ) : ∀ {f : ℂ → ℂ} {δ : ℝ}, 0 < δ →
    (∀ z : ℂ, |z.im| < δ → DifferentiableAt ℂ f z) →
    (∀ r : ℕ, ∃ C : ℝ, ∀ z : ℂ, |z.im| < δ → (1 + |z.re|) ^ r * ‖f z‖ ≤ C) →
    ContDiff ℝ n (fun u : ℝ => f u) ∧ ∀ r : ℕ, ∃ C : ℝ, ∀ u : ℝ,
      (1 + |u|) ^ r * ‖iteratedDeriv n (fun u : ℝ => f u) u‖ ≤ C := by
  induction n with
  | zero =>
    intro f δ hδ hf hb
    refine ⟨?_, fun r => (hb r).imp fun C hC u => by simpa using hC u (by simpa using hδ)⟩
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun u =>
      (hf u (by simpa using hδ)).continuousAt.comp continuous_ofReal.continuousAt)
  | succ n ih =>
    intro f δ hδ hf hb
    have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => f u) (deriv f u) u := fun u =>
      (hf u (by simpa using hδ)).hasDerivAt.comp_ofReal
    have ho : IsOpen {z : ℂ | |z.im| < δ} :=
      isOpen_lt continuous_im.abs continuous_const
    obtain ⟨h1, h2⟩ := ih (f := deriv f) (half_pos hδ) (fun z hz =>
      (DifferentiableOn.deriv (fun w hw => (hf w hw).differentiableWithinAt) ho).differentiableAt
        (ho.mem_nhds (show |z.im| < δ by linarith)))
      fun r => (hb r).imp' _ fun C hC z hz => exists_norm_deriv_le hδ hf hC hz
    have he : deriv (fun u : ℝ => f u) = fun u : ℝ => deriv f u := funext fun u => (hd u).deriv
    refine ⟨?_, fun r => (h2 r).imp fun C hC u => ?_⟩
    · rw [Nat.cast_succ, contDiff_succ_iff_deriv, he]
      exact ⟨fun u => (hd u).differentiableAt, by simp, h1⟩
    · rw [iteratedDeriv_succ', he]
      exact hC u

/-- **Functions that decay on a strip are Schwartz functions on the real axis.** -/
theorem exists_schwartzMap_eq {f : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ z : ℂ, |z.im| < δ → DifferentiableAt ℂ f z)
    (hb : ∀ r : ℕ, ∃ C : ℝ, ∀ z : ℂ, |z.im| < δ → (1 + |z.re|) ^ r * ‖f z‖ ≤ C) :
    ∃ φ : 𝓢(ℝ, ℂ), ∀ u : ℝ, φ u = f u := by
  refine ⟨⟨fun u => f u, contDiff_infty.2 fun n => (contDiff_and_exists_bound n hδ hf hb).1,
    fun r n => ?_⟩, fun u => rfl⟩
  obtain ⟨C, hC⟩ := (contDiff_and_exists_bound n hδ hf hb).2 r
  refine ⟨C, fun u => le_trans ?_ (hC u)⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  gcongr
  linarith

end OscillatoryIntegral
