/-
Differences of preimages under two maps with matching derivatives.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Images of cones

Let `φ` and `φ'` be continuously differentiable within convex sets, and let the derivative of `φ'`
be injective.  If the derivatives agree on vectors `e` and `e'`, then points with the same images
under `φ` and `φ'` correspond to each other in such a way that thin cones about `e` go to thin cones
about `e'`.

## Main results

* `Convex.exists_norm_sub_fderivWithin_le`: a map that is continuously differentiable within a
  convex set is strictly differentiable within it.
* `Convex.exists_cone`: thin cones go to thin cones.
-/

open Set Filter Topology

namespace Convex

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} {φ' : E' → F} {S : Set E}
  {S' : Set E'} {p : E} {q : E'}

/-- A map that is continuously differentiable within a convex set at a point is strictly
differentiable within it. -/
theorem exists_norm_sub_fderivWithin_le (hS : Convex ℝ S) (hu : UniqueDiffOn ℝ S) (hp : p ∈ S)
    (hφ : ContDiffWithinAt ℝ 1 φ S p) {c : ℝ} (hc : 0 < c) :
    ∃ r > 0, ∀ u ∈ S ∩ Metric.ball p r, ∀ v ∈ S ∩ Metric.ball p r,
      ‖φ u - φ v - fderivWithin ℝ φ S p (u - v)‖ ≤ c * ‖u - v‖ := by
  have h₁ : ∀ᶠ y in 𝓝[S] p, DifferentiableWithinAt ℝ φ S y := by
    have h := hφ.eventually (by simp)
    rw [insert_eq_of_mem hp] at h
    exact h.mono fun y hy => hy.differentiableWithinAt (by norm_num)
  have h₂ : ContinuousWithinAt (fderivWithin ℝ φ S) S p :=
    (hφ.fderivWithin_right hu (m := 0) (by norm_num) hp).continuousWithinAt
  obtain ⟨r, hr, H⟩ :=
    Metric.mem_nhdsWithin_iff.1 (h₁.and (h₂.eventually (Metric.ball_mem_nhds _ hc)))
  refine ⟨r, hr, fun u hu v hv => ?_⟩
  exact (hS.inter (convex_ball p r)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f' := fderivWithin ℝ φ S)
    (fun y hy => ((H ⟨hy.2, hy.1⟩).1.hasFDerivWithinAt).mono inter_subset_left)
    (fun y hy => (mem_ball_iff_norm.1 (H ⟨hy.2, hy.1⟩).2).le) hv hu

/-- **Images of cones.**  Let the derivatives of `φ` and `φ'` agree on `e` and `e'`.  If
`φ x = φ' x'` and `φ y = φ' y'` close to the points, and `x - y` is in a thin cone about `e`, then
`x' - y'` is in a thin cone about `e'`. -/
theorem exists_cone [FiniteDimensional ℝ E'] (hS : Convex ℝ S) (hu : UniqueDiffOn ℝ S) (hp : p ∈ S)
    (hφ : ContDiffWithinAt ℝ 1 φ S p) (hS' : Convex ℝ S') (hu' : UniqueDiffOn ℝ S') (hq : q ∈ S')
    (hφ' : ContDiffWithinAt ℝ 1 φ' S' q) (hi : Function.Injective (fderivWithin ℝ φ' S' q))
    {e : E} {e' : E'} (he : fderivWithin ℝ φ S p e = fderivWithin ℝ φ' S' q e')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ x ∈ S ∩ Metric.ball p η, ∀ y ∈ S ∩ Metric.ball p η, ∀ x' ∈ S' ∩ Metric.ball q η,
      ∀ y' ∈ S' ∩ Metric.ball q η, φ x = φ' x' → φ y = φ' y' → ∀ z ≥ 0,
        ‖x - y - z • e‖ ≤ η * z → ‖x' - y' - z • e'‖ ≤ ε * z := by
  set A := fderivWithin ℝ φ S p
  set A' := fderivWithin ℝ φ' S' q
  obtain ⟨m, hm, H⟩ : ∃ m > 0, ∀ v, m * ‖v‖ ≤ ‖A' v‖ := by
    obtain ⟨K, hK, h⟩ := A'.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hi)
    have hK' : (0 : ℝ) < K := hK
    refine ⟨(K : ℝ)⁻¹, by positivity, fun v => ?_⟩
    rw [inv_mul_le_iff₀ hK']
    simpa using h.le_mul_dist v 0
  set K := 1 + ‖e‖ + ‖e'‖
  have hK : 0 < K := by positivity
  set c := min (m / 2) (ε * m / (4 * K))
  have hc : 0 < c := by positivity
  obtain ⟨r, hr, h₁⟩ := hS.exists_norm_sub_fderivWithin_le hu hp hφ hc
  obtain ⟨r', hr', h₂⟩ := hS'.exists_norm_sub_fderivWithin_le hu' hq hφ' hc
  set η := min (min r r') (min 1 (ε * m / (4 * (‖A‖ + 1))))
  have hη₁ : η ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hη₂ : η ≤ r' := (min_le_left _ _).trans (min_le_right _ _)
  have hη₃ : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hη₄ : η * (‖A‖ + 1) ≤ ε * m / 4 := by
    have : η ≤ ε * m / (4 * (‖A‖ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hη : 0 < η := by positivity
  refine ⟨η, hη, fun x hx y hy x' hx' y' hy' hxx hyy z hz hv => ?_⟩
  have h₃ := h₁ x ⟨hx.1, Metric.ball_subset_ball hη₁ hx.2⟩ y
    ⟨hy.1, Metric.ball_subset_ball hη₁ hy.2⟩
  have h₄ := h₂ x' ⟨hx'.1, Metric.ball_subset_ball hη₂ hx'.2⟩ y'
    ⟨hy'.1, Metric.ball_subset_ball hη₂ hy'.2⟩
  rw [hxx, hyy] at h₃
  have h₅ := H (x' - y' - z • e')
  have e₁ : A' (x' - y' - z • e') =
      (φ' x' - φ' y' - A (x - y)) + A (x - y - z • e) - (φ' x' - φ' y' - A' (x' - y')) := by
    simp only [map_sub, map_smul, he]
    abel
  have h₆ : ‖A' (x' - y' - z • e')‖ ≤ c * ‖x - y‖ + ‖A‖ * (η * z) + c * ‖x' - y'‖ := by
    rw [e₁]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₃ ?_)) h₄)
    exact (A.le_opNorm _).trans (by gcongr)
  have h₇ : ‖x - y‖ ≤ η * z + z * ‖e‖ := by
    have := norm_add_le (x - y - z • e) (z • e)
    rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg hz] at this
    linarith
  have h₈ : ‖x' - y'‖ ≤ ‖x' - y' - z • e'‖ + z * ‖e'‖ := by
    have := norm_add_le (x' - y' - z • e') (z • e')
    rwa [sub_add_cancel, norm_smul, Real.norm_of_nonneg hz] at this
  have hc₁ : c ≤ m / 2 := min_le_left _ _
  have hc₂ : c * K ≤ ε * m / 4 := by
    have : c ≤ ε * m / (4 * K) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set Y := ‖x' - y' - z • e'‖
  have hY : 0 ≤ Y := norm_nonneg _
  have h₉ : c * ‖x - y‖ ≤ c * (η * z + z * ‖e‖) := by gcongr
  have h₁₀ : c * ‖x' - y'‖ ≤ c * (Y + z * ‖e'‖) := by gcongr
  have h₁₁ : c * Y ≤ m / 2 * Y := by gcongr
  have h₁₂ : c * (η * z) ≤ c * (1 * z) := by gcongr
  have h₁₃ : c * K * z ≤ ε * m / 4 * z := by gcongr
  have h₁₄ : η * (‖A‖ + 1) * z ≤ ε * m / 4 * z := by gcongr
  have h₁₅ : c * K * z = c * z + c * (z * ‖e‖) + c * (z * ‖e'‖) := by simp only [K]; ring
  have h₁₆ : 0 ≤ η * z := by positivity
  have : m / 2 * Y ≤ m / 2 * (ε * z) := by nlinarith
  exact le_of_mul_le_mul_left this (by positivity)

end Convex
