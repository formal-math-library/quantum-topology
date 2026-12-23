/-
Growth of a function away from an axis.
-/
import Canon.Lemmas.Knot.TubeUnique
import Canon.Lemmas.Manifold3.TunnelFilling.Squeeze
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Growth away from an axis

## Main results

* `Checks.Tunnels.eventually_growth`: the length of a map to the plane which vanishes on an axis and
  is regular there grows away from the axis.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.Tunnels

open Manifold3.TunnelFilling

/-- The point of the axis at the height of a given point. -/
theorem thin_one (q : E3) : thin 1 q = q := by
  ext i
  fin_cases i <;> simp [thin]

/-- **Growth away from an axis.**  Let a map to the plane be regular at a point of the axis and
vanish at the points of the axis with height in a given set.  Then its length grows strictly as one
moves away from the axis, near the point and at those heights. -/
theorem eventually_growth {g : E3 → ℂ} {q₀ : E3} (h0 : q₀ 0 = 0) (h1 : q₀ 1 = 0)
    (hg : ContDiffAt ℝ ∞ g q₀) (hgs : Surjective (fderiv ℝ g q₀)) {S : Set ℝ}
    (hS : UniqueDiffWithinAt ℝ S (q₀ 2)) (hS2 : q₀ 2 ∈ S)
    (hax : ∀ᶠ q in 𝓝 q₀, q 2 ∈ S → q 0 = 0 → q 1 = 0 → g q = 0) :
    ∀ᶠ q in 𝓝 q₀, q 2 ∈ S → q 0 ≠ 0 ∨ q 1 ≠ 0 → g q ≠ 0 ∧
      ∃ d > 0, HasDerivAt (fun r : ℝ => ‖g (thin r q)‖ ^ 2) d 1 := by
  set A := fderiv ℝ g q₀
  have hstrict : HasStrictFDerivAt g A q₀ := hg.hasStrictFDerivAt (by simp)
  set ez : E3 := EuclideanSpace.single 2 1
  have hez : A ez = 0 := by
    have hγ : HasDerivAt (fun z : ℝ => z • ez) ez (q₀ 2) := by
      simpa using (hasDerivAt_id (q₀ 2)).smul_const ez
    have hq₀ : q₀ 2 • ez = q₀ := by
      ext i
      fin_cases i <;> simp [ez, h0, h1]
    have h2 : HasDerivAt (fun z : ℝ => g (z • ez)) (A ez) (q₀ 2) := by
      have h3 : HasFDerivAt g A (q₀ 2 • ez) := by rw [hq₀]; exact hstrict.hasFDerivAt
      exact h3.comp_hasDerivAt _ hγ
    have h3 : HasDerivWithinAt (fun z : ℝ => g (z • ez)) 0 S (q₀ 2) := by
      refine (hasDerivWithinAt_const (q₀ 2) S (0 : ℂ)).congr_of_eventuallyEq_of_mem ?_ hS2
      have h5 : Tendsto (fun z : ℝ => z • ez) (𝓝 (q₀ 2)) (𝓝 q₀) := by
        simpa only [ContinuousAt, hq₀] using hγ.continuousAt
      have h4 := h5.eventually hax
      filter_upwards [nhdsWithin_le_nhds h4, self_mem_nhdsWithin] with z hz hzS
      exact hz (by simpa [ez] using hzS) (by simp [ez]) (by simp [ez])
    exact hS.eq_deriv S h2.hasDerivWithinAt h3
  -- the derivative is injective on the plane
  have hker : ∀ u : E3, u 2 = 0 → A u = 0 → u = 0 := fun u hu2 hu => by
    have h2 := (A : E3 →ₗ[ℝ] ℂ).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hgs, finrank_top, Complex.finrank_real_complex,
      finrank_euclideanSpace_fin] at h2
    have h6 : Module.finrank ℝ (LinearMap.ker (A : E3 →ₗ[ℝ] ℂ)) = 1 := by omega
    have h7 : (⟨ez, hez⟩ : LinearMap.ker (A : E3 →ₗ[ℝ] ℂ)) ≠ 0 := fun h => by
      have h8 : ez 2 = 0 := congrArg (fun v : LinearMap.ker (A : E3 →ₗ[ℝ] ℂ) => (v : E3) 2) h
      simp [ez] at h8
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h7).1 h6 ⟨u, hu⟩
    have h3 : c • ez = u := congrArg Subtype.val hc
    have h4 : c = 0 := by simpa [ez, ← h3] using hu2
    rw [← h3, h4, zero_smul]
  obtain ⟨C, hC, hCA⟩ : ∃ C : ℝ, 0 < C ∧ ∀ u : E3, u 2 = 0 → ‖u‖ ≤ C * ‖A u‖ := by
    let B : E3 →ₗ[ℝ] ℂ × ℝ := (A : E3 →ₗ[ℝ] ℂ).prod (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))
    obtain ⟨C, hC, hCB⟩ := B.exists_antilipschitzWith (LinearMap.ker_eq_bot'.2 fun u hu =>
      hker u (congrArg Prod.snd hu) (congrArg Prod.fst hu))
    refine ⟨C, hC, fun u hu => ?_⟩
    have h2 := hCB.le_mul_dist u 0
    rw [map_zero, dist_zero_right, dist_zero_right] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
    have h3 : B u = (A u, 0) := Prod.ext rfl hu
    rw [h3, Prod.norm_mk, norm_zero]
    exact max_le le_rfl (norm_nonneg _)
  have hε : 0 < 1 / (4 * C) := by positivity
  -- the increments from the axis and the derivatives are close to the derivative at the point
  have hfoot : Tendsto (fun q : E3 => (q, q 2 • ez)) (𝓝 q₀) (𝓝 (q₀, q₀)) := by
    have hq₀ : q₀ 2 • ez = q₀ := by
      ext i
      fin_cases i <;> simp [ez, h0, h1]
    have hc : Continuous fun q : E3 => (q, q 2 • ez) := by fun_prop
    exact hc.tendsto' q₀ _ (by rw [hq₀])
  have hg1 := hfoot.eventually (hstrict.isLittleO.def hε)
  have hg2 := ((continuous_snd.tendsto (q₀, q₀)).comp hfoot).eventually hax
  have hg3 : ∀ᶠ q in 𝓝 q₀, ContDiffAt ℝ 1 g q := (hg.of_le (by simp)).eventually (by simp)
  have hg4 : ∀ᶠ q in 𝓝 q₀, ‖fderiv ℝ g q - A‖ < 1 / (4 * C) := by
    have hc : ContinuousAt (fderiv ℝ g) q₀ := (hg.fderiv_right (m := 0) (by simp)).continuousAt
    filter_upwards [hc.eventually (Metric.ball_mem_nhds A hε)] with q hq
    rwa [← dist_eq_norm]
  filter_upwards [hg1, hg2, hg3, hg4] with q hq1 hq2 hq3 hq4 hqS hq0
  set u : E3 := q - q 2 • ez
  have hu2 : u 2 = 0 := by simp [u, ez]
  have hu0 : u 0 = q 0 := by simp [u, ez]
  have hu1 : u 1 = q 1 := by simp [u, ez]
  have hAu : A u ≠ 0 := fun h => by
    have h2 := hker u hu2 h
    rw [← hu0, ← hu1, h2] at hq0
    simp at hq0
  have hε' : 1 / (4 * C) * ‖u‖ ≤ 1 * ‖A u‖ / 4 := by
    have h2 := mul_le_mul_of_nonneg_left (hCA u hu2) hε.le
    refine h2.trans_eq ?_
    field_simp
  have hgq : g (q 2 • ez) = 0 := hq2 (by simpa [ez] using hqS) (by simp [ez]) (by simp [ez])
  rw [hgq, sub_zero] at hq1
  have hpos : 0 < inner ℝ (g q) (fderiv ℝ g q u) := by
    have h2 := Knot.Tube.inner_pos_of_norm_le (a := A u) one_pos one_pos hAu (hq1.trans hε')
      (e₂ := fderiv ℝ g q u - A u) (by
        rw [← sub_apply]
        exact ((fderiv ℝ g q - A).le_of_opNorm_le hq4.le u).trans hε')
    rwa [one_smul, add_sub_cancel, add_sub_cancel] at h2
  refine ⟨fun h => ?_, _, mul_pos two_pos hpos, ?_⟩
  · rw [h, inner_zero_left] at hpos
    exact lt_irrefl _ hpos
  · have h2 : HasDerivAt (fun r : ℝ => thin r q) u 1 := by
      have h3 : (fun r : ℝ => thin r q) = fun r : ℝ => r • u + q 2 • ez := by
        funext r
        ext i
        fin_cases i <;> simp [thin, hu0, hu1, hu2, ez]
      rw [h3]
      simpa using ((hasDerivAt_id (1 : ℝ)).smul_const u).add_const (q 2 • ez)
    have h3 : HasFDerivAt g (fderiv ℝ g q) (thin 1 q) := by
      rw [thin_one]
      exact (hq3.differentiableAt (by simp)).hasFDerivAt
    have h4 : HasDerivAt (fun r : ℝ => g (thin r q)) (fderiv ℝ g q u) 1 := h3.comp_hasDerivAt 1 h2
    have h5 := h4.norm_sq
    rwa [thin_one] at h5

end Checks.Tunnels
