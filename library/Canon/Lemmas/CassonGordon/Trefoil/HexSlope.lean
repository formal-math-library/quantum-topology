/-
Smoothness and closed bands of the slope.
-/
import Canon.Lemmas.CassonGordon.Trefoil.Sections
import Canon.Lemmas.Manifold.CutSurgeryUnique
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-!
# Smoothness and closed bands of the slope

The slope is smooth where it is not zero, and the points at which its modulus lies between two
positive bounds form a closed set.

## Main results

* `Knot.CassonGordon.Hex.contMDiffAt_slope`, `Knot.CassonGordon.Hex.contMDiffAt_classOf`.
* `Knot.CassonGordon.Hex.isClosed_slope_band`.
-/

open Set Filter Topology Complex Function Metric
open scoped Real PeriodPair Manifold ContDiff
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj)

noncomputable section

namespace Knot.CassonGordon.Hex

/-- A function of the torus read by an analytic function of the plane is smooth. -/
theorem contMDiffAt_of_analytic {f : FlatTorus 2 → ℂ} {F : ℂ → ℂ}
    (hf : ∀ x, f (proj x) = F (toComplex x)) {x : Plane} (hF : AnalyticAt ℂ F (toComplex x)) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ f (proj x) :=
  Manifold.contMDiffAt_of_eventually_comp_eq
    (Manifold.FlatTorus.isLocalDiffeomorph_proj ∞ x)
    (((hF.contDiffAt (n := ∞)).restrict_scalars ℝ).comp x
      toComplex.contDiff.contDiffAt).contMDiffAt
    (Eventually.of_forall hf)

/-- **The slope is smooth where it is not zero.** -/
theorem contMDiffAt_slope {p : FlatTorus 2} (hp : slope p ≠ 0) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ slope p := by
  obtain ⟨x, rfl⟩ := Manifold.FlatTorus.proj_surjective p
  exact contMDiffAt_of_analytic slope_proj
    (analyticAt_ratio (.inr (by simpa using (slope_ne_zero_iff.1 hp).2.2)))

/-- A holomorphic function composed with the class map is smooth. -/
theorem contMDiffAt_classOf {φ : ℂ → ℂ} {z : ℂ} (hφ : AnalyticAt ℂ φ z) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun w => classOf (φ w)) z :=
  (Manifold.FlatTorus.contMDiff_proj ∞ _).comp z
    (toComplex.symm.contDiff.contDiffAt.comp z
      ((hφ.contDiffAt (n := ∞)).restrict_scalars ℝ)).contMDiffAt

/-- **The bands of values of the slope are closed.** -/
theorem isClosed_slope_band {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IsClosed {p : FlatTorus 2 | a ≤ ‖slope p‖ ∧ ‖slope p‖ ≤ b} := by
  refine isClosed_of_closure_subset fun p hp => ?_
  set S := {p : FlatTorus 2 | a ≤ ‖slope p‖ ∧ ‖slope p‖ ≤ b}
  -- near a zero the slope is small
  have hzero : ∀ j, fixedPoint j ∉ closure S := fun j hc => by
    have hd : fixedLift j ∈ hexLattice ∨ periods.derivWeierstrassP (fixedLift j) ≠ 0 := by
      simpa [sections.φ_zero] using sections.φ_mem j 0 (mem_ball_self sections.r_pos)
    have h0 : ratio (fixedLift j) = 0 := by
      simpa [sections.φ_zero] using sections.ratio_φ j 0 (mem_ball_self sections.r_pos)
    have hc' : ContinuousAt slope (fixedPoint j) := by
      have := (contMDiffAt_of_analytic slope_proj (x := toComplex.symm (fixedLift j))
        (analyticAt_ratio (by simpa using hd))).continuousAt
      exact this
    obtain ⟨x, hx1, hx2⟩ := mem_closure_iff_nhds.1 hc _ (hc'.norm.eventually (gt_mem_nhds
      (show ‖slope (fixedPoint j)‖ < a by
        rw [show fixedPoint j = classOf (fixedLift j) from rfl, slope_classOf, h0, norm_zero]
        exact ha)))
    exact hx2.1.not_gt hx1
  -- near a pole the reciprocal is small
  have hpole : ∀ q, q ≠ 0 → wpd q = 0 → q ∉ closure S := fun q hq hd hc => by
    have hp : wp q ≠ 0 := fun h => g₃_ne_zero (by
      have := wpd_sq hq
      rw [hd, h] at this
      simpa using this.symm)
    have hm : (0 : ℝ) < max b a := lt_max_of_lt_right ha
    obtain ⟨x, hx1, hx2⟩ := mem_closure_iff_nhds.1 hc _
      (((continuousAt_wp hq).2.div (continuousAt_wp hq).1 hp).norm.eventually (gt_mem_nhds
        (show ‖wpd q / wp q‖ < (max b a)⁻¹ by rw [hd, zero_div, norm_zero]; positivity)))
    have hx : wpd x / wp x = (slope x)⁻¹ := (inv_div _ _).symm
    rw [mem_ofPred_eq, Pi.div_apply, hx, norm_inv, inv_lt_inv₀ (ha.trans_le hx2.1) hm] at hx1
    exact hx1.not_ge (hx2.2.trans (le_max_left _ _))
  have hne : slope p ≠ 0 := by
    by_cases h0 : p = 0
    · exact absurd hp (by simpa [fixedPoint_eq, h0] using hzero 0)
    refine slope_ne_zero_iff.2 ⟨h0, fun h => ?_, fun h => hpole p h0 h hp⟩
    rcases (wp_eq_zero_iff h0).1 h with h' | h'
    · exact absurd hp (by simpa [fixedPoint_eq, h'] using hzero 1)
    · exact absurd hp (by simpa [fixedPoint_eq, h'] using hzero 2)
  have hs := (contMDiffAt_slope hne).continuousAt.norm
  constructor
  · refine le_of_not_gt fun hlt => ?_
    obtain ⟨x, hx1, hx2⟩ := mem_closure_iff_nhds.1 hp _ (hs.eventually (gt_mem_nhds hlt))
    exact hx2.1.not_gt hx1
  · refine le_of_not_gt fun hlt => ?_
    obtain ⟨x, hx1, hx2⟩ := mem_closure_iff_nhds.1 hp _ (hs.eventually (lt_mem_nhds hlt))
    exact hx2.2.not_gt hx1

end Knot.CassonGordon.Hex

end
