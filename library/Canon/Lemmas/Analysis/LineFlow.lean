/-
The flow on the line of a field that depends on the time.
-/
import Canon.Lemmas.Analysis.BoundedFlow
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Flows on the line

A smooth function on the plane with compact support is a field on the line that depends on the time.
Its flow consists of increasing maps with positive derivative and rests at the points where the
field vanishes at all times.

## Main results

* `SmoothFlow.exists_lineFlow`: the flow.
-/

open Set Function LipschitzFlow
open scoped NNReal ContDiff Topology

noncomputable section

namespace SmoothFlow

/-- **The flow on the line of a field that depends on the time.** -/
theorem exists_lineFlow {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    ∃ Φ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (fun p : ℝ × ℝ => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ t x, HasDerivAt (fun s => Φ s x) (v (t, Φ t x)) t) ∧ (∀ t x, 0 < deriv (Φ t) x) ∧
      ∀ x, (∀ t, v (t, x) = 0) → ∀ t, Φ t x = x := by
  have hY : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((0 : ℝ), v p) := contDiff_const.prodMk hv
  obtain ⟨K, C, hK, hC⟩ := exists_lipschitzWith_bound (hY.of_le (by simp))
    (hc.mono fun p hp h0 => hp (Prod.ext rfl h0))
  set V : ℝ × ℝ → ℝ × ℝ := fun p => (1, 0) + (0, v p)
  have hVK : LipschitzWith K V := LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [V, dist_add_left] using hK.dist_le_mul x y
  obtain ⟨Θ, hΘ, h0, hd, hadd⟩ := exists_contDiff_flow_of_bounded (contDiff_const.add hY) hVK
    (C := ‖((1 : ℝ), (0 : ℝ))‖₊ + C) fun p => by
      push_cast
      exact (norm_add_le _ _).trans (add_le_add le_rfl (hC p))
  have hfst : ∀ t p, (Θ t p).1 = p.1 + t := fun t p => by
    have h1 : ∀ s, HasDerivAt (fun s => (Θ s p).1 - s) 0 s := fun s =>
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hd s p)).sub
        (hasDerivAt_id s)).congr_deriv (by simp)
    have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
      (fun s => (h1 s).deriv) t 0
    simp only [h0, sub_zero] at h2
    linarith
  have hpair : ∀ t x, Θ t (0, x) = (t, (Θ t (0, x)).2) := fun t x =>
    Prod.ext (by rw [hfst, zero_add]) rfl
  have hΦ : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Θ p.1 (0, p.2)).2 :=
    contDiff_snd.comp (hΘ.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
  refine ⟨fun t x => (Θ t (0, x)).2, hΦ, fun x => congrArg Prod.snd (h0 _), fun t x => ?_,
    fun t x => ?_, fun x hx t => ?_⟩
  · refine ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hd t (0, x))).congr_deriv ?_
    rw [hpair]
    exact zero_add _
  · have h1 : ∀ t, HasDerivAt (fun x => (Θ t (0, x)).2)
        (fderiv ℝ (fun p : ℝ × ℝ => (Θ p.1 (0, p.2)).2) (t, x) (0, 1)) x := fun t =>
      HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (t, x)) x
        (hΦ.differentiable (by simp) _).hasFDerivAt
          ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
    have h2 : Continuous fun t : ℝ => deriv (fun x => (Θ t (0, x)).2) x := by
      simp only [fun t => (h1 t).deriv]
      exact ((hΦ.continuous_fderiv (by simp)).comp
        (continuous_id.prodMk continuous_const)).clm_apply continuous_const
    by_contra! h3
    obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge h2 ⟨t, h3⟩ ⟨0, by
      simp only [h0]
      rw [deriv_id'']
      exact zero_le_one⟩
    -- the flow has an inverse
    have h4 : DifferentiableAt ℝ (fun y => (Θ (-s) (s, y)).2) (Θ s (0, x)).2 :=
      (contDiff_snd.comp (hΘ.comp (contDiff_const.prodMk
        (contDiff_const.prodMk contDiff_id)))).differentiable (by simp) _
    have h5 := h4.hasDerivAt.comp x (h1 s).differentiableAt.hasDerivAt
    have h6 : (fun y => (Θ (-s) (s, y)).2) ∘ (fun x => (Θ s (0, x)).2) = id := funext fun y => by
      rw [comp_apply, ← hpair, ← hadd, neg_add_cancel, h0]
      rfl
    rw [h6, show deriv (fun x => (Θ s (0, x)).2) x = 0 from hs, mul_zero] at h5
    exact one_ne_zero ((hasDerivAt_id x).unique h5)
  · have h1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (s, x)) (V (s, x)) s := fun s =>
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s x)).congr_deriv (by simp [V, hx])
    have h2 := IsSol.eq_of_eq (v := fun _ => V) (fun _ => hVK) h1 (g := fun s => Θ s (0, x))
      (fun s => hd s (0, x)) (s := 0) (h0 _).symm
    exact congrArg Prod.snd (congrFun h2 t).symm

end SmoothFlow
