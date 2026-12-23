/-
Limits of smooth functions of a real variable with bounded derivatives.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Limits of functions with bounded derivatives

Smooth functions of a real variable whose derivatives of every order are bounded, uniformly in the
sequence, and which converge point by point have a smooth limit with the same bounds.

* `InstantonFloer.contDiff_of_tendsto`: the limit.
* `InstantonFloer.hasDerivAt_of_tendsto`: its derivative is the limit of the derivatives.
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace InstantonFloer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The error of the tangent of a function with bounded second derivative. -/
theorem norm_sub_tangent_le {f : ℝ → E} {C : ℝ} (hf : ContDiff ℝ 2 f)
    (hC : ∀ s, ‖iteratedDeriv 2 f s‖ ≤ C) (t s : ℝ) :
    ‖f s - f t - (s - t) • deriv f t‖ ≤ C * |s - t| * |s - t| := by
  have h1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) f from
    by simpa [one_add_one_eq_two] using hf)).2.2
  have hd : Differentiable ℝ (deriv f) := h1.differentiable (by simp)
  have hf1 : Differentiable ℝ f := hf.differentiable (by simp)
  have h2 : ∀ r, ‖deriv f r - deriv f t‖ ≤ C * |r - t| := fun r =>
    Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (fun r _ => hd r) (fun r _ => by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hC r) convex_univ (mem_univ _)
        (mem_univ _)
  have h3 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Metric.closedBall t |s - t|) (x := t) (y := s)
    (f := fun r => f r - (r - t) • deriv f t) (C := C * |s - t|)
    (f' := fun r => deriv f r - deriv f t)
    (fun r _ => by
      simpa using ((hf1 r).hasDerivAt.fun_sub
        (((hasDerivAt_id r).sub_const t).smul_const (deriv f t))).hasDerivWithinAt)
    (fun r hr => (h2 r).trans (mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hr)
      ((norm_nonneg _).trans (hC 0)))) (convex_closedBall _ _) (by simp)
    (by simp [Real.dist_eq])
  simpa [sub_right_comm] using h3

/-- If functions with bounded second derivatives converge, so do the derivatives, and the limit is
differentiable. -/
theorem hasDerivAt_of_tendsto [CompleteSpace E] {f : ℕ → ℝ → E} {g : ℝ → E} {C : ℝ}
    (hf : ∀ n, ContDiff ℝ 2 (f n)) (hC : ∀ n s, ‖iteratedDeriv 2 (f n) s‖ ≤ C)
    (hg : ∀ s, Tendsto (fun n => f n s) atTop (𝓝 (g s))) (t : ℝ) :
    ∃ g', HasDerivAt g g' t ∧ Tendsto (fun n => deriv (f n) t) atTop (𝓝 g') := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
  have hcauchy : CauchySeq fun n => deriv (f n) t := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    set δ := ε / (4 * (C + 1)) with hδ
    have hδ0 : 0 < δ := by positivity
    have hCδ : C * δ ≤ ε / 4 := by
      rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 ((hg (t + δ)).sub (hg t)).cauchySeq (δ * (ε / 4))
      (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h := hN n hn
    rw [dist_eq_norm] at h ⊢
    have h1 := norm_sub_tangent_le (hf n) (hC n) t (t + δ)
    have h2 := norm_sub_tangent_le (hf N) (hC N) t (t + δ)
    rw [add_sub_cancel_left, abs_of_pos hδ0] at h1 h2
    have h3 : ‖δ • (deriv (f n) t - deriv (f N) t)‖ ≤ C * δ * δ + C * δ * δ + δ * (ε / 4) := by
      have h4 : δ • (deriv (f n) t - deriv (f N) t) =
          (f N (t + δ) - f N t - δ • deriv (f N) t) - (f n (t + δ) - f n t - δ • deriv (f n) t) +
            (f n (t + δ) - f n t - (f N (t + δ) - f N t)) := by
        rw [smul_sub]
        abel
      rw [h4]
      exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (by linarith)) h.le)
    rw [norm_smul, Real.norm_of_nonneg hδ0.le] at h3
    have h5 : δ * ‖deriv (f n) t - deriv (f N) t‖ ≤ δ * (ε / 4 + ε / 4 + ε / 4) := by nlinarith
    linarith [le_of_mul_le_mul_left h5 hδ0]
  obtain ⟨g', hg'⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨g', hasDerivAt_iff_isLittleO.2 (Asymptotics.IsBigO.trans_isLittleO
    (.of_bound C (.of_forall fun s => ?_)) (Asymptotics.isLittleO_pow_sub_sub t one_lt_two)), hg'⟩
  refine le_of_tendsto (((hg s).sub (hg t)).sub (hg'.const_smul (s - t))).norm
    (.of_forall fun n => (norm_sub_tangent_le (hf n) (hC n) t s).trans_eq ?_)
  simp [mul_assoc, sq]

/-- **Limits of smooth functions with bounded derivatives are smooth**, and the derivatives
converge. -/
theorem contDiff_of_tendsto [CompleteSpace E] {f : ℕ → ℝ → E} {g : ℝ → E} {C : ℕ → ℝ}
    (hf : ∀ n, ContDiff ℝ ∞ (f n)) (hC : ∀ j n s, ‖iteratedDeriv j (f n) s‖ ≤ C j)
    (hg : ∀ s, Tendsto (fun n => f n s) atTop (𝓝 (g s))) :
    ContDiff ℝ ∞ g ∧ ∀ j s, ‖iteratedDeriv j g s‖ ≤ C j := by
  have key : ∀ j s, Tendsto (fun n => iteratedDeriv j (f n) s) atTop (𝓝 (iteratedDeriv j g s)) ∧
      DifferentiableAt ℝ (iteratedDeriv j g) s := by
    have step : ∀ j, (∀ s, Tendsto (fun n => iteratedDeriv j (f n) s) atTop
        (𝓝 (iteratedDeriv j g s))) → ∀ s, ∃ g', HasDerivAt (iteratedDeriv j g) g' s ∧
          Tendsto (fun n => iteratedDeriv (j + 1) (f n) s) atTop (𝓝 g') := fun j h s => by
      simp only [iteratedDeriv_succ]
      refine hasDerivAt_of_tendsto (f := fun n => iteratedDeriv j (f n)) (C := C (j + 2))
        (fun n => ?_) (fun n s => ?_) h s
      · rw [iteratedDeriv_eq_iterate]
        exact (ContDiff.iterate_deriv j (hf n)).of_le (WithTop.coe_le_coe.2 le_top)
      · rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
          add_comm, ← iteratedDeriv_eq_iterate]
        exact hC (j + 2) n s
    intro j
    induction j with
    | zero => exact fun s => ⟨by simpa using hg s, by
        obtain ⟨g', hg', -⟩ := step 0 (by simpa using hg) s
        exact hg'.differentiableAt⟩
    | succ j ih =>
      have h : ∀ s, Tendsto (fun n => iteratedDeriv (j + 1) (f n) s) atTop
          (𝓝 (iteratedDeriv (j + 1) g s)) := fun s => by
        obtain ⟨g', hg', hlim⟩ := step j (fun s => (ih s).1) s
        rwa [iteratedDeriv_succ, hg'.deriv]
      refine fun s => ⟨h s, ?_⟩
      obtain ⟨g', hg', -⟩ := step (j + 1) h s
      exact hg'.differentiableAt
  refine ⟨contDiff_of_differentiable_iteratedDeriv fun j _ s => (key j s).2, fun j s =>
    le_of_tendsto (key j s).1.norm (.of_forall fun n => hC j n s)⟩

end InstantonFloer
