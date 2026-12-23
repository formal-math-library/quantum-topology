/-
Holomorphic coordinates and affine changes of variables in derivative estimates.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Ambient
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Tools for limits of curves

A bounded family of holomorphic functions has bounded real derivatives of all orders on smaller
discs, and convergence of all derivatives is kept by affine changes of the source and of the
target.

## Main results

* `BorderedFloer.CurveBootstrap.hasUniformDerivBounds_holomorphic`: Cauchy's bounds.
* `BorderedFloer.CurveBootstrap.tendsto_derivs_affine`: affine changes of variables.
-/

open Set Metric Filter FloerAnalysis
open scoped ContDiff Topology Pointwise

noncomputable section

namespace BorderedFloer.CurveBootstrap

/-- **Cauchy's bounds.**  Holomorphic functions with a common bound on a larger disc have common
bounds for every real derivative on a smaller one. -/
theorem hasUniformDerivBounds_holomorphic {ι : Type*} {W : ι → ℂ → ℂ} {c : ℂ} {r ρ M : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (hW : ∀ i, DifferentiableOn ℂ (W i) (ball c (r + 2 * ρ)))
    (hM : ∀ i, ∀ z ∈ closedBall c (r + ρ), ‖W i z‖ ≤ M) :
    HasUniformDerivBounds ⊤ W (closedBall c r) := by
  have hu : UniqueDiffOn ℝ (closedBall c r) :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      ⟨c, ball_subset_interior_closedBall (mem_ball_self hr)⟩
  have hat : ∀ i, ∀ z ∈ closedBall c r, ContDiffAt ℂ ∞ (W i) z := fun i z hz =>
    ((hW i).analyticAt (isOpen_ball.mem_nhds
      (closedBall_subset_ball (by linarith) hz))).contDiffAt
  refine ⟨fun i z hz => ((hat i z hz).restrict_scalars ℝ).contDiffWithinAt,
    fun k _ => ⟨k.factorial * M / ρ ^ k, fun i z hz => ?_⟩⟩
  have hk : ContDiffAt ℂ k (W i) z := (hat i z hz).of_le (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hu (hk.restrict_scalars ℝ) hz,
    ← hk.restrictScalars_iteratedFDeriv (𝕜 := ℝ), Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hsub : closedBall z ρ ⊆ closedBall c (r + ρ) :=
    closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hz])
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hρ
    (DifferentiableOn.diffContOnCl ?_) fun y hy => hM i y (hsub (sphere_subset_closedBall hy))
  rw [closure_ball z hρ.ne']
  exact (hW i).mono (hsub.trans (closedBall_subset_ball (by linarith)))

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z]

/-- Adding a constant to a function adds a constant to each of its derivatives. -/
theorem exists_iteratedFDerivWithin_const_add {t : Set Z} (ht : UniqueDiffOn ℝ t) (c : ℂ)
    (k : ℕ) : ∃ C : ContinuousMultilinearMap ℝ (fun _ : Fin k => Z) ℂ, ∀ (g : Z → ℂ),
      ∀ x ∈ t, iteratedFDerivWithin ℝ k (fun y => c + g y) t x =
        C + iteratedFDerivWithin ℝ k g t x := by
  refine ⟨iteratedFDeriv ℝ k (fun _ => c) 0, fun g x hx => ?_⟩
  rcases k with _ | k
  · ext m
    simp
  · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, zero_add,
      iteratedFDerivWithin_succ_eq_comp_right ht hx, iteratedFDerivWithin_succ_eq_comp_right ht hx]
    congr 2
    exact funext fun y => fderivWithin_const_add c

/-- **Affine changes of variables** keep the convergence of derivatives. -/
theorem tendsto_derivs_affine {G : ℕ → X → ℂ} {G₀ : X → ℂ} {s : Set X} (hs : UniqueDiffOn ℝ s)
    {t B : Set Z} (ht : UniqueDiffOn ℝ t) (hBt : B ⊆ t) (Γ : Z ≃L[ℝ] X) (a : Z) (L : ℂ ≃L[ℝ] ℂ)
    (c : ℂ) (hB : ∀ x ∈ B, (t : Set Z) =ᶠ[𝓝 x] (fun y => Γ (y - a)) ⁻¹' s) {T : Set X}
    (hT : T ⊆ s) (hmaps : MapsTo (fun y => Γ (y - a)) B T) {k : ℕ}
    (h : TendstoLocallyUniformlyOn (fun n => iteratedFDerivWithin ℝ k (G n) s)
      (iteratedFDerivWithin ℝ k G₀ s) atTop T) :
    TendstoLocallyUniformlyOn
      (fun n => iteratedFDerivWithin ℝ k (fun y => c + L (G n (Γ (y - a)))) t)
      (iteratedFDerivWithin ℝ k (fun y => c + L (G₀ (Γ (y - a)))) t) atTop B := by
  obtain ⟨C, hC⟩ := exists_iteratedFDerivWithin_const_add ht c k
  set Φ : ContinuousMultilinearMap ℝ (fun _ : Fin k => X) ℂ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin k => Z) ℂ :=
    (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => Z) ℂ ℂ
      (L : ℂ →L[ℝ] ℂ)).comp
      (ContinuousMultilinearMap.compContinuousLinearMapL fun _ : Fin k => (Γ : Z →L[ℝ] X))
  have key : ∀ (g : X → ℂ), ∀ x ∈ B,
      iteratedFDerivWithin ℝ k (fun y => c + L (g (Γ (y - a)))) t x =
        C + Φ (iteratedFDerivWithin ℝ k g s (Γ (x - a))) := by
    intro g x hx
    have hxs : Γ (x - a) ∈ s := hT (hmaps hx)
    rw [hC _ x (hBt hx), iteratedFDerivWithin_congr_set (hB x hx) k]
    have he : (fun y => L (g (Γ (y - a)))) = fun y => ((L : ℂ → ℂ) ∘ (g ∘ Γ)) (y - a) := rfl
    rw [he, iteratedFDerivWithin_comp_sub']
    have hset : -a +ᵥ ((fun y => Γ (y - a)) ⁻¹' s) = Γ ⁻¹' s := by
      ext z
      simp [Set.mem_vadd_set_iff_neg_vadd_mem]
    beta_reduce
    rw [hset, L.iteratedFDerivWithin_comp_left _ (Γ.uniqueDiffOn_preimage_iff.2 hs) hxs,
      Γ.iteratedFDerivWithin_comp_right g hs hxs]
    rfl
  have hu : UniformContinuous fun M => C + Φ M :=
    (uniformContinuous_const (b := C)).add Φ.uniformContinuous
  refine ((hu.comp_tendstoLocallyUniformlyOn h).comp (fun y => Γ (y - a)) hmaps
    (Γ.continuous.comp (continuous_id.sub continuous_const)).continuousOn).congr
      (fun n x hx => (key (G n) x hx).symm) |>.congr_right fun x hx => (key G₀ x hx).symm

end BorderedFloer.CurveBootstrap
