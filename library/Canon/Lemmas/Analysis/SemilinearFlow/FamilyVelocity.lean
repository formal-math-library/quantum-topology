/-
The velocities of families of flow lines.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.FlowVariation

/-!
# Velocities of families of flow lines

The velocity of a smooth family of solutions of a semilinear equation solves the linearised
equation.  So if it is, up to motions along the circles, a solution of the equation where the
directions of the circles are made stable, then the speeds of these motions are determined.

## Main results

* `SemilinearFlow.isSolution_fderiv_family`: the linearised equation.
* `SemilinearFlow.IsCircleAction.hasDerivAt_of_velocity`: the speeds.
-/

open Filter Set Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open FurtherProofs.InstantonKnot (eq_of_forall_inner_basis)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ} {N : H → H} {U : Set H} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Y : P → ℝ → H} (hU : IsOpen U) (hN : DifferentiableOn ℝ N U)
  (hY : ContDiff ℝ ∞ fun p : P × ℝ => Y p.1 p.2)
  (hs : ∀ s, IsSolution b lam (fun t => -N (Y s t)) (Y s)) (hYU : ∀ s t, Y s t ∈ U)

include hU hN hY hs hYU

/-- **The velocity of a family of solutions** solves the linearised equation. -/
theorem isSolution_fderiv_family (s v : P) :
    IsSolution b lam (fun t => -fderiv ℝ N (Y s t) (fderiv ℝ (fun s => Y s t) s v))
      fun t => fderiv ℝ (fun s => Y s t) s v := by
  intro k t
  set F : P × ℝ → ℝ := fun p => ⟪b k, Y p.1 p.2⟫
  have hF : ContDiff ℝ ∞ F := (innerSL ℝ (b k)).contDiff.comp hY
  have hF1 (p) : HasFDerivAt F (fderiv ℝ F p) p := (hF.differentiable (by simp) p).hasFDerivAt
  have hF2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (s, t)) (s, t) :=
    ((hF.fderiv_right (m := 1) (by norm_cast)).differentiable (by simp) _).hasFDerivAt
  have hl (t : ℝ) : HasFDerivAt (fun s => Y s t) (fderiv ℝ (fun s => Y s t) s) s :=
    ((hY.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) s).hasFDerivAt
  have h1 (t : ℝ) : ⟪b k, fderiv ℝ (fun s => Y s t) s v⟫ = fderiv ℝ F (s, t) (v, 0) := by
    have h2 := (hF1 (s, t)).comp (f := fun s => (s, t)) s (hasFDerivAt_prodMk_left s t)
    exact DFunLike.congr_fun (((innerSL ℝ (b k)).hasFDerivAt.comp s (hl t)).unique h2) v
  have h2 (s) : fderiv ℝ F (s, t) (0, 1) = ⟪b k, -N (Y s t)⟫ - lam k * ⟪b k, Y s t⟫ := by
    have h3 := (hF1 (s, t)).comp (f := fun t => (s, t)) t (hasFDerivAt_prodMk_right s t)
    simpa using h3.hasDerivAt.unique (hs s k t)
  have h3 : HasDerivAt (fun t => fderiv ℝ F (s, t) (v, 0))
      (fderiv ℝ (fderiv ℝ F) (s, t) (0, 1) (v, 0)) t := by
    have h4 : HasFDerivAt (fun t => fderiv ℝ F (s, t)) _ t :=
      hF2.comp t (hasFDerivAt_prodMk_right s t)
    simpa using h4.hasDerivAt.clm_apply (hasDerivAt_const t (v, (0 : ℝ)))
  have h4 : HasFDerivAt (fun s => fderiv ℝ F (s, t) (0, 1)) _ s :=
    (hF2.comp s (hasFDerivAt_prodMk_left s t)).clm_apply (hasFDerivAt_const ((0 : P), (1 : ℝ)) s)
  have h5 : HasFDerivAt (fun s => ⟪b k, -N (Y s t)⟫ - lam k * ⟪b k, Y s t⟫) _ s :=
    ((innerSL ℝ (b k)).hasFDerivAt.comp s ((hN.differentiableAt
      (hU.mem_nhds (hYU s t))).hasFDerivAt.comp s (hl t)).neg).sub
        (((innerSL ℝ (b k)).hasFDerivAt.comp s (hl t)).const_mul (lam k))
  have h6 := DFunLike.congr_fun (h4.unique (h5.congr_of_eventuallyEq (.of_forall h2))) v
  simp only [h1]
  refine h3.congr_deriv ?_
  rw [(hF.contDiffAt.isSymmSndFDerivAt (by simpa using ENat.LEInfty.out)) (0, 1) (v, 0), ← h1]
  simpa using h6

variable {J : H →L[ℝ] H} (hJ : IsCircleAction b lam J)
  (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
  (hNJ : ∀ θ, ∀ x ∈ U, rotate J θ x ∈ U ∧ N (rotate J θ x) = rotate J θ (N x))

include hJ hfin hNJ

/-- **The speeds of the motions along the circles** in the velocity of a family. -/
theorem IsCircleAction.hasDerivAt_of_velocity {s v : P} {w : ℝ → H}
    (hw : IsLinearSolution b lam J N (Y s) (fun _ => 0) w) {τ : ℝ → ℝ}
    (h : ∀ t, fderiv ℝ (fun s => Y s t) s v = w t + τ t • J (Y s t)) {t : ℝ} (h0 : J (Y s t) ≠ 0) :
    HasDerivAt τ ⟪J (Y s t), w t⟫ t := by
  obtain ⟨k, hk⟩ : ∃ k, ⟪b k, J (Y s t)⟫ ≠ 0 := by
    by_contra! hk
    exact h0 (eq_of_forall_inner_basis (b := b) fun k => by rw [hk, inner_zero_right])
  have h1 := hJ.isSolution_apply_path hfin hU hN hNJ (hs s) (hYU s) k t
  have h2 := (isSolution_fderiv_family hU hN hY hs hYU s v k t).sub (hw k t)
  refine ((h2.div h1 hk).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [h1.continuousAt.eventually_ne hk] with r hr
    simp only [Pi.sub_apply, Pi.div_apply]
    rw [h, inner_add_right, add_sub_cancel_left, real_inner_smul_right, mul_div_cancel_right₀ _ hr]
  · simp only [h, linearTerm, map_add, map_smul, inner_neg_right, inner_add_right, zero_sub,
      real_inner_smul_right, add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      Pi.sub_apply]
    field_simp
    ring

end SemilinearFlow
