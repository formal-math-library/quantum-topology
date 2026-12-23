/-
Variations of flow lines as solutions of the equation made non-degenerate along the circles.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.NearbyFlowLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Paths

/-!
# Variations of flow lines

The circle acts on a semilinear flow.  A bounded solution of the linearised equation along a flow
line is, up to a motion along the circles, a bounded solution of the equation where the directions
of the circles are made stable.  It does not matter how this is done.

## Main results

* `SemilinearFlow.IsCircleAction.exists_isSolution_add_smul`: another term along the circles.
* `SemilinearFlow.IsFlowLine.exists_isLinearSolution_add`: variations of flow lines.
-/

open Filter Set Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open FurtherProofs.MonopoleKnot (exists_isCompact_of_tendsto)
open scoped BoundedContinuousFunction RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ} {J : H →L[ℝ] H} {N : H → H} {U : Set H}
  (hJ : IsCircleAction b lam J) (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
  (hU : IsOpen U) (hN : DifferentiableOn ℝ N U)
  (hNJ : ∀ θ, ∀ x ∈ U, rotate J θ x ∈ U ∧ N (rotate J θ x) = rotate J θ (N x))

include hJ hfin hU hN hNJ

/-- **The velocity of the rotations** of a solution solves the linearised equation. -/
theorem IsCircleAction.isSolution_apply_path {y : ℝ → H}
    (hy : IsSolution b lam (fun t => -N (y t)) y) (hyU : ∀ t, y t ∈ U) :
    IsSolution b lam (fun t => -fderiv ℝ N (y t) (J (y t))) fun t => J (y t) := by
  convert hJ.isSolution_apply hfin hy using 2 with t
  rw [map_neg, hJ.fderiv_apply hU hN hNJ (hyU t)]

/-- **Another term along the circles**: the linearised equation may be completed by any functionals
`κ` which are positive on the directions of the circles.  Its solutions change by motions along the
circles only. -/
theorem IsCircleAction.exists_isSolution_add_smul {y : ℝ → H} (hyc : Continuous y)
    (hy : IsSolution b lam (fun t => -N (y t)) y) (hyU : ∀ t, y t ∈ U) {κ κ' : ℝ → H →L[ℝ] ℝ}
    (hκ : Continuous κ) (hκ' : Continuous κ') {a A C : ℝ} (ha : 0 < a)
    (hA : ∀ t, ‖J (y t)‖ ≤ A) (hC : ∀ t, ‖κ t‖ ≤ C ∧ ‖κ' t‖ ≤ C) (hκJ : ∀ t, a ≤ κ' t (J (y t)))
    {g : ℝ → H} {v : ℝ →ᵇ H} (hv : IsSolution b lam
      (fun t => g t - (fderiv ℝ N (y t) (v t) + κ t (v t) • J (y t))) v) :
    ∃ (w : ℝ →ᵇ H) (τ : ℝ → ℝ), (∀ t, w t = v t + τ t • J (y t)) ∧ IsSolution b lam
      (fun t => g t - (fderiv ℝ N (y t) (w t) + κ' t (w t) • J (y t))) w := by
  have hA0 := (norm_nonneg _).trans (hA 0)
  have hC0 := (norm_nonneg _).trans (hC 0).1
  have h1 := hJ.isSolution_apply_path hfin hU hN hNJ hy hyU
  obtain ⟨τ, hτ, hτ'⟩ := exists_hasDerivAt_linear (A := fun t => κ' t (J (y t)))
    (r := fun t => κ t (v t) - κ' t (v t)) (a := a) (c := C * A) (C := C * ‖v‖ + C * ‖v‖)
    (by fun_prop) (by fun_prop) ha hκJ
    (fun t => (le_abs_self _).trans ((κ' t).le_of_opNorm_le_of_le (hC t).2 (hA t))) fun t =>
      (abs_sub _ _).trans (add_le_add
        ((κ t).le_of_opNorm_le_of_le (hC t).1 (v.norm_coe_le_norm t))
        ((κ' t).le_of_opNorm_le_of_le (hC t).2 (v.norm_coe_le_norm t)))
  have hτc : Continuous τ := continuous_iff_continuousAt.2 fun t => (hτ' t).continuousAt
  refine ⟨.ofNormedAddCommGroup (fun t => v t + τ t • J (y t)) (by fun_prop) _ fun t =>
    (norm_add_le _ _).trans (add_le_add (v.norm_coe_le_norm t) ((norm_smul_le _ _).trans
      (mul_le_mul (hτ t) (hA t) (norm_nonneg _) ((abs_nonneg _).trans (hτ t))))), τ,
      fun _ => rfl, ?_⟩
  convert hv.add (isSolution_smul h1 hτ') using 2 with t
  · simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, map_add, map_smul, smul_eq_mul,
      Pi.add_apply]
    module
  · rfl

/-- **Variations of flow lines.**  A solution of the linearised equation with limits differs at time
zero by a motion along the circle from a bounded solution of the equation where the directions of
the circles are made stable. -/
theorem IsFlowLine.exists_isLinearSolution_add (hJU : ∀ x ∈ U, J x ≠ 0) {x x' : H} {y : ℝ → H}
    (hy : IsFlowLine b lam N x x' y) (hyU : ∀ t, y t ∈ U) (hx : x ∈ U) (hx' : x' ∈ U) {v : ℝ → H}
    (hvc : Continuous v) (hv : IsSolution b lam (fun t => -fderiv ℝ N (y t) (v t)) v) {p p' : H}
    (hp : Tendsto v atBot (𝓝 p)) (hp' : Tendsto v atTop (𝓝 p')) :
    ∃ (w : ℝ →ᵇ H) (r : ℝ), IsLinearSolution b lam J N y (fun _ => 0) w ∧
      v 0 = w 0 + r • J (y 0) := by
  obtain ⟨K, hKU, hK, hyK⟩ := hy.exists_isCompact hyU hx hx'
  obtain ⟨c, hc, hcK⟩ := exists_le_norm_apply hK fun x hx => hJU x (hKU hx)
  obtain ⟨A, hA⟩ := (hK.image J.continuous.norm).bddAbove
  have hA' (t : ℝ) : ‖J (y t)‖ ≤ A := hA ⟨_, hyK t, rfl⟩
  obtain ⟨L, hL, hvL⟩ := exists_isCompact_of_tendsto hvc hp hp'
  obtain ⟨B, hB⟩ := (hL.image continuous_norm).bddAbove
  have hyc := hy.continuous
  have hA0 := (norm_nonneg _).trans (hA' 0)
  obtain ⟨w, τ, hw, h1⟩ := hJ.exists_isSolution_add_smul hfin hU hN hNJ hyc hy.isSolution hyU
    (κ := fun _ => 0) (κ' := fun t => innerSL ℝ (J (y t))) continuous_const (by fun_prop)
    (pow_pos hc 2) hA'
    (fun t => ⟨norm_zero.trans_le hA0, (innerSL_apply_norm ℝ _).trans_le (hA' t)⟩)
    (fun t => by
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ hc.le (hcK _ (hyK t)) 2)
    (v := .ofNormedAddCommGroup v hvc B fun t => hB ⟨_, hvL t, rfl⟩) (g := fun _ => 0)
    (by simpa using hv)
  refine ⟨w, -τ 0, h1, ?_⟩
  rw [hw, neg_smul, add_neg_cancel_right]
  rfl

end SemilinearFlow
