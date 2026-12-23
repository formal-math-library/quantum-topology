/-
The linearised equation of a semilinear flow after rotations.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.NearbyFlowLines
import Canon.Lemmas.Analysis.SemilinearFlow.TurnedEquation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The linearised equation after rotations

Let the linearised equation along a flow line be onto.  Then so is the linearised equation of
`z' + D z + N z + ⟪e(t), z⟫ J z = 0` at the flow line, rotated by the angles of this equation, if
these angles are driven to their limits at both ends.

## Main results

* `SemilinearFlow.exists_bounded_hasDerivAt`: bounded solutions of scalar linear equations.
* `SemilinearFlow.exists_isSolution_turnDeriv`: the equation stays onto.
-/

open Filter Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open scoped BoundedContinuousFunction RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

/-- Solutions of linear equations stay bounded late, if the coefficient is positive. -/
private theorem exists_forall_abs_le {c g τ : ℝ → ℝ} {γ C T : ℝ} (hγ : 0 < γ)
    (hC : ∀ t, |g t| ≤ C) (hc : ∀ t, T ≤ t → γ ≤ c t)
    (hτ : ∀ t, HasDerivAt τ (g t - c t * τ t) t) : ∃ M, ∀ t, T ≤ t → |τ t| ≤ M := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set M := |τ T| + C / γ + 1
  have hM : 0 < M := by positivity
  refine ⟨M, fun t ht => abs_le_of_sq_le_sq ?_ hM.le⟩
  refine image_le_of_deriv_right_lt_deriv_boundary (f := fun t => τ t ^ 2) (B := fun _ => M ^ 2)
    (B' := 0) (fun s _ => ((hτ s).pow 2).continuousAt.continuousWithinAt)
    (fun s _ => ((hτ s).pow 2).hasDerivWithinAt) ?_ (fun s => hasDerivAt_const s _)
    (fun s hs hs1 => ?_) ⟨ht, le_rfl⟩
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by
      have := div_nonneg hC0 hγ.le
      linarith) 2
  · have h1 : |τ s| = M := by
      rw [← abs_of_pos hM]
      exact (sq_eq_sq_iff_abs_eq_abs _ _).1 hs1
    have h2 : C < γ * M := by
      have h3 : γ * (C / γ) = C := mul_div_cancel₀ _ hγ.ne'
      nlinarith [mul_nonneg hγ.le (abs_nonneg (τ T))]
    have h4 : τ s * g s ≤ M * C := by
      rw [← h1]
      exact (le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (hC s) (abs_nonneg _)))
    have h5 : γ * M ^ 2 ≤ c s * τ s ^ 2 := by
      rw [hs1]
      exact mul_le_mul_of_nonneg_right (hc s hs.1) (sq_nonneg M)
    have h6 : M * C < M * (γ * M) := mul_lt_mul_of_pos_left h2 hM
    simp only [Pi.zero_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    nlinarith

/-- **Bounded solutions of linear equations** whose coefficient is positive late and negative
early. -/
theorem exists_bounded_hasDerivAt {c g : ℝ → ℝ} (hc : Continuous c) (hg : Continuous g)
    {γ C T : ℝ} (hγ : 0 < γ) (hC : ∀ t, |g t| ≤ C) (h₁ : ∀ t, T ≤ t → γ ≤ c t)
    (h₀ : ∀ t, t ≤ -T → c t ≤ -γ) :
    ∃ τ : ℝ → ℝ, (∃ M, ∀ t, |τ t| ≤ M) ∧ ∀ t, HasDerivAt τ (g t - c t * τ t) t := by
  have hp (t : ℝ) := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  set p : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, c s
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (hp t).continuousAt
  have hq (t : ℝ) := ((by fun_prop : Continuous fun s => Real.exp (p s) * g s)
    |>.integral_hasStrictDerivAt 0 t).hasDerivAt
  set τ : ℝ → ℝ := fun t => Real.exp (-p t) * ∫ s in (0 : ℝ)..t, Real.exp (p s) * g s with hτ
  have h2 (t : ℝ) : HasDerivAt τ (g t - c t * τ t) t := by
    refine ((hp t).fun_neg.exp.mul (hq t)).congr_deriv ?_
    rw [← mul_assoc (Real.exp (-p t)), ← Real.exp_add, neg_add_cancel, Real.exp_zero, hτ]
    ring
  have hτc : Continuous τ := continuous_iff_continuousAt.2 fun t => (h2 t).continuousAt
  obtain ⟨M₁, hM₁⟩ := exists_forall_abs_le hγ hC h₁ h2
  obtain ⟨M₀, hM₀⟩ := exists_forall_abs_le (τ := fun t => τ (-t)) (g := fun t => -g (-t))
    (c := fun t => -c (-t)) (T := T) hγ (fun t => by simpa using hC (-t))
    (fun t ht => le_neg_of_le_neg (h₀ _ (neg_le_neg ht)))
    fun t => ((h2 (-t)).scomp t (hasDerivAt_neg t)).congr_deriv (by
      rw [smul_eq_mul]
      ring)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    hτc.continuousOn
  refine ⟨τ, ⟨max M (max M₀ M₁), fun t => ?_⟩, h2⟩
  obtain ht | ht := le_total T t
  · exact le_max_of_le_right (le_max_of_le_right (hM₁ t ht))
  obtain ht' | ht' := le_total t (-T)
  · exact le_max_of_le_right (le_max_of_le_left (by simpa using hM₀ (-t) (le_neg_of_le_neg ht')))
  · exact le_max_of_le_left (hM t ⟨ht', ht⟩)

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ} {J : H →L[ℝ] H} {N : H → H} {U : Set H}

/-- **The linearised equation after rotations** is onto. -/
theorem exists_isSolution_turnDeriv (hJ : IsCircleAction b lam J)
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) (hU : IsOpen U)
    (hN : DifferentiableOn ℝ N U)
    (hNJ : ∀ θ, ∀ x ∈ U, rotate J θ x ∈ U ∧ N (rotate J θ x) = rotate J θ (N x)) {e y z : ℝ →ᵇ H}
    (hy : IsSolution b lam (fun t => -N (y t)) y) (hyU : ∀ t, y t ∈ U) {θ : ℝ → ℝ}
    (hz : ∀ t, z t = rotate J (θ t) (y t)) (hθ : ∀ t, HasDerivAt θ (-⟪e t, z t⟫) t) {γ T : ℝ}
    (hγ : 0 < γ) (h₁ : ∀ t, T ≤ t → γ ≤ ⟪e t, J (z t)⟫) (h₀ : ∀ t, t ≤ -T → ⟪e t, J (z t)⟫ ≤ -γ)
    (h : ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsLinearSolution b lam J N y f v) (f : ℝ →ᵇ H) :
    ∃ v : ℝ →ᵇ H, IsSolution b lam (fun t => f t - turnDeriv J N (e t) (z t) (v t)) v := by
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun t => (hθ t).continuousAt
  have hzU (t : ℝ) : z t ∈ U := by
    rw [hz]
    exact (hNJ _ _ (hyU t)).1
  obtain ⟨g, hg⟩ := hJ.exists_rotatePath (θ := fun t => -θ t) hθc.neg f
  obtain ⟨u, hu⟩ := h g
  obtain ⟨w, hw⟩ := hJ.exists_rotatePath hθc u
  -- the solution along the flow line, rotated
  have h1 : IsSolution b lam (fun t => f t - fderiv ℝ N (z t) (w t) - ⟪e t, z t⟫ • J (w t) -
      ⟪J (y t), u t⟫ • J (z t)) w := by
    convert hJ.isSolution_rotate hfin hu hθ using 2 with t
    · rw [linearTerm, map_sub, hg, hJ.rotate_rotate_neg, add_apply, map_add,
        ← fderiv_rotate hU hN hNJ (hyU t), ← hz, ← hw, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, map_smul, hJ.rotate_comm, ← hz]
      module
    · exact hw _
  -- the velocity of the rotations
  have h2 : IsSolution b lam (fun t => -fderiv ℝ N (z t) (J (z t)) - ⟪e t, z t⟫ • J (J (z t)))
      fun t => J (z t) := by
    have h3 : IsSolution b lam (fun t => -turnTerm J N (e t) (z t)) z := by
      have h4 := hJ.isSolution_turn hfin hNJ (e := e) hy hyU (θ := θ)
        (by simpa only [← hz] using hθ)
      simpa only [← hz] using h4
    convert hJ.isSolution_apply hfin h3 using 2 with t
    rw [turnTerm, map_neg, map_add, map_smul, hJ.fderiv_apply hU hN hNJ (hzU t)]
    abel
  have hle (v : ℝ →ᵇ H) (t : ℝ) : ‖J (v t)‖ ≤ ‖J‖ * ‖v‖ := (J.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (v.norm_coe_le_norm t) (norm_nonneg J))
  obtain ⟨τ, ⟨M, hM⟩, hτ⟩ := exists_bounded_hasDerivAt (c := fun t => ⟪e t, J (z t)⟫)
    (g := fun t => ⟪J (y t), u t⟫ - ⟪e t, w t⟫) (C := ‖J‖ * ‖y‖ * ‖u‖ + ‖e‖ * ‖w‖) (by fun_prop)
    (by fun_prop) hγ (fun t => (abs_sub _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hle y t) (u.norm_coe_le_norm t) (norm_nonneg _) (by positivity)))
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul (e.norm_coe_le_norm t)
          (w.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))))) h₁ h₀
  have hτc : Continuous τ := continuous_iff_continuousAt.2 fun t => (hτ t).continuousAt
  refine ⟨.ofNormedAddCommGroup (fun t => w t + τ t • J (z t)) (by fun_prop) _ fun t =>
    (norm_add_le _ _).trans (add_le_add (w.norm_coe_le_norm t) ((norm_smul_le _ _).trans
      (mul_le_mul (hM t) (hle z t) (norm_nonneg _) ((abs_nonneg _).trans (hM t))))), ?_⟩
  convert h1.add (isSolution_smul h2 hτ) using 2 with t
  · simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, turnDeriv_apply, map_add,
      map_smul, Pi.add_apply]
    module
  · rfl

end SemilinearFlow
