/-
A potential with a deformation to a complex linear one is not positive hyperbolic.
-/
import Canon.FloerApplications.TaubesIsomorphism.EndOperator
import Canon.Lemmas.FloerApplications.Taubes.LinearMonodromy

/-!
# Which potentials have elliptic deformations

The monodromy `Φ` of `i ξ' + S ξ = 0` has `det (Φ - 1) > 0` if `S` deforms through nondegenerate
potentials to a complex linear one.  The potential `z ↦ -a i z̄` of a hyperbolic orbit with
positive eigenvalues has `det (Φ - 1) = (exp a - 1) (exp (-a) - 1)`, so it has no such
deformation.

## Main results

* `FarFloer.Taubes.IsEllipticDeformation.planeDet_pos`.
* `FarFloer.Taubes.not_isEllipticDeformation_antilinear`.
-/

open Set

noncomputable section

namespace FarFloer.Taubes

/-- The equation `i ξ' + L ξ = 0` solved for `ξ'`. -/
def potentialEquation (L : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ :=
  mulI.comp L

theorem potentialEquation_apply (L : ℂ →L[ℝ] ℂ) (z : ℂ) :
    potentialEquation L z = Complex.I * L z := rfl

theorem continuous_potentialEquation : Continuous potentialEquation :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ mulI).continuous

/-- At the start of a deformation to a complex linear potential `det (Φ - 1)` is positive. -/
theorem IsEllipticDeformation.planeDet_pos {P : ℝ → ℝ → ℂ →L[ℝ] ℂ} {S : ℝ → ℂ →L[ℝ] ℂ}
    (h : IsEllipticDeformation P S) {F : ℝ → ℂ →L[ℝ] ℂ} (hF0 : F 0 = 1)
    (hF : ∀ t, HasDerivAt F (potentialEquation (S t) * F t) t) : 0 < planeDet (F 1 - 1) := by
  obtain ⟨rfl, hP, hr, hI⟩ := h
  have hω : Continuous fun q : ℝ × ℝ => potentialEquation (P q.1 q.2) :=
    continuous_potentialEquation.comp hP
  have hωr : ∀ r, Continuous fun t => potentialEquation (P r t) := fun r =>
    hω.comp (continuous_const.prodMk continuous_id)
  have hp : ∀ r ∈ Icc (0 : ℝ) 1, Function.Periodic (fun t => potentialEquation (P r t)) 1 :=
    fun r hr' => (hr r hr').2.1.comp potentialEquation
  choose G hG0 hG using fun r => LinearEquationLine.exists_solution (hωr r)
  have hpos := planeDet_mul_pos hω hp hG0 hG fun r hr' ξ hξ hd =>
    (hr r hr').2.2.2 ξ (fun t => (hd t).differentiableAt) hξ fun t => by
      rw [(hd t).deriv, potentialEquation_apply, ← mul_assoc, Complex.I_mul_I]
      ring
  have hFG : F 1 = G 0 1 := ContinuousLinearMap.ext fun z => congrFun
    (eq_of_linearEquation (hωr 0) (hp 0 (left_mem_Icc.2 zero_le_one)) (hasDerivAt_apply hF z)
      (hasDerivAt_apply (hG 0) z) (by rw [hF0, hG0])) 1
  have hn : 0 ≤ planeDet (G 1 1 - 1) :=
    planeDet_sub_one_nonneg (hωr 1) (hp 1 (right_mem_Icc.2 zero_le_one)) (fun t z => by
      rw [potentialEquation_apply, potentialEquation_apply, hI]) (hG0 1) (hG 1)
  rw [hFG]
  by_contra hle
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hle) hn]

/-- The potential `z ↦ -a i z̄`. -/
abbrev antilinear (a : ℝ) : ℂ →L[ℝ] ℂ :=
  (-(a : ℂ) * Complex.I) • Complex.conjCLE.toContinuousLinearMap

/-- Non-example: the antilinear potential has no elliptic deformation. -/
theorem not_isEllipticDeformation_antilinear {a : ℝ} (ha : a ≠ 0)
    (P : ℝ → ℝ → ℂ →L[ℝ] ℂ) : ¬ IsEllipticDeformation P fun _ => antilinear a := fun h => by
  let F : ℝ → ℂ →L[ℝ] ℂ := fun t => Complex.reCLM.smulRight ((Real.exp (a * t) : ℝ) : ℂ) +
    Complex.imCLM.smulRight (((Real.exp (-(a * t)) : ℝ) : ℂ) * Complex.I)
  have hd : ∀ t, HasDerivAt F (potentialEquation (antilinear a) * F t) t := fun t => by
    have h1 := (((hasDerivAt_id t).const_mul a).exp).ofReal_comp
    have h2 := ((((hasDerivAt_id t).const_mul a).neg.exp).ofReal_comp).mul_const Complex.I
    have h3 := ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.reCLM).hasFDerivAt.comp_hasDerivAt
      t h1).fun_add
      ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM).hasFDerivAt.comp_hasDerivAt t h2)
    refine h3.congr_deriv ?_
    ext z
    apply Complex.ext <;>
      simp [F, potentialEquation, mulI, ContinuousLinearMap.mul_def, -Complex.ofReal_exp] <;> ring
  have h0 : F 0 = 1 := by
    ext z
    apply Complex.ext <;> simp [F]
  have hv : planeDet (F 1 - 1) = (Real.exp a - 1) * (Real.exp (-a) - 1) := by
    simp [planeDet, F, -Complex.ofReal_exp]
  have hpos := IsEllipticDeformation.planeDet_pos h h0 hd
  rw [hv] at hpos
  have h1 : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [Real.add_one_lt_exp ha, Real.add_one_lt_exp (neg_ne_zero.2 ha), Real.exp_pos a,
    Real.exp_pos (-a)]

end FarFloer.Taubes

end
