/-
The linearisation at the trivial connection of the field of interpolating data.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.TrivialGap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.HomotopyDerivative
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyBochner

/-!
# The instantaneous Hessian at the trivial connection

In the components of the first frame the curvature and the gradient of interpolating data at a
time have at the trivial connection the curl and the derivatives of the three gradients as
derivative.

## Main definitions

* `FarTopology.InstantonClosed.trivialHessian H t`: that derivative.

## Main results

* `FarTopology.InstantonClosed.hasDerivAt_baseGradient_trivial`: the derivative of the gradient.
* `FarTopology.InstantonClosed.starCovCurl_add_deriv_gradient_trivial`: in the moving frame.
-/

open scoped Manifold ContDiff Quaternion Matrix
open InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

/-- The derivative at the trivial connection of the curvature plus the gradient at the time `t`, in
the components of the first frame. -/
def trivialHessian (t : ℝ) (b : Form M) : Form M :=
  switchedHessian P π π' (1 - Real.smoothTransition t) (Real.smoothTransition t) b +
    P.gradientDeriv (coeffElement H t) 0 b

/-- **The derivative of the gradient** at the trivial connection. -/
theorem hasDerivAt_baseGradient_trivial (t : ℝ) {b : Form M} (hb : IsConnection b) (a : Fin 3)
    (x : M) : HasDerivAt (fun r : ℝ => H.baseGradient t (r • b) a x)
      ((trivialHessian H t b - starCovCurl e 0 b) a x) 0 := by
  have h0 : IsConnection (0 : Form M) := isConnection_trivial
  have hTb := isConnection_matForm e e' hb
  have h1 := (hasDerivAt_gradient_zero P π h0 hb a x).const_smul (1 - Real.smoothTransition t)
  have h3 := hasDerivAt_gradient_zero P (coeffElement H t) h0 hb a x
  have h2 : HasDerivAt (fun r : ℝ => matForm (cofactorField e' e)
      (P'.gradient π' (matForm (e.transition e') (r • b))) a x)
      (matForm (cofactorField e' e) (P'.gradientDeriv π' 0 (matForm (e.transition e') b)) a x) 0 :=
    HasDerivAt.fun_sum fun k _ => by
      have h := hasDerivAt_gradient_zero P' π' h0 hTb k x
      simp only [zero_add, ← matForm_smul] at h
      exact h.const_smul (cofactorField e' e x a k)
  refine ((h1.fun_add (h2.const_smul (Real.smoothTransition t))).fun_add h3).congr_of_eventuallyEq
    (.of_forall fun r => ?_) |>.congr_deriv ?_
  · simp only [baseGradient_eq_cofactor, Pi.add_apply, Pi.smul_apply, zero_add]
  · simp [trivialHessian, switchedHessian]
    abel

/-- **In the moving frame** the curl plus the derivative of the gradient at the trivial connection
is the instantaneous Hessian of the components in the first frame, moved by the cofactors. -/
theorem starCovCurl_add_deriv_gradient_trivial (t : ℝ) {b : Form M} (hb : IsConnection b) :
    (starCovCurl (H.frame t) 0 b + fun a x => deriv (fun s : ℝ => H.gradient t (s • b) a x) 0) =
      matForm (cofactorField e (H.frame t))
        (trivialHessian H t (matForm ((H.frame t).transition e) b)) := by
  set U := (H.frame t).transition e
  have hUb := isConnection_matForm (H.frame t) e hb
  have hcurl : starCovCurl (H.frame t) 0 b =
      matForm (cofactorField e (H.frame t)) (starCovCurl e 0 (matForm U b)) := by
    have h := starCovCurl_matForm_transition e (H.frame t) 0 (b := matForm U b) fun l => (hUb l).1
    rwa [matForm_zero_right, matForm_transition_symm] at h
  funext a x
  have hd := Cylinder.deriv_homotopyGradient_line H t isConnection_trivial hb a x
  simp only [zero_add] at hd
  rw [Pi.add_apply, Pi.add_apply, hd, hcurl, Cylinder.homotopyGradientDeriv, ← Pi.add_apply,
    ← Pi.add_apply, ← matForm_add, matForm_zero_right, matForm_zero_right, trivialHessian,
    switchedHessian]
  simp only [add_assoc, U]

end FarTopology.InstantonClosed

end
