/-
The adjoint of the term of interpolating data as a path of order zero.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyOperator
import Canon.InstantonFloer.Closed.Proofs.Cylinder.SectionCokernel
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingFieldMap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.AnnihilatorUniqueness

/-!
# The adjoint of the term of interpolating data

The Hessians and the derivative of the gradient at each time are symmetric for the volume of the
frame of the time.  So the term beside the moving Hessian differs from its adjoint only by the skew
part of the velocity of the frame on the forms.  In reversed time the adjoint is thus again a path
of order zero, equal to the reversed term where the frame does not move.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.skewVelocity H t x`: the skew part on the forms.
* `FarTopology.InstantonClosed.Cylinder.transposeTerm H t hA`: the adjoint of the term.

## Main results

* `FarTopology.InstantonClosed.Cylinder.inner_transposeTerm`: it is the adjoint.
* `FarTopology.InstantonClosed.Cylinder.exists_reversed_adjoint`: the reversed adjoint has order
  zero.
-/

open Set Module Filter MeasureTheory UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Topology RealInnerProductSpace Matrix BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

/-- Twice the skew part of the velocity of the frame, on the forms. -/
def skewVelocity (t : ℝ) (x : M) : imaginaryValues →L[ℝ] imaginaryValues :=
  pairMultiplier (0, fun a b => H.frameVelocity t x a b - H.frameVelocity t x b a)

/-- The skew part is smooth in time and point. -/
theorem isSmoothFamily_skewVelocity : IsSmoothFamily (skewVelocity H) :=
  isSmoothFamily_pairMultiplier contMDiff_const fun a b =>
    (isSmoothFamily_frameVelocity H a b).sub (isSmoothFamily_frameVelocity H b a)

/-- Outside the interpolation the frame does not move. -/
theorem skewVelocity_eq_zero {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) : skewVelocity H t = 0 := by
  funext x
  have h : H.frameVelocity t x = 0 := by
    rcases lt_or_ge t 0 with h | h
    · have hd : ∀ a b, deriv (fun s => H.matrix s x a b) t = 0 := fun a b => by
        have he : (fun s => H.matrix s x a b) =ᶠ[𝓝 t] fun _ => e.transition e x a b :=
          (eventually_lt_nhds h).mono fun s hs => by
            simp only [Homotopy.matrix, H.frame_left s hs.le]
        exact he.deriv_eq.trans (_root_.deriv_const t _)
      ext a b
      simp [Homotopy.frameVelocity, Matrix.mul_apply, hd]
    · have hd : ∀ a b, deriv (fun s => H.matrix s x a b) t = 0 := fun a b => by
        have he : (fun s => H.matrix s x a b) =ᶠ[𝓝 t] fun _ => e.transition e' x a b :=
          (eventually_gt_nhds (lt_of_not_ge fun h1 => ht ⟨h, h1⟩)).mono fun s hs => by
            simp only [Homotopy.matrix, H.frame_right s hs.le]
        exact he.deriv_eq.trans (_root_.deriv_const t _)
      ext a b
      simp [Homotopy.frameVelocity, Matrix.mul_apply, hd]
  simp [skewVelocity, h, show (fun _ _ : Fin 3 => (0 : ℝ)) = 0 from rfl, Prod.mk_zero_zero]

/-- The pair of the skew part times a field. -/
theorem toPair_mulField_skewVelocity {f : OrientedFrame o} (t : ℝ) (u : PairFields f) :
    toPair (mulField (skewVelocity H t) (contMDiff_slice (isSmoothFamily_skewVelocity H) t) u) =
      (0, matForm (fun x => H.frameVelocity t x - (H.frameVelocity t x)ᵀ) (toPair u).2) := by
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · show (skewVelocity H t x (u x) : PairValue) 0 = 0
    simp [skewVelocity]
  · show (skewVelocity H t x (u x) : PairValue) a.succ = _
    simp only [skewVelocity, coe_pairMultiplier, matForm, Fin.cons_succ, Matrix.sub_apply,
      Matrix.transpose_apply]
    rfl

variable [CompactSpace M]

/-- **The derivative of the gradient at a time is symmetric** for the volume of its frame. -/
theorem l2Inner_homotopyGradientDeriv_comm (t : ℝ) {A y z : Form M} (hA : IsConnection A)
    (hy : IsConnection y) (hz : IsConnection z) :
    l2Inner (H.frame t) (homotopyGradientDeriv H t A y) z =
      l2Inner (H.frame t) (homotopyGradientDeriv H t A z) y := by
  have key : ∀ y, homotopyGradientDeriv H t A y = matForm
      (fun x => ((H.frame t).transition e x).det⁻¹ • ((H.frame t).transition e x)ᵀ)
      (baseGradientDeriv H t (matForm ((H.frame t).transition e) A)
        (matForm ((H.frame t).transition e) y)) := fun y => by
    rw [homotopyGradientDeriv, funext (cofactorField_symm_eq (H.frame t) e),
      funext (cofactorField_symm_eq e e')]
    rfl
  rw [key, key, l2Inner_matForm_inv_det_transpose, l2Inner_matForm_inv_det_transpose]
  exact l2Inner_baseGradientDeriv_comm H (isConnection_matForm _ _ hA)
    (isConnection_matForm _ _ hy) (isConnection_matForm _ _ hz)

/-- **The adjoint of the term beside the moving Hessian.** -/
def transposeTerm (t : ℝ) {A : Form M} (hA : IsConnection A) : End ℝ (PairFields e) :=
  homotopyTerm H t hA +
    mulField (skewVelocity H t) (contMDiff_slice (isSmoothFamily_skewVelocity H) t)

/-- The operator less the Hessian of the connection differs from its adjoint by the skew part. -/
theorem inner_operatorEnd_sub_extendedHessianEnd (t : ℝ) {A : Form M} (hA : IsConnection A)
    (u v : PairFields (H.frame t)) :
    ⟪(operatorEnd H t hA - extendedHessianEnd (e := H.frame t) hA) u, v⟫ =
      ⟪u, (operatorEnd H t hA - extendedHessianEnd (e := H.frame t) hA) v⟫ +
        ⟪mulField (skewVelocity H t) (contMDiff_slice (isSmoothFamily_skewVelocity H) t) u, v⟫ := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume (H.frame t).isFrame
  obtain ⟨hu1, -, hu2⟩ := isSmoothPair_toPair u
  obtain ⟨hv1, -, hv2⟩ := isSmoothPair_toPair v
  have hR : ∀ w : PairFields (H.frame t), toPair ((operatorEnd H t hA - extendedHessianEnd (e := H.frame t) hA) w) =
      (fun x => (H.frameVelocity t x).trace • (toPair w).1 x,
        homotopyGradientDeriv H t A (toPair w).2 + matForm (H.frameVelocity t) (toPair w).2) := fun w => by
    rw [LinearMap.sub_apply, map_sub, toPair_operatorEnd, toPair_extendedHessianEnd,
      operatorAt_eq H t hA (isSmoothPair_toPair w).2.2, add_sub_cancel_left]
  have hu : IsConnection (toPair u).2 := hu2
  have hv : IsConnection (toPair v).2 := hv2
  have hDu := fun a => ((isConnection_homotopyGradientDeriv H t hA hu) a).1.continuous
  have hDv := fun a => ((isConnection_homotopyGradientDeriv H t hA hv) a).1.continuous
  have hint : ∀ {p q : PairFields (H.frame t)}, Integrable (pairInner (toPair p) (toPair q))
      (Manifold.frameVolume (H.frame t).toFun) := fun {p q} => by
    refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
    obtain ⟨hp1, -, hp2⟩ := isSmoothPair_toPair p
    obtain ⟨hq1, -, hq2⟩ := isSmoothPair_toPair q
    exact (hp1.continuous.inner hq1.continuous).add (continuous_finsetSum _ fun a _ =>
      (hp2 a).1.continuous.inner (hq2 a).1.continuous)
  rw [← sub_eq_zero, ← sub_sub, inner_eq_integral_pairInner, inner_eq_integral_pairInner,
    inner_eq_integral_pairInner, ← integral_sub hint hint,
    ← integral_sub ?_ hint]
  swap
  · exact hint.sub hint
  rw [← sub_eq_zero.2 (l2Inner_homotopyGradientDeriv_comm H t hA hu hv)]
  unfold l2Inner
  rw [← integral_sub (integrable_inner_forms (H.frame t) hDu fun a => (hv a).1.continuous)
    (integrable_inner_forms (H.frame t) hDv fun a => (hu a).1.continuous)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hR, toPair_mulField_skewVelocity, pairInner, Pi.add_apply, matForm,
    Fin.sum_univ_three, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, Matrix.sub_apply, Matrix.transpose_apply, Pi.zero_apply,
    inner_zero_left,
    real_inner_comm (homotopyGradientDeriv H t A (toPair v).2 _ x)]
  ring

variable [T2Space M]

/-- **The adjoint of the term.** -/
theorem inner_transposeTerm (t : ℝ) {A : Form M} (hA : IsConnection A) (p q : PairFields e) :
    ⟪transposeTerm H t hA p, q⟫ = ⟪p, homotopyTerm H t hA q⟫ := by
  set Φ := frameFields e (H.frame t)
  obtain ⟨u, rfl⟩ := Φ.surjective p
  obtain ⟨v, rfl⟩ := Φ.surjective q
  have hskew : mulField (skewVelocity H t) (contMDiff_slice (isSmoothFamily_skewVelocity H) t)
      (Φ u) = Φ (mulField (skewVelocity H t)
        (contMDiff_slice (isSmoothFamily_skewVelocity H) t) u) :=
    FrameFields.ext' <| funext fun x => by simp [Φ, frameFields_apply]
  have hhalf : ⟪mulField (e := e)
      (fun x => ((H.frameVelocity t x).trace / 2) • ContinuousLinearMap.id ℝ imaginaryValues)
      ((contMDiff_half_trace H t).smul contMDiff_const) (Φ u), Φ v⟫ = ⟪Φ u, mulField (e := e)
      (fun x => ((H.frameVelocity t x).trace / 2) • ContinuousLinearMap.id ℝ imaginaryValues)
      ((contMDiff_half_trace H t).smul contMDiff_const) (Φ v)⟫ := by
    simp only [FrameFields.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp [real_inner_smul_left, real_inner_smul_right])
  have h1 := inner_operatorEnd_sub_extendedHessianEnd H t hA u v
  have hA' := isSymmetric_extendedHessianEnd (e := H.frame t) hA u v
  have h0 := isSymmetric_extendedHessianEnd (e := H.frame t) (isConnection_trivial (M := M)) u v
  simp only [LinearMap.sub_apply, inner_sub_left, inner_sub_right] at h1
  simp only [transposeTerm, homotopyTerm, LinearMap.add_apply, LinearMap.sub_apply,
    LinearEquiv.conj_apply_apply, LinearIsometryEquiv.coe_toLinearEquiv,
    ← LinearIsometryEquiv.toLinearEquiv_symm, LinearIsometryEquiv.symm_apply_apply,
    inner_add_left, inner_sub_left, inner_sub_right, hskew, hhalf,
    LinearIsometryEquiv.inner_map_map, Φ] at h1 hA' h0 ⊢
  linarith

variable [ConnectedSpace M] {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t)) {A₀ : Form M} {hA₀ : IsConnection A₀}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}

/-- **The reversed adjoint is a path of order zero**, and is the reversed term where the frame does
not move. -/
theorem exists_reversed_adjoint
    (hB : IsZeroOrderPath hA₀ (fun t => homotopyTerm H t (hA t)) B) :
    ∃ B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsZeroOrderPath hA₀ (fun t => transposeTerm H (-t) (hA (-t))) B' ∧
      (∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) ∧
      ∀ t, -t ∉ Icc (0 : ℝ) 1 → B' t = B (-t) := by
  obtain ⟨S, hS⟩ := exists_isZeroOrderPath_mulField (e := e) hA₀
    (isSmoothFamily_skewVelocity H) (R := 2)
    (fun t ht => by
      rw [skewVelocity_eq_zero H fun h => by linarith [h.1],
        skewVelocity_eq_zero H fun h => by linarith [h.1]])
    fun t ht => by
      rw [skewVelocity_eq_zero H fun h => by linarith [h.2],
        skewVelocity_eq_zero H fun h => by linarith [h.2]]
  obtain ⟨B₁, hB₁⟩ := hB.exists_add hS
  have hK : IsZeroOrderPath hA₀ (fun t => transposeTerm H (-t) (hA (-t)))
      (B₁.compContinuous ⟨fun t => -t, continuous_neg⟩) := hB₁.reverse
  refine ⟨_, hK, fun t p q => ?_, fun t ht => ContinuousLinearMap.ext fun p => ?_⟩
  · induction p, q using Completion.induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih p q =>
      rw [hK.apply_coe, hB.apply_coe, Completion.inner_coe, Completion.inner_coe,
        inner_transposeTerm]
  · induction p using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih p =>
      rw [hK.apply_coe, hB.apply_coe]
      refine congrArg _ ?_
      refine add_eq_left.2 (FrameFields.ext' <| funext fun x => ?_)
      simp [skewVelocity_eq_zero H ht]

end FarTopology.InstantonClosed.Cylinder
