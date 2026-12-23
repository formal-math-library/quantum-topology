/-
The damped term of interpolating data along a solution, its ends and its bounded solutions.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameOrders
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyDamping
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyMoving
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopySections
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTerm
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTranspose
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingScale

/-!
# The path of the damped term

Along a solution between non-degenerate critical points the damped term is a path of order zero.
Its limits are the terms of the ends less the early and the late value of the damping times the
projection to the functions.
Where those shifted Hessians are injective they have gaps, so bounded solutions of the damped
equation with a section on the right, and those of the reversed homogeneous equation with the
adjoint term, come from decaying sections.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.shiftedEndTerm P π hc p`: the term of a damped end.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_dampedPath`: the path, its rates and limits.
* `FarTopology.InstantonClosed.Cylinder.exists_damped_section`: bounded solutions are sections.
* `FarTopology.InstantonClosed.Cylinder.exists_damped_reversed_section`: so are reversed ones.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

/-- Rates outside a bounded interval bound a bounded path on both half lines and give its
limits. -/
theorem exists_exp_rates_of_outside {E : Type*} [NormedAddCommGroup E] (f : ℝ →ᵇ E) {a b : E}
    {R C κ : ℝ} (hκ : 0 < κ)
    (hm : ∀ t, t ≤ -R → ‖f t - a‖ ≤ C * Real.exp (κ * t))
    (hp : ∀ t, R ≤ t → ‖f t - b‖ ≤ C * Real.exp (-κ * t)) :
    ∃ C' κ' : ℝ, 0 < κ' ∧ (∀ t, t ≤ 0 → ‖f t - a‖ ≤ C' * Real.exp (κ' * t)) ∧
      (∀ t, 0 ≤ t → ‖f t - b‖ ≤ C' * Real.exp (-κ' * t)) ∧
      Tendsto f atBot (𝓝 a) ∧ Tendsto f atTop (𝓝 b) := by
  set D := |C| + (‖f‖ + ‖a‖ + ‖b‖) * Real.exp (κ * R)
  have hCD : C ≤ D := (le_abs_self C).trans (le_add_of_nonneg_right (by positivity))
  have hmid : ∀ {t : ℝ} {c : E}, |t| ≤ R → ‖c‖ ≤ ‖a‖ + ‖b‖ →
      ‖f t - c‖ ≤ D * Real.exp (-κ * |t|) := fun {t c} ht hc => by
    calc ‖f t - c‖ ≤ ‖f‖ + ‖a‖ + ‖b‖ :=
          (norm_sub_le _ _).trans (by linarith [f.norm_coe_le_norm t])
      _ = (‖f‖ + ‖a‖ + ‖b‖) * Real.exp (κ * R) * Real.exp (-(κ * R)) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ D * Real.exp (-κ * |t|) := mul_le_mul (le_add_of_nonneg_left (abs_nonneg C))
          (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (by positivity)
  refine exists_exp_rates f (Dm := D) (Dp := D) (by positivity) (by positivity) hκ hκ
    (fun t ht => ?_) fun t ht => ?_
  · rcases le_total t (-R) with h | h
    · rw [abs_of_nonpos ht, neg_mul_neg]
      exact (hm t h).trans (mul_le_mul_of_nonneg_right hCD (Real.exp_pos _).le)
    · exact hmid (by rw [abs_of_nonpos ht]; linarith) (le_add_of_nonneg_right (norm_nonneg b))
  · rcases le_total R t with h | h
    · rw [abs_of_nonneg (zero_le_one.trans ht)]
      exact (hp t h).trans (mul_le_mul_of_nonneg_right hCD (Real.exp_pos _).le)
    · exact hmid (by rwa [abs_of_nonneg (zero_le_one.trans ht)])
        (le_add_of_nonneg_left (norm_nonneg a))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

variable (P π) in
/-- The term of a damped end: that of the end less `p` times the projection to the functions. -/
def shiftedEndTerm {c : Form M} (hc : IsConnection c) (p : ℝ) :
    Completion (PairFields e) →L[ℝ] Completion (PairFields e) :=
  endTerm P π hc - p • (isJetBounded_functionEnd (e := e)).extension

omit [ConnectedSpace M] in
/-- The term of a damped end on fields. -/
@[simp]
theorem shiftedEndTerm_coe {c : Form M} (hc : IsConnection c) (p : ℝ) (u : PairFields e) :
    shiftedEndTerm P π hc p (u : Completion (PairFields e)) =
      ((extendedHessianEnd isConnection_trivial u - shiftedHessianEnd P π hc p 0 u :
        PairFields e) : Completion (PairFields e)) := by
  simp only [shiftedEndTerm, sub_apply, smul_apply, endTerm_coe, IsJetBounded.extension_coe,
    shiftedHessianEnd, LinearMap.add_apply, LinearMap.smul_apply, zero_smul, add_zero,
    ← Completion.coe_smul, ← Completion.coe_sub, sub_sub]

omit [ConnectedSpace M] in
/-- **The gap of a damped end** without kernel. -/
theorem exists_isEndGap_shiftedEndTerm {c : Form M} (hc : IsConnection c)
    (hnd : IsNondegenerate P π c) {p : ℝ}
    (hinj : Function.Injective (shiftedHessianEnd P π hc p 0)) :
    ∃ μ, IsEndGap toCompletion
      (-(toCompletion ∘ₗ extendedHessianEnd (e := e) isConnection_trivial))
      (shiftedEndTerm P π hc p) μ := by
  obtain ⟨Bc, hBc, hBs, ι, b, ev, lam, hb, hAe, h0, hfin⟩ :=
    exists_shiftedEnd P π isConnection_trivial hc hnd p 0 hinj
  obtain rfl : Bc = shiftedEndTerm P π hc p := ContinuousLinearMap.ext fun x => by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
    | ih u => rw [hBc, shiftedEndTerm_coe]
  obtain ⟨μ, hμ, hgap⟩ := exists_gap h0 hfin
  refine ⟨μ, ?_⟩
  simpa using isEndGap_of_eigenbasis hb hAe (fun φ ψ => by
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply, inner_neg_left,
      inner_neg_right, Completion.inner_coe,
      isSymmetric_extendedHessianEnd isConnection_trivial φ ψ]) hBs hfin hμ 0
    fun k => by simpa using hgap k

omit [T2Space M] [ConnectedSpace M] in
/-- The extension of the projection to the functions commutes with the change of frame. -/
theorem completionConj_functionEnd :
    completionConj e e' (isJetBounded_functionEnd (e := e')).extension =
      (isJetBounded_functionEnd (e := e)).extension := by
  refine ContinuousLinearMap.ext fun x => ?_
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
  | ih u =>
    obtain ⟨w, rfl⟩ := (frameFields e e').surjective u
    rw [completionConj_apply, ← completionCongr_coe, LinearIsometryEquiv.symm_apply_apply,
      IsJetBounded.extension_coe, completionCongr_coe, completionCongr_coe,
      IsJetBounded.extension_coe, functionEnd_frameFields]

omit [ConnectedSpace M] in
/-- The moved term of a damped end. -/
theorem movedTerm_shiftedEndTerm {c : Form M} (hc : IsConnection c) (p : ℝ) :
    movedTerm e e' isConnection_trivial (shiftedEndTerm P' π' hc p) =
      movedTerm e e' isConnection_trivial (endTerm P' π' hc) -
        p • (isJetBounded_functionEnd (e := e)).extension := by
  rw [movedTerm_trivial, movedTerm_trivial, shiftedEndTerm, map_sub, map_smul,
    completionConj_functionEnd]

variable (H : Homotopy P π P' π') {α β : Form M} {A : ℝ → Form M} {d : ℝ → ℝ} {dm dp : ℝ}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}

omit [ConnectedSpace M] in
/-- The damped operator is a moving equation. -/
theorem isMovingOperator_damped (hA : ∀ t, IsConnection (A t)) (d : ℝ → ℝ) :
    IsMovingOperator e H.frame (fun t => dampedTerm H d t (hA t))
      fun u t => H.linearizedOperator A u t - (d t • (u t).1, 0) := fun u t => by
  obtain ⟨z, hz, hzd⟩ := isMovingOperator_linearizedOperator H hA u t
  refine ⟨z - d t • functionEnd (smoothField (H.frame t) u t), ?_, fun φ =>
    (hzd φ).congr_deriv (congrArg (⟪·, φ⟫) ?_)⟩
  · simp only [hz, map_sub, map_smul, toPair_functionEnd, toPair_smoothField, Prod.smul_mk,
      smul_zero]
  · rw [show pathPairFields e H.frame u t =
      frameFields e (H.frame t) (smoothField (H.frame t) u t) from rfl]
    simp only [dampedTerm, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul,
      functionEnd_frameFields]
    abel

omit [T2Space M] [ConnectedSpace M] in
/-- The extension of the damped term is that of the term less the damping of the functions. -/
theorem eq_sub_of_coe_dampedTerm {t : ℝ} {A : Form M} (hA : IsConnection A)
    {X X₀ : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hX : ∀ u : PairFields e, X u = (dampedTerm H d t hA u : Completion (PairFields e)))
    (hX₀ : ∀ u : PairFields e, X₀ u = (homotopyTerm H t hA u : Completion (PairFields e))) :
    X = X₀ - d t • (isJetBounded_functionEnd (e := e)).extension := by
  refine ContinuousLinearMap.ext fun x => ?_
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
  | ih u =>
    simp only [hX, hX₀, dampedTerm, sub_apply, smul_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, IsJetBounded.extension_coe, Completion.coe_sub, Completion.coe_smul]

/-- **The path of the damped term** tends exponentially to the terms of the damped ends, the
second moved to the first frame. -/
theorem exists_dampedPath (hflow : H.IsFlowLine α β A) (hα : IsConnection α) (hβ : IsConnection β)
    (hd : ∀ j, IsBddSmooth j d) (hdm : ∀ t, t ≤ -2 → d t = dm) (hdp : ∀ t, 2 ≤ t → d t = dp) :
    ∃ (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) (C κ : ℝ), 0 < κ ∧
      IsZeroOrderPath isConnection_trivial (fun t => dampedTerm H d t (hflow.1 t)) B ∧
      (∀ t, t ≤ 0 → ‖B t - shiftedEndTerm P π hα dm‖ ≤ C * Real.exp (κ * t)) ∧
      (∀ t, 0 ≤ t → ‖B t - movedTerm e e' isConnection_trivial
          (shiftedEndTerm P' π' hβ dp)‖ ≤ C * Real.exp (-κ * t)) ∧
      Tendsto B atBot (𝓝 (shiftedEndTerm P π hα dm)) ∧
      Tendsto B atTop
        (𝓝 (movedTerm e e' isConnection_trivial (shiftedEndTerm P' π' hβ dp))) := by
  obtain ⟨B₀, C, κ, hκ, hB₀, hm, hp, -, -⟩ := exists_homotopyPath H α β hflow hα hβ
  obtain ⟨_, hJ⟩ :=
    (isJetBounded_functionEnd (e := e)).exists_isZeroOrderPath isConnection_trivial
  obtain ⟨_, hJs⟩ := hJ.exists_smul (s := fun t => -d t) fun j => by
    simpa using (hd j).map (-ContinuousLinearMap.id ℝ ℝ)
  obtain ⟨B, hB'⟩ := hB₀.exists_add hJs
  have hB : IsZeroOrderPath isConnection_trivial (fun t => dampedTerm H d t (hflow.1 t)) B := by
    convert hB' using 1
    funext t
    rw [dampedTerm, neg_smul, sub_eq_add_neg]
  have hval := fun t => eq_sub_of_coe_dampedTerm H (hflow.1 t) (hB.apply_coe t) (hB₀.apply_coe t)
  obtain ⟨C', κ', hκ', h⟩ := exists_exp_rates_of_outside B (R := 2) (C := C) hκ
    (a := shiftedEndTerm P π hα dm)
    (b := movedTerm e e' isConnection_trivial (shiftedEndTerm P' π' hβ dp))
    (fun t ht => by
      rw [hval, hdm t ht, shiftedEndTerm, sub_sub_sub_cancel_right]
      exact hm t (by linarith))
    fun t ht => by
      rw [hval, hdp t ht, movedTerm_shiftedEndTerm, sub_sub_sub_cancel_right]
      exact hp t (by linarith)
  exact ⟨B, C', κ', hκ', hB, h⟩

variable (hflow : H.IsFlowLine α β A)
  (hB : IsZeroOrderPath isConnection_trivial (fun t => dampedTerm H d t (hflow.1 t)) B)
  {hα : IsConnection α} {hβ : IsConnection β} {C κ : ℝ} (hκ : 0 < κ)
  (hm : ∀ t, t ≤ 0 → ‖B t - shiftedEndTerm P π hα dm‖ ≤ C * Real.exp (κ * t))
  (hp : ∀ t, 0 ≤ t → ‖B t - movedTerm e e' isConnection_trivial
    (shiftedEndTerm P' π' hβ dp)‖ ≤ C * Real.exp (-κ * t))
  (hαn : IsNondegenerate P π α) (hβn : IsNondegenerate P' π' β)
  (hαi : Function.Injective (shiftedHessianEnd P π hα dm 0))
  (hβi : Function.Injective (shiftedHessianEnd P' π' hβ dp 0))

include hαn hβn hαi hβi in
omit [ConnectedSpace M] in
/-- The moving Hessian has gaps at both damped ends. -/
theorem exists_isEndGap_dampedEnds :
    ∃ μp μm : ℝ,
      IsEndGap toCompletion (movingHessian e H.frame 1)
          (movedTerm e e' isConnection_trivial (shiftedEndTerm P' π' hβ dp)) μp ∧
        IsEndGap toCompletion (movingHessian e H.frame (-1))
          (shiftedEndTerm P π hα dm) μm := by
  obtain ⟨μp, hμp⟩ := exists_isEndGap_shiftedEndTerm hβ hβn hβi
  obtain ⟨μm, hμm⟩ := exists_isEndGap_shiftedEndTerm hα hαn hαi
  refine ⟨μp, μm,
    isEndGap_movingHessian e e' isConnection_trivial (H.frame_right 1 le_rfl) hμp, ?_⟩
  rwa [movingHessian, H.frame_left (-1) (by norm_num), frameHessian_self]

include hflow hB hκ hm hp hαn hβn hαi hβi in
/-- **Bounded solutions of the damped equation are decaying sections.** -/
theorem exists_damped_section {g : smoothPaths M} (hg : (g : PairPath M) ∈ sections e)
    {x : ℝ →ᵇ Completion (PairFields e)}
    (hx : IsWeakPath toCompletion (movingHessian e H.frame) B
      (fun t => (movingField H g t : Completion (PairFields e))) x) :
    ∃ u : smoothPaths M, (u : PairPath M) ∈ sections e ∧
      (∀ t, H.linearizedOperator A (u : PairPath M) t -
        (d t • ((u : PairPath M) t).1, 0) = (g : PairPath M) t) ∧
      ∀ t, (movingField H u t : Completion (PairFields e)) = x t := by
  obtain ⟨As, hAs, hAj, -⟩ := exists_orderPaths H.frame H.smooth_frame (frame_eq_clamp H)
  obtain ⟨μp, μm, hgp, hgm⟩ := exists_isEndGap_dampedEnds H hαn hβn hαi hβi
  obtain ⟨u, hu, hDu, hux⟩ := (isMovingOperator_damped H hflow.1 d).exists_sections_eq
    H.smooth_frame (a := 1)
    (fun t ht => by rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]) hAs hAj
    (exists_eigenScale_movingHessian H.frame) hB hκ hp hm hgp hgm hg x hx
  exact ⟨u, hu, congrFun hDu, hux⟩

include hflow hB hκ hm hp in
/-- The adjoint of the damped term in reversed time is a path of order zero with the ends of the
path interchanged. -/
theorem exists_damped_reversedPath (hd : ∀ j, IsBddSmooth j d)
    {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hadj : ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) :
    ∃ (K : ℝ → End ℝ (PairFields e)) (C' κ' : ℝ), 0 < κ' ∧
      IsZeroOrderPath isConnection_trivial K B' ∧
      (∀ t, t ≤ 0 → ‖B' t - movedTerm e e' isConnection_trivial
        (shiftedEndTerm P' π' hβ dp)‖ ≤ C' * Real.exp (κ' * t)) ∧
      ∀ t, 0 ≤ t → ‖B' t - shiftedEndTerm P π hα dm‖ ≤ C' * Real.exp (-κ' * t) := by
  obtain ⟨B₀, hB₀⟩ := exists_isZeroOrderPath_homotopyTerm H hflow.1 hflow.2.1 hflow.2.2.2.1
    hflow.2.2.2.2 hα hβ
  obtain ⟨B₁, hB₁, hadj₁, hB₁eq⟩ := exists_reversed_adjoint H hflow.1 hB₀
  obtain ⟨_, hJ⟩ :=
    (isJetBounded_functionEnd (e := e)).exists_isZeroOrderPath isConnection_trivial
  obtain ⟨_, hJs⟩ := hJ.exists_smul (s := fun t => -d (-t)) fun j => by
    simpa using (hd j).comp_neg.map (-ContinuousLinearMap.id ℝ ℝ)
  obtain ⟨B'', hB''⟩ := hB₁.exists_add hJs
  have hval := fun t =>
    eq_sub_of_coe_dampedTerm H (hflow.1 t) (hB.apply_coe t) (hB₀.apply_coe t)
  have hval'' : ∀ t, B'' t =
      B₁ t - d (-t) • (isJetBounded_functionEnd (e := e)).extension := fun t => by
    refine ContinuousLinearMap.ext fun y => ?_
    induction y using Completion.induction_on with
    | hp => exact isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
    | ih u =>
      rw [sub_apply, smul_apply, hB''.apply_coe, hB₁.apply_coe, IsJetBounded.extension_coe,
        LinearMap.add_apply, LinearMap.smul_apply, neg_smul, Completion.coe_add,
        Completion.coe_neg, Completion.coe_smul, sub_eq_add_neg]
  obtain rfl : B'' = B' := BoundedContinuousFunction.ext fun t => ContinuousLinearMap.ext fun p =>
    ext_inner_right ℝ fun q => by
      rw [hadj, hval'', hval]
      simp only [sub_apply, smul_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, hadj₁, IsJetBounded.inner_extension _ isSymmetric_functionEnd p q]
  have heq : ∀ t : ℝ, 2 ≤ |t| → B'' t = B (-t) := fun t ht => by
    rw [hval'', hval, hB₁eq t fun h => by
      have h2 : |t| ≤ 1 := abs_le.2 ⟨by linarith [h.2], by linarith [h.1]⟩
      linarith]
  obtain ⟨C', κ', hκ', hm', hp', -, -⟩ := exists_exp_rates_of_outside B'' (R := 2) (C := C) hκ
    (a := movedTerm e e' isConnection_trivial (shiftedEndTerm P' π' hβ dp))
    (b := shiftedEndTerm P π hα dm)
    (fun t ht => by
      rw [heq t (le_abs.2 (.inr (by linarith)))]
      exact (hp (-t) (by linarith)).trans_eq (by rw [neg_mul_neg]))
    fun t ht => by
      rw [heq t (le_abs.2 (.inl ht))]
      exact (hm (-t) (by linarith)).trans_eq (by rw [mul_neg, ← neg_mul])
  exact ⟨_, C', κ', hκ', hB'', hm', hp'⟩

include hflow hB hκ hm hp hαn hβn hαi hβi in
/-- **Bounded solutions of the reversed equation are decaying sections reversed in time.** -/
theorem exists_damped_reversed_section (hd : ∀ j, IsBddSmooth j d)
    {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hadj : ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) {x : ℝ →ᵇ Completion (PairFields e)}
    (hx : IsWeakPath toCompletion (fun t => movingHessian e H.frame (-t)) B' 0 x) :
    ∃ c : smoothPaths M, (c : PairPath M) ∈ sections e ∧
      ∀ t, (smoothField e c t : Completion (PairFields e)) = x (-t) := by
  obtain ⟨K, C', κ', hκ', hK, hm', hp'⟩ := exists_damped_reversedPath H hflow hB hκ hm hp hd hadj
  obtain ⟨μp, μm, hgp, hgm⟩ := exists_isEndGap_dampedEnds H hαn hβn hαi hβi
  exact exists_sections_eq_reversed H hK hκ' hp' hm' hgm hgp hx

end FarTopology.InstantonClosed.Cylinder

end
