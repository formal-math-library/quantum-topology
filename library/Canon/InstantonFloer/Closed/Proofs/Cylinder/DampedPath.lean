/-
The damping of a moving equation on a path of frames that rests early and late.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyDampedPath
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingSectionTransfer
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingPathReverse

/-!
# Damped moving equations

A damping subtracts its multiple of the projection to the functions from the term of a moving
equation and of its adjoint in reversed time, and moves their limits by its limits times the
projection.  Where the frames rest outside an interval some damping which is zero on it falls from
`2 r` to `-2 r`, so it grows at most at its rate times the trace of their velocity.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_restingDamping`: the damping.
* `FarTopology.InstantonClosed.Cylinder.IsMovingOperator.damp`: the damped equation.
* `FarTopology.InstantonClosed.Cylinder.exists_dampedTerms`: the damped term and its adjoint.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {F : ℝ → OrientedFrame o} {a : ℝ}

/-- Where the frames rest near a time their velocity is zero. -/
theorem pathVelocity_eq_zero_of_rest (hFl : ∀ t, t ≤ -a → F t = F (-a))
    (hFr : ∀ t, a ≤ t → F t = F a) {t : ℝ} (ht : a < |t|) (x : M) : pathVelocity e F t x = 0 := by
  obtain ⟨f, hev⟩ : ∃ f, ∀ᶠ s in 𝓝 t, F s = f := by
    rcases lt_abs.1 ht with h | h
    · exact ⟨F a, (eventually_gt_nhds h).mono fun s hs => hFr s hs.le⟩
    · exact ⟨F (-a), (eventually_lt_nhds (show t < -a by linarith)).mono fun s hs => hFl s hs.le⟩
  have h0 : Matrix.of (fun a b => deriv (fun s => e.transition (F s) x a b) t) = 0 :=
    Matrix.ext fun a b => ((hasDerivAt_const t (e.transition f x a b)).congr_of_eventuallyEq
      (hev.mono fun s hs => by simp only [hs])).deriv
  rw [pathVelocity, h0, Matrix.zero_mul]

/-- A bounded smooth path in rescaled time. -/
theorem IsBddSmooth.comp_const_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {j : ℕ}
    {u : ℝ → X} (hu : IsBddSmooth j u) (c : ℝ) : IsBddSmooth j fun t => u (c * t) := by
  induction j generalizing u with
  | zero =>
    exact ⟨hu.1.comp (continuous_const.mul continuous_id), hu.2.choose,
      fun t => hu.2.choose_spec (c * t)⟩
  | succ j ih =>
    obtain ⟨⟨C, hC⟩, u', hu1, hu'⟩ := hu
    exact ⟨⟨C, fun t => hC (c * t)⟩, _, fun t => (hu1 (c * t)).scomp t
      (((hasDerivAt_id t).const_mul c).congr_deriv (mul_one c)),
      (ih hu').map (c • ContinuousLinearMap.id ℝ X)⟩

/-- **A damping on resting frames**: zero where they move, `2 r` early and `-2 r` late, with a
derivative which is at most its multiple by the trace of the velocity. -/
theorem exists_restingDamping (ha : 0 ≤ a) (hFl : ∀ t, t ≤ -a → F t = F (-a))
    (hFr : ∀ t, a ≤ t → F t = F a) {r : ℝ} (hr : 0 ≤ r) : ∃ d d' : ℝ → ℝ,
      (∀ j, IsBddSmooth j d) ∧ (∀ t, HasDerivAt d (d' t) t) ∧ Continuous d' ∧
      (∀ t x, d' t ≤ d t * (pathVelocity e F t x).trace) ∧ (∀ t, |d t| ≤ 2 * |r|) ∧
      (∀ t, t ≤ -(2 * (a + 1)) → d t = 2 * r) ∧ (∀ t, 2 * (a + 1) ≤ t → d t = -2 * r) ∧
      ∀ t, |t| ≤ a + 1 → d t = 0 := by
  obtain ⟨d', hd'c, hd'⟩ := exists_deriv_windowDamping hr
  have hL : 0 < a + 1 := by linarith
  set c : ℝ := (a + 1)⁻¹ with hc
  have hc0 : 0 ≤ c := (inv_pos.2 hL).le
  have hzero : ∀ t, |t| ≤ a + 1 → windowDamping r (c * t) = 0 := fun t ht => by
    refine windowDamping_eq_zero r (abs_le.1 ?_)
    rw [abs_mul, abs_of_nonneg hc0, hc, inv_mul_le_iff₀ hL, mul_one]
    exact ht
  refine ⟨fun t => windowDamping r (c * t), fun t => c * d' (c * t), fun j => ?_, fun t => ?_,
    by fun_prop, fun t x => ?_, fun t => abs_windowDamping_le r _, fun t ht => ?_, fun t ht => ?_,
    hzero⟩
  · exact (isBddSmooth_windowDamping r j).comp_const_mul c
  · exact (((hd' (c * t)).1).scomp t ((hasDerivAt_id t).const_mul c)).congr_deriv (by simp)
  · have h0 : windowDamping r (c * t) * (pathVelocity e F t x).trace = 0 := by
      rcases le_or_gt |t| (a + 1) with ht | ht
      · rw [hzero t ht, zero_mul]
      · rw [pathVelocity_eq_zero_of_rest hFl hFr (by linarith) x, Matrix.trace_zero, mul_zero]
    rw [h0]
    exact mul_nonpos_of_nonneg_of_nonpos hc0 (hd' _).2
  · refine windowDamping_of_le r ?_
    rw [hc, inv_mul_le_iff₀ hL]
    linarith
  · refine windowDamping_of_ge r ?_
    rw [hc, le_inv_mul_iff₀ hL]
    linarith

/-- Shifting a path and its limit by the same multiple of an element. -/
theorem norm_sub_sub_smul_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x x₀ y J : V}
    {s c C : ℝ} (hx : x = x₀ - s • J) (hs : s = c) (h : ‖x₀ - y‖ ≤ C) :
    ‖x - (y - c • J)‖ ≤ C := by
  rwa [hx, hs, sub_sub_sub_cancel_right]

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]

omit [T2Space M] in
/-- **The damped operator** is the moving equation with the damped term. -/
theorem IsMovingOperator.damp {K : ℝ → End ℝ (PairFields e)} {D : PairPath M → PairPath M}
    (hD : IsMovingOperator e F K D) (d : ℝ → ℝ) :
    IsMovingOperator e F (fun t => K t - d t • (functionEnd : End ℝ (PairFields e)))
      fun u t => D u t - (d t • (u t).1, 0) := fun u t => by
  obtain ⟨z, hz, hzd⟩ := hD u t
  refine ⟨z - d t • functionEnd (smoothField (F t) u t), ?_, fun φ =>
    (hzd φ).congr_deriv (congrArg (⟪·, φ⟫) ?_)⟩
  · simp only [hz, map_sub, map_smul, toPair_functionEnd, toPair_smoothField, Prod.smul_mk,
      smul_zero]
  · rw [show pathPairFields e F u t = frameFields e (F t) (smoothField (F t) u t) from rfl]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul,
      functionEnd_frameFields]
    abel

/-- A path of zero order less a multiple of the projection to the functions. -/
theorem dampedPath_apply {K : ℝ → End ℝ (PairFields e)}
    {X X₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))} {s : ℝ → ℝ}
    (h₀ : IsZeroOrderPath isConnection_trivial K X₀)
    (h : IsZeroOrderPath isConnection_trivial
      (fun t => K t + -s t • (functionEnd : End ℝ (PairFields e))) X) (t : ℝ) :
    X t = X₀ t - s t • (isJetBounded_functionEnd (e := e)).extension := by
  refine ContinuousLinearMap.ext fun y => ?_
  induction y using Completion.induction_on with
  | hp => exact isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
  | ih u =>
    rw [h.apply_coe, sub_apply, smul_apply, IsJetBounded.extension_coe, h₀.apply_coe,
      LinearMap.add_apply, LinearMap.smul_apply, Completion.coe_add, Completion.coe_smul, neg_smul]
    exact (sub_eq_add_neg _ _).symm

/-- **The damped term and its adjoint**, with their limits. -/
theorem exists_dampedTerms {K K' : ℝ → End ℝ (PairFields e)}
    {B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hK : IsZeroOrderPath isConnection_trivial K B)
    (hK' : IsZeroOrderPath isConnection_trivial K' B')
    (hadj : ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫)
    {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {κ C : ℝ} (hκ : 0 < κ)
    (hp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ * t))
    (hm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (κ * t)) {d : ℝ → ℝ}
    (hd : ∀ j, IsBddSmooth j d) {L dm dp : ℝ} (hdm : ∀ t, t ≤ -L → d t = dm)
    (hdp : ∀ t, L ≤ t → d t = dp) :
    ∃ (Bd Bd' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Kd' : ℝ → End ℝ (PairFields e)) (C' κ' : ℝ), 0 < κ' ∧
      IsZeroOrderPath isConnection_trivial
        (fun t => K t - d t • (functionEnd : End ℝ (PairFields e))) Bd ∧
      IsZeroOrderPath isConnection_trivial Kd' Bd' ∧
      (∀ t p q, ⟪Bd' t p, q⟫ = ⟪p, Bd (-t) q⟫) ∧
      (∀ t, 0 ≤ t → ‖Bd t - (Bp - dp • (isJetBounded_functionEnd (e := e)).extension)‖ ≤
        C' * Real.exp (-κ' * t)) ∧
      ∀ t, t ≤ 0 → ‖Bd t - (Bm - dm • (isJetBounded_functionEnd (e := e)).extension)‖ ≤
        C' * Real.exp (κ' * t) := by
  obtain ⟨_, hJ⟩ :=
    (isJetBounded_functionEnd (e := e)).exists_isZeroOrderPath isConnection_trivial
  obtain ⟨_, hJd⟩ := hJ.exists_smul (s := fun t => -d t) fun j => by
    simpa using (hd j).map (-ContinuousLinearMap.id ℝ ℝ)
  obtain ⟨_, hJd'⟩ := hJ.exists_smul (s := fun t => -d (-t)) fun j => by
    simpa using (hd j).comp_neg.map (-ContinuousLinearMap.id ℝ ℝ)
  obtain ⟨Bd, hBd⟩ := hK.exists_add hJd
  obtain ⟨Bd', hBd'⟩ := hK'.exists_add hJd'
  have hv := dampedPath_apply hK hBd
  obtain ⟨C', κ', hκ', hm', hp', -, -⟩ := exists_exp_rates_of_outside Bd (R := max L 0) (C := C) hκ
    (a := Bm - dm • (isJetBounded_functionEnd (e := e)).extension)
    (b := Bp - dp • (isJetBounded_functionEnd (e := e)).extension)
    (fun t ht => norm_sub_sub_smul_le (hv t)
      (hdm t (ht.trans (neg_le_neg (le_max_left L 0))))
      (hm t (ht.trans (neg_nonpos.2 (le_max_right L 0)))))
    fun t ht => norm_sub_sub_smul_le (hv t) (hdp t ((le_max_left L 0).trans ht))
      (hp t ((le_max_right L 0).trans ht))
  refine ⟨Bd, Bd', _, C', κ', hκ', by simpa only [sub_eq_add_neg, neg_smul] using hBd, hBd',
    fun t p q => ?_, hp', hm'⟩
  rw [hv, dampedPath_apply (s := fun t => d (-t)) hK' hBd' t]
  simp only [sub_apply, smul_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hadj, IsJetBounded.inner_extension _ isSymmetric_functionEnd p q]

end FarTopology.InstantonClosed.Cylinder

end
