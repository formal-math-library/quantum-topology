/-
Bumps of forms are values of the derivative of the moving model map up to rows of functions.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingDirections
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingVelocityReduction
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingVelocityTangent
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityTargets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.RangeDense

/-!
# Bump targets of the moving model

A bump in the time with no weighted total has a compactly supported primitive.  A weighted path
which solves the linearised equation in the forms up to a direction for this primitive is a
tangent vector without row of the early end whose row of paths has the bump as forms.  A step to a
field at the late end has a row of paths vanishing at both ends whose weighted total is the value
of the late linearised equation at that field.  So a closed subspace with the range, the directions
and the rows of functions has all bumps of forms where those late values are all forms.

## Main results

* `FarTopology.InstantonClosed.MovingVelocityModel.exists_tangent_of_fields`: paths as tangents.
* `FarTopology.InstantonClosed.MovingVelocityModel.formRow_eq_of_fields`: their forms.
* `FarTopology.InstantonClosed.MovingVelocityModel.exists_formTarget_mem`: the bumps.
-/

open Set Module Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

section Abstract

/-- A function of compact support without integral has a primitive of compact support. -/
theorem exists_compactPrimitive {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (h0 : ∫ t, g t = 0) :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ HasCompactSupport k ∧ ∀ t, HasDerivAt k (g t) t := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set k : ℝ → ℝ := fun t => ∫ y in Iic t, g y
  have hi := hg.continuous.integrable_of_hasCompactSupport hc (μ := volume)
  have hout : ∀ y, R < |y| → g y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun hm => by
    have h := hR hm
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h
    linarith
  have hk : ∀ t, HasDerivAt k (g t) t := fun t => by
    have h : k = fun s => k t + ∫ y in t..s, g y := funext fun s => by
      simp only [k]
      rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,
        add_sub_cancel]
    rw [h]
    exact (intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable _ _)
      (hg.continuous.stronglyMeasurableAtFilter _ _) hg.continuous.continuousAt).const_add _
  refine ⟨k, contDiff_infty_iff_deriv.2
    ⟨fun t => (hk t).differentiableAt, by rwa [funext fun t => (hk t).deriv]⟩,
    HasCompactSupport.intro (isCompact_Icc (a := -|R|) (b := |R|)) fun t ht => ?_, hk⟩
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with ht | ht
  · exact setIntegral_eq_zero_of_forall_eq_zero fun y hy => hout y
      (by linarith [le_abs_self R, neg_le_abs y, mem_Iic.1 hy])
  · refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => hout y ?_).trans h0
    linarith [le_abs_self R, le_abs_self y, not_le.1 (fun h => hy (mem_Iic.2 h))]

/-- The product of a bounded function of the time and a vector as a path, linear in the vector. -/
theorem exists_bumpPath {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {χ : ℝ → ℝ}
    (hχ : Continuous χ) {C : ℝ} (hC : ∀ t, |χ t| ≤ C) :
    ∃ S : H →L[ℝ] ℝ →ᵇ H, ∀ y t, S y t = χ t • y := by
  refine ⟨LinearMap.mkContinuous
    { toFun := fun y => BoundedContinuousFunction.ofNormedAddCommGroup (fun t => χ t • y)
        (hχ.smul continuous_const) (C * ‖y‖) fun t => by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _)
      map_add' := fun y z => BoundedContinuousFunction.ext fun t => by simp
      map_smul' := fun c y => BoundedContinuousFunction.ext fun t => by simp [smul_comm c] }
    C fun y => ?_, fun y t => rfl⟩
  exact (BoundedContinuousFunction.norm_le
    (mul_nonneg ((abs_nonneg _).trans (hC 0)) (norm_nonneg _))).2 fun t => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk,
        BoundedContinuousFunction.coe_ofNormedAddCommGroup, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _)

/-- The limit of a primitive which converges is linear and continuous. -/
theorem exists_totalMap {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : (ℝ →ᵇ H) →L[ℝ] ℝ →ᵇ H) (hJ : ∀ f, ∃ l, Tendsto (J f) atTop (𝓝 l)) :
    ∃ I : (ℝ →ᵇ H) →L[ℝ] H, ∀ f, Tendsto (J f) atTop (𝓝 (I f)) := by
  choose l hl using hJ
  refine ⟨LinearMap.mkContinuous { toFun := l, map_add' := fun f g => ?_, map_smul' := fun c f => ?_ }
    ‖J‖ fun f => ?_, hl⟩
  · refine tendsto_nhds_unique (hl _) ?_
    rw [map_add]
    exact (hl f).add (hl g)
  · refine tendsto_nhds_unique (hl _) ?_
    rw [map_smul]
    exact (hl f).const_smul c
  · exact le_of_tendsto (hl f).norm (.of_forall fun t =>
      ((J f).norm_coe_le_norm t).trans (J.le_opNorm f))

/-- The paths with values in the image of a projection, less their total times a bump of total
one, carry every vanishing path into a closed subspace which has all such products with bumps of
total zero. -/
theorem vanishingPaths_le_comap_centred {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {D : Set H} (hD : Dense D) (P : H →L[ℝ] H)
    {I : (ℝ →ᵇ H) →L[ℝ] H} {S : H →L[ℝ] ℝ →ᵇ H} {μ χ : ℝ → ℝ} (hμ : Continuous μ)
    (hI : ∀ (f : ℝ →ᵇ H) (ρ : ℝ → ℝ) (y : H),
      (∀ t, f t = ρ t • y) → I f = (∫ t, μ t * ρ t) • y)
    (hS : ∀ y t, S y t = χ t • y) (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (h1 : ∫ t, μ t * χ t = 1) {W : Submodule ℝ ((ℝ →ᵇ H) × Y)}
    (hW : IsClosed (W : Set ((ℝ →ᵇ H) × Y)))
    (hzero : ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ → ∫ t, μ t * ρ t = 0 →
      ∀ v ∈ D, ∃ f : ℝ →ᵇ H, (∀ t, f t = ρ t • P v) ∧ (f, (0 : Y)) ∈ W)
    {Pc : (ℝ →ᵇ H) →L[ℝ] ℝ →ᵇ H} (hPc : ∀ f t, Pc f t = P (f t))
    {f : ℝ →ᵇ H} (hf : f ∈ vanishingPaths H) : (Pc f - S (I (Pc f)), (0 : Y)) ∈ W := by
  set L : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) × Y :=
    (ContinuousLinearMap.inl ℝ _ _).comp (Pc - (S.comp I).comp Pc)
  refine (?_ : vanishingPaths H ≤ W.comap L.toLinearMap) hf
  refine vanishingPaths_le_of_forall_smul_mem hD (hW.preimage L.continuous) fun ρ hρ hρs v hv => ?_
  obtain ⟨C, hC⟩ := hρs.exists_bound_of_continuous hρ.continuous
  obtain ⟨S', hS'⟩ := exists_bumpPath (H := H) hρ.continuous
    (fun t => by simpa [Real.norm_eq_abs] using hC t)
  refine ⟨S' v, ?_, hS' v⟩
  have hint : ∀ ρ' : ℝ → ℝ, ContDiff ℝ ∞ ρ' → HasCompactSupport ρ' →
      Integrable fun t => μ t * ρ' t := fun ρ' h h' =>
    (hμ.mul h.continuous).integrable_of_hasCompactSupport h'.mul_left
  set a := ∫ t, μ t * ρ t with ha
  obtain ⟨g, hg, hgW⟩ := hzero (fun t => ρ t - a * χ t) (hρ.sub (contDiff_const.mul hχ))
    (hρs.sub hs.mul_left) (by
      simp only [mul_sub, mul_left_comm _ a]
      rw [integral_sub (hint ρ hρ hρs) ((hint χ hχ hs).const_mul a), integral_const_mul, h1,
        mul_one, ← ha, sub_self]) v hv
  show L (S' v) ∈ W
  convert hgW using 1
  have hPS : ∀ t, Pc (S' v) t = ρ t • P v := fun t => by simp [hPc, hS']
  refine Prod.ext (BoundedContinuousFunction.ext fun t => ?_) rfl
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, _root_.sub_apply,
    BoundedContinuousFunction.coe_sub, Pi.sub_apply, hS, hPS, hg, hI _ ρ _ hPS, ← ha, sub_smul,
    smul_smul, mul_comm a]

/-- An inverse weight and the weight cancel. -/
theorem exp_neg_smul_exp_smul {H : Type*} [AddCommGroup H] [Module ℝ H] (a : ℝ) (x : H) :
    Real.exp (-a) • Real.exp a • x = x := by
  rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

/-- A weight and its inverse cancel. -/
theorem exp_smul_exp_neg_smul {H : Type*} [AddCommGroup H] [Module ℝ H] (a : ℝ) (x : H) :
    Real.exp a • Real.exp (-a) • x = x := by
  rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

/-- Two paths with the same velocity and the same start are equal. -/
theorem eq_of_hasDerivAt_of_tendsto_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f g d : ℝ → H} (hf : ∀ t, HasDerivAt f (d t) t) (hg : ∀ t, HasDerivAt g (d t) t)
    (hf0 : Tendsto f atBot (𝓝 0)) (hg0 : Tendsto g atBot (𝓝 0)) (t : ℝ) : f t = g t := by
  have hd : ∀ s, HasDerivAt (fun a => f a - g a) 0 s := fun s =>
    ((hf s).sub (hg s)).congr_deriv (sub_self _)
  have h := hf0.sub hg0
  rw [sub_zero] at h
  exact sub_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds.congr fun s =>
    is_const_of_deriv_eq_zero (fun a => (hd a).differentiableAt) (fun a => (hd a).deriv) t s) h)

/-- The value with an eventually zero velocity and a point term tending to zero vanishes at both
ends. -/
theorem mem_vanishingPaths_of_terms {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N K : ℝ →ᵇ (H →L[ℝ] H)} (hK : Tendsto (⇑K) (atTop ⊔ atBot) (𝓝 0)) {f a v p : ℝ →ᵇ H}
    (hf : f = a + mulOp N v + mulOp K p) {T : ℝ} (ha : ∀ t, T < |t| → a t = 0)
    (hv : ∀ t, T < |t| → v t = 0) : f ∈ vanishingPaths H := by
  have h : Tendsto (⇑f) (atTop ⊔ atBot) (𝓝 0) := by
    have h0 := squeeze_zero_norm (fun t => ((K t).le_opNorm (p t)).trans
      (mul_le_mul_of_nonneg_left (p.norm_coe_le_norm t) (norm_nonneg _)))
      ((congrArg (fun z => Tendsto (fun t => ‖K t‖ * ‖p‖) (atTop ⊔ atBot) (𝓝 z)) (zero_mul ‖p‖)).mp
        ((tendsto_zero_iff_norm_tendsto_zero.1 hK).mul_const ‖p‖))
    have hbig : ∀ᶠ t : ℝ in atTop ⊔ atBot, T < |t| := eventually_sup.2
      ⟨(eventually_gt_atTop T).mono fun t ht => ht.trans_le (le_abs_self t),
        (eventually_lt_atBot (-T)).mono fun t ht => by linarith [neg_le_abs t]⟩
    refine h0.congr' ?_
    filter_upwards [hbig] with t ht
    simp [hf, ha t ht, hv t ht]
  exact tendsto_sup.1 h

/-- The velocity of the step vanishes outside `[-1, 1]`. -/
theorem deriv_smoothTransition_eq_zero {t : ℝ} (ht : 1 < |t|) :
    deriv Real.smoothTransition t = 0 := by
  rcases lt_abs.1 ht with h | h
  · refine (Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)) ?_).trans (deriv_const _ _)
    filter_upwards [eventually_gt_nhds h] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le
  · refine (Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) ?_).trans (deriv_const _ _)
    filter_upwards [eventually_lt_nhds (show t < 0 by linarith)] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy.le

/-- The weight is continuous. -/
theorem continuous_exp_neg_weightLog (r : ℝ) : Continuous fun t => Real.exp (-weightLog r t) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_weightLog r t).neg.exp.continuousAt

/-- There is a bump of weighted total one. -/
theorem exists_bump_total_one {μ : ℝ → ℝ} (hμ : Continuous μ) (h0 : ∀ t, 0 < μ t) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ ∫ t, μ t * χ t = 1 := by
  let b : ContDiffBump (0 : ℝ) := default
  have ha : 0 < ∫ t, μ t * b t := integral_pos_of_integrable_nonneg_nonzero
    (x := 0) (hμ.mul b.continuous)
    ((hμ.mul b.continuous).integrable_of_hasCompactSupport b.hasCompactSupport.mul_left)
    (fun t => mul_nonneg (h0 t).le b.nonneg)
    (by simp [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), (h0 0).ne'])
  refine ⟨fun t => (∫ t, μ t * b t)⁻¹ * b t, contDiff_const.mul b.contDiff,
    b.hasCompactSupport.mul_left, ?_⟩
  simp only [mul_left_comm (μ _)]
  rw [integral_const_mul, inv_mul_cancel₀ ha.ne']

/-- Products with bumps of total zero and with one of total one give all products with bumps. -/
theorem exists_mem_of_total_one {H Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [AddCommGroup Y] [Module ℝ Y] {W : Submodule ℝ ((ℝ →ᵇ H) × Y)} {μ χ₁ : ℝ → ℝ}
    (hμ : Continuous μ) (hχ₁ : ContDiff ℝ ∞ χ₁) (hs₁ : HasCompactSupport χ₁)
    (h1 : ∫ t, μ t * χ₁ t = 1) {v : H}
    (hzero : ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ → ∫ t, μ t * ρ t = 0 →
      ∃ f : ℝ →ᵇ H, (∀ t, f t = ρ t • v) ∧ (f, (0 : Y)) ∈ W)
    (hone : ∃ f : ℝ →ᵇ H, (∀ t, f t = χ₁ t • -v) ∧ (f, (0 : Y)) ∈ W)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ f : ℝ →ᵇ H, (∀ t, f t = χ t • v) ∧ (f, (0 : Y)) ∈ W := by
  obtain ⟨f₁, hf₁, hf₁W⟩ := hone
  obtain ⟨k, hk⟩ : ∃ k, k = ∫ t, μ t * χ t := ⟨_, rfl⟩
  have hint : ∀ ρ' : ℝ → ℝ, ContDiff ℝ ∞ ρ' → HasCompactSupport ρ' →
      Integrable fun t => μ t * ρ' t := fun ρ' h h' =>
    (hμ.mul h.continuous).integrable_of_hasCompactSupport h'.mul_left
  obtain ⟨f₀, hf₀, hf₀W⟩ := hzero (fun t => χ t - k * χ₁ t) (hχ.sub (contDiff_const.mul hχ₁))
    (hc.sub hs₁.mul_left) (by
      simp only [mul_sub, mul_left_comm _ k]
      rw [integral_sub (hint χ hχ hc) ((hint χ₁ hχ₁ hs₁).const_mul k), integral_const_mul, h1,
        mul_one, ← hk, sub_self])
  refine ⟨f₀ - k • f₁, fun t => ?_, by simpa using W.sub_mem hf₀W (W.smul_mem k hf₁W)⟩
  simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, BoundedContinuousFunction.coe_smul,
    hf₀, hf₁]
  module

end Abstract

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {F : ℝ → OrientedFrame o} {hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b}
  {G : X → ℝ → Form M → Form M} {hG : ∀ q t b, IsConnection b → IsConnection (G q t b)}
  {α : Form M} {hα : IsConnection α} {r R : ℝ}

omit [ConnectedSpace M] in
/-- A product of a smooth function of compact support and a field is a bounded smooth path. -/
theorem isBddFieldPath_bump {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hs : HasCompactSupport c)
    (v : PairFields e) : IsBddFieldPath (trivialScale e) fun t => c t • v :=
  isBddFieldPath_smul (hA₀ := isConnection_trivial) (isBddSmooth_of_hasCompactSupport hc hs)
    fun _ j => isBddSmooth_const _ j

/-- The velocity of a path bounded with a piecewise linear weight is bounded with each smaller
weight. -/
theorem exists_weightedVelocity_fields {p : ℝ → PairFields e} {s : ℝ} (hr0 : 0 ≤ r) (hrs : r ≤ s)
    (hp : IsBddFieldPath (trivialScale e) fun t => Real.exp (weightExponent (-s) s t) • p t) :
    ∃ v : ℝ → PairFields e,
      (∀ n t, HasDerivAt (fun y => (trivialScale e).embed n (p y))
        ((trivialScale e).embed n (v t)) t) ∧
      IsBddFieldPath (trivialScale e) fun t => Real.exp (weightLog r t) • v t := by
  obtain ⟨q, hq, hqd, -⟩ := hp.exists_deriv _ (exists_jetNorm_le_extendedHessian _)
  set f := weightExponent (-s) s
  have hf : ∀ t, HasDerivAt f (deriv f t) t := fun t =>
    ((contDiff_weightExponent (-s) s).differentiable (by simp) t).hasDerivAt
  refine ⟨fun t => Real.exp (-f t) • (q t - deriv f t • (Real.exp (f t) • p t)), fun n t => ?_, ?_⟩
  · have he : HasDerivAt (fun y => Real.exp (-f y)) (Real.exp (-f t) * -deriv f t) t :=
      (hf t).fun_neg.exp
    have h := HasDerivAt.fun_smul he (hqd n t)
    refine (h.congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_deriv ?_
    · show _ = Real.exp (-f y) • _
      rw [map_smul, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    · simp only [map_smul, map_sub]
      module
  · obtain ⟨C, hC⟩ := exists_weightLog_sub_le hr0 hrs
    convert isBddFieldPath_smul (hA₀ := isConnection_trivial)
      (c := fun t => Real.exp (weightLog r t - f t))
      (fun j => isBddSmooth_exp (fun t => (hasDerivAt_weightLog r t).fun_sub (hf t))
        (fun i => ((isBddSmooth_tanh i).map (ContinuousLinearMap.mul ℝ ℝ r)).sub
          (isBddSmooth_deriv_weightExponent (-s) s i)) hC j)
      (isBddFieldPath_sub hq (isBddFieldPath_smul (hA₀ := isConnection_trivial)
        (isBddSmooth_deriv_weightExponent (-s) s) hp)) using 2 with t
    rw [smul_smul, ← Real.exp_add, ← sub_eq_add_neg (weightLog r t)]

omit [ConnectedSpace M] in
/-- The fields of a step move with its velocity. -/
theorem hasDerivAt_embed_step (pp : PairFields e) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun y => (trivialScale e).embed n (Real.smoothTransition y • pp))
      ((trivialScale e).embed n (deriv Real.smoothTransition t • pp)) t := by
  simp only [map_smul]
  exact ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) t).hasDerivAt.smul_const _

omit [ConnectedSpace M] in
/-- The velocity of a step is weighted bounded smooth. -/
theorem isBddFieldPath_step_velocity (r : ℝ) (pp : PairFields e) :
    IsBddFieldPath (trivialScale e)
      fun t => Real.exp (weightLog r t) • deriv Real.smoothTransition t • pp := by
  simp only [smul_smul]
  exact isBddFieldPath_bump
    ((contDiff_const.mul (Real.contDiff_cosh.log fun t => (Real.cosh_pos t).ne')).exp.mul
      (contDiff_infty_iff_deriv.1 Real.smoothTransition.contDiff).2)
    (HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun t ht =>
      deriv_smoothTransition_eq_zero (not_le.1 fun h => ht (abs_le.1 h))).mul_left pp

omit [ConnectedSpace M] in
/-- The fields of a step are bounded. -/
theorem exists_bound_embed_step (pp : PairFields e) :
    ∃ C, ∀ t, ‖(trivialScale e).embed 3 (Real.smoothTransition t • pp)‖ ≤ C :=
  ⟨‖(trivialScale e).embed 3 pp‖, fun t => by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)⟩

omit [ConnectedSpace M] in
/-- The fields of a step start at zero. -/
theorem tendsto_embed_step (pp : PairFields e) :
    Tendsto (fun t => (trivialScale e).embed 2 (Real.smoothTransition t • pp)) atBot (𝓝 0) :=
  tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono fun t ht => by
    simp only [Real.smoothTransition.zero_of_nonpos ht, zero_smul, map_zero])

/-- A bump without weighted total has the primitive times a form as a weighted path. -/
theorem exists_primitiveTarget (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R) (s r : ℝ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (h0 : ∫ t, Real.exp (-weightLog r t) * χ t = 0) {u₀ : PairFields e}
    (hu₀ : formPart u₀ = u₀) :
    ∃ (k : ℝ → ℝ) (g : smoothPaths M),
      (∀ t, HasDerivAt k (Real.exp (-weightLog r t) * χ t) t) ∧
      (∀ t, (trivialScale e).embed 2 (formPart (pathPairFields e F g t)) =
        k t • (trivialScale e).embed 2 u₀) ∧
      IsBddPairPath e fun t => Real.exp (weightExponent (-s) s t) • (g : PairPath M) t := by
  obtain ⟨k, hk, hks, hkd⟩ := exists_compactPrimitive
    (((contDiff_const.mul (Real.contDiff_cosh.log fun t => (Real.cosh_pos t).ne')).neg.exp).mul hχ)
    hc.mul_left h0
  obtain ⟨g, hg, hgb⟩ := exists_pathPairFields_eq hF hl hr (c := -s) (d := s)
    (p := fun t => k t • u₀) (by
      simp only [smul_smul]
      exact isBddFieldPath_bump ((contDiff_weightExponent (-s) s).exp.mul hk) hks.mul_left u₀)
  exact ⟨k, g, hkd, fun t => by rw [congrFun hg t, map_smul formPart, hu₀, map_smul], hgb⟩

omit [ConnectedSpace M] in
/-- The weighted velocity of a path of fields with its value and the path in the third order. -/
theorem exists_weakPath_of_fields (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R) (r : ℝ)
    {p v : ℝ → PairFields e}
    (hd : ∀ n t, HasDerivAt (fun y => (trivialScale e).embed n (p y))
      ((trivialScale e).embed n (v t)) t)
    (hv : IsBddFieldPath (trivialScale e) fun t => Real.exp (weightLog r t) • v t)
    (hb : ∃ C, ∀ t, ‖(trivialScale e).embed 3 (p t)‖ ≤ C) :
    ∃ z u η : FieldPaths e, IsWeakPath toCompletion (movingOrderHessian e F 2)
        ⇑(0 : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) z u ∧
      (∀ t, u t = Real.exp (weightLog r t) • (trivialScale e).embed 2 (v t)) ∧
      ∀ t, η t = (trivialScale e).embed 3 (p t) := by
  obtain ⟨z, u, hweak, hu⟩ := exists_weakPath_of_weightedFields hF hl hr (r := r) (p := v)
    (by simpa only [map_smul] using hv 2 1) (by simpa only [map_smul] using hv 3 0)
  obtain ⟨C, hC⟩ := hb
  exact ⟨z, u, BoundedContinuousFunction.ofNormedAddCommGroup _
    (continuous_iff_continuousAt.2 fun t => (hd 3 t).continuousAt) C hC, hweak, hu, fun _ => rfl⟩

omit [ConnectedSpace M] in
/-- Fields bounded with a weight growing at both ends start at zero. -/
theorem tendsto_fields_atBot {p : ℝ → PairFields e} {s : ℝ} (hs : 0 < s)
    (hp : IsBddFieldPath (trivialScale e) fun t => Real.exp (weightExponent (-s) s t) • p t) :
    Tendsto (fun t => (trivialScale e).embed 2 (p t)) atBot (𝓝 0) := by
  obtain ⟨C, hC⟩ := (hp 2 0).exists_bound
  refine squeeze_zero_norm (fun t => ?_)
    (by simpa using (tendsto_exp_neg_weightExponent_atBot hs).mul_const C)
  have h := mul_le_mul_of_nonneg_left (hC t) (Real.exp_pos (-weightExponent (-s) s t)).le
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← mul_assoc,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h
  exact h

omit [ConnectedSpace M] in
/-- The velocity of the fields tested in the order zero is the velocity. -/
theorem eq_velocity_of_hasDerivAt {p v : ℝ → PairFields e} {t : ℝ}
    (hv : HasDerivAt (fun y => (trivialScale e).embed 0 (p y)) ((trivialScale e).embed 0 (v t)) t)
    {y : PairFields e} (hy : ∀ φ, HasDerivAt (fun s => ⟪p s, φ⟫) ⟪y, φ⟫ t) : v t = y :=
  ext_inner_right ℝ fun φ => by
    have h := (hv.inner ℝ (hasDerivAt_const t (toCompletion φ))).congr_of_eventuallyEq
      (f₁ := fun s => ⟪p s, φ⟫) (.of_forall fun s => by
        simp [SolvableOperator.embed_zero, toCompletion_apply, Completion.inner_coe])
    simpa [SolvableOperator.embed_zero, toCompletion_apply, Completion.inner_coe] using
      h.unique (hy φ)

omit [T2Space M] [ConnectedSpace M] in
/-- Values with the same forms, in the fields of the frame at a time. -/
theorem formPart_value_add_eq (F : ℝ → OrientedFrame o) {t : ℝ} {z : PairFields (F t)}
    {a b : smoothPaths M}
    (h : (toPair z).2 + ((a : PairPath M) t).2 = ((b : PairPath M) t).2) :
    formPart (frameFields e (F t) z + pathPairFields e F a t) =
      formPart (pathPairFields e F b t) := by
  refine toPair_injective ?_
  rw [show pathPairFields e F a t = frameFields e (F t) (smoothField (F t) a t) from rfl,
    show pathPairFields e F b t = frameFields e (F t) (smoothField (F t) b t) from rfl]
  simp only [toPair_formPart, map_add, toPair_frameFields, toPair_smoothField, ← h]
  refine Prod.ext (add_zero _) (funext fun i => funext fun x => ?_)
  simp [smul_add]

omit [ConnectedSpace M] in
/-- The forms of no fields are none. -/
theorem neg_embed_formPart_eq_zero {v : PairFields e} (hv : v = 0) :
    -(trivialScale e).embed 2 (formPart v) = 0 := by
  simp [hv]

omit [T2Space M] [ConnectedSpace M] in
/-- The fields of a pair vanish where it does. -/
theorem pathPairFields_eq_zero {a : smoothPaths M} {t : ℝ} (ht : (a : PairPath M) t = 0) :
    pathPairFields e F a t = 0 :=
  toPair_injective <| by
    rw [show pathPairFields e F a t = frameFields e (F t) (smoothField (F t) a t) from rfl,
      toPair_frameFields, toPair_smoothField, ht, map_zero]
    exact Prod.ext (funext fun x => smul_zero _) (funext fun a => funext fun x => smul_zero _)

/-- A weighted path has weighted velocities, a bound and starts at zero. -/
theorem exists_weightedFields_of_weighted
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R) {r s : ℝ} (hr0 : 0 < r)
    (hrs : r ≤ s) {u : smoothPaths M}
    (hu : IsBddPairPath e fun t => Real.exp (weightExponent (-s) s t) • (u : PairPath M) t) :
    ∃ v : ℝ → PairFields e,
      (∀ n t, HasDerivAt (fun y => (trivialScale e).embed n (pathPairFields e F u y))
        ((trivialScale e).embed n (v t)) t) ∧
      IsBddFieldPath (trivialScale e) (fun t => Real.exp (weightLog r t) • v t) ∧
      (∃ C, ∀ t, ‖(trivialScale e).embed 3 (pathPairFields e F u t)‖ ≤ C) ∧
      Tendsto (fun t => (trivialScale e).embed 2 (pathPairFields e F u t)) atBot (𝓝 0) := by
  have hpb := (isBddPairPath_iff_pathPairFields hF hl hr _ u).1 hu
  obtain ⟨v, hv, hvb⟩ := exists_weightedVelocity_fields hr0.le hrs hpb
  have hs : 0 < s := hr0.trans_le hrs
  obtain ⟨C, hC⟩ := ((isBddPairPath_iff_pathPairFields hF hl hr (weightExponent 0 0) u).1
    (isBddPairPath_exp_smul_of_le (neg_nonpos.2 hs.le) hs.le hu) 3 0).exists_bound
  exact ⟨v, hv, hvb, ⟨C, fun t => by simpa [weightExponent] using hC t⟩,
    tendsto_fields_atBot hs hpb⟩

namespace MovingVelocityModel

variable (m : MovingVelocityModel e F hF G hG hα r R)

omit [ConnectedSpace M] in
/-- A path which starts at zero with the weighted velocity of a primitive is that primitive. -/
theorem inclusion_eq_primitive {p v : ℝ → PairFields e} {u η : FieldPaths e}
    (hη : ∀ t, η t = (trivialScale e).embed 3 (p t))
    (hu : ∀ t, u t = Real.exp (weightLog r t) • (trivialScale e).embed 2 (v t))
    (hd : ∀ t, HasDerivAt (fun y => (trivialScale e).embed 2 (p y))
      ((trivialScale e).embed 2 (v t)) t)
    (h0 : Tendsto (fun t => (trivialScale e).embed 2 (p t)) atBot (𝓝 0)) (t : ℝ) :
    (trivialScale e).inclusion (η t) = m.primitive u t :=
  ((congrArg (trivialScale e).inclusion (hη t)).trans ((trivialScale e).inclusion_embed 2 _)).trans
    (eq_of_hasDerivAt_of_tendsto_zero hd (fun y => (m.hasDerivAt_primitive u y).congr_deriv
      ((congrArg _ (hu y)).trans (exp_neg_smul_exp_smul _ _)))
      h0 (m.tendsto_primitive_atBot u) t)

omit [ConnectedSpace M] in
/-- A tangent vector over a path has its weighted velocity. -/
theorem velocity_eq_of_pairPrimitive {p v : ℝ → PairFields e} {dp : velocityPairs e F m.primitive}
    (hdp : ∀ t, pairPrimitive e F m.primitive dp t = (trivialScale e).embed 3 (p t))
    (hd : ∀ t, HasDerivAt (fun y => (trivialScale e).embed 2 (p y))
      ((trivialScale e).embed 2 (v t)) t) (t : ℝ) :
    pairVelocity e F m.primitive dp t =
      Real.exp (weightLog r t) • (trivialScale e).embed 2 (v t) :=
  (exp_smul_exp_neg_smul _ _).symm.trans (congrArg (Real.exp (weightLog r t) • ·)
    (((m.hasDerivAt_inclusion_point 0 dp t).congr_of_eventuallyEq (.of_forall fun y =>
      ((congrArg (trivialScale e).inclusion ((zero_add _).trans (hdp y))).trans
        ((trivialScale e).inclusion_embed 2 _)).symm)).unique (hd t)))

omit [ConnectedSpace M] in
/-- **A path of fields which starts at zero with a weighted velocity is a tangent vector.** -/
theorem exists_tangent_of_fields (hl : ∀ t, t ≤ -R → F t = F (-R))
    (hr : ∀ t, R ≤ t → F t = F R) {p v : ℝ → PairFields e}
    (hd : ∀ n t, HasDerivAt (fun y => (trivialScale e).embed n (p y))
      ((trivialScale e).embed n (v t)) t)
    (hv : IsBddFieldPath (trivialScale e) fun t => Real.exp (weightLog r t) • v t)
    (hb : ∃ C, ∀ t, ‖(trivialScale e).embed 3 (p t)‖ ≤ C)
    (h0 : Tendsto (fun t => (trivialScale e).embed 2 (p t)) atBot (𝓝 0)) :
    ∃ dp : velocityPairs e F m.primitive,
      (∀ t, pairPrimitive e F m.primitive dp t = (trivialScale e).embed 3 (p t)) ∧
      ∀ t, pairVelocity e F m.primitive dp t =
        Real.exp (weightLog r t) • (trivialScale e).embed 2 (v t) :=
  (exists_weakPath_of_fields hF hl hr r (fun n => hd n) hv hb).elim fun z h => h.elim fun u h =>
    h.elim fun η h => (exists_velocityPairs_of_paths (x := 0)
      (c := fun t => (trivialScale e).embed 3 (p t))
      ⟨z, u, η, h.1, m.inclusion_eq_primitive h.2.2 h.2.1 (hd 2) h0,
        fun t => (zero_add _).trans (h.2.2 t)⟩).elim fun dp hdp =>
      Exists.intro dp (And.intro (fun t => (zero_add _).symm.trans (hdp t))
        (m.velocity_eq_of_pairPrimitive (fun t => (zero_add _).symm.trans (hdp t)) (hd 2)))

variable (q : X) (w : Completion (PairFields e) × velocityPairs e F m.primitive)
  {c : ℝ → PairFields e}
  (hw : ∀ t, w.1 + pairPrimitive e F m.primitive w.2 t = (trivialScale e).embed 3 (c t))

omit [ConnectedSpace M] in
include hw in
/-- The point one order lower. -/
theorem inclusion_point_eq (t : ℝ) :
    (trivialScale e).inclusion (w.1 + pairPrimitive e F m.primitive w.2 t) =
      (trivialScale e).embed 2 (c t) := by
  rw [hw t, (trivialScale e).inclusion_embed 2]

omit [ConnectedSpace M] in
include hw in
/-- **The forms of the linearised equation at a path of fields.** -/
theorem formRow_eq_of_fields {K : ℝ → Module.End ℝ (PairFields e)}
    (hlin : ∀ t v, orderForms e (le_refl 2) (fderiv ℝ m.field
        (t, (q, (trivialScale e).embed 2 (c t))) (0, (0, (trivialScale e).embed 2 v))) =
      (trivialScale e).embed 2 (-formPart (K t v)))
    {dq : X} {s : ℝ → PairFields e}
    (hdir : ∀ t, orderForms e (le_refl 2) (fderiv ℝ m.field
        (t, (q, (trivialScale e).embed 2 (c t))) (0, (dq, 0))) =
      -(trivialScale e).embed 2 (formPart (s t)))
    {p v : ℝ → PairFields e} {dp : velocityPairs e F m.primitive}
    (hp : ∀ t, pairPrimitive e F m.primitive dp t = (trivialScale e).embed 3 (p t))
    (hv : ∀ t, pairVelocity e F m.primitive dp t =
      Real.exp (weightLog r t) • (trivialScale e).embed 2 (v t)) (t : ℝ) :
    m.formRow q w.1 w.2 dq 0 dp t = (trivialScale e).embed 2
      (formPart (v t - frameHessian e (F t) (p t) + K t (p t) + s t)) := by
  have hsplit : ((0 : ℝ), (dq, (trivialScale e).embed 2 (p t))) =
      (0, (dq, (0 : Completion (PairFields e)))) + (0, (0, (trivialScale e).embed 2 (p t))) := by
    simp
  simp only [formRow, m.inclusion_point_eq w hw, zero_add, hp, hv,
    (trivialScale e).inclusion_embed 2, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    one_smul, orderHessian_embed, hsplit, map_add, map_sub, orderForms_embed, hlin, hdir,
    map_neg]
  abel

omit [ConnectedSpace M] in
/-- Off the interval on the right the derivative of the field does not move with the time. -/
theorem fderiv_field_eq_of_gt {s t : ℝ} (hs : R < s) (ht : R < t)
    (z dz : X × Completion (PairFields e)) :
    fderiv ℝ m.field (s, z) (0, dz) = fderiv ℝ m.field (t, z) (0, dz) := by
  have h := fun y => ((m.isTimeMap_field.contDiff.differentiable (by simp)
    (y, z)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right y z))
  have heq : ∀ z, m.field (s, z) = m.field (t, z) := fun z => by
    have hd : ∀ y, HasDerivAt (fun y => m.field (y, z)) (fderiv ℝ m.field (y, z) (1, 0)) y :=
      fun y => (m.isTimeMap_field.contDiff.differentiable (by simp) (y, z)).hasFDerivAt
        |>.comp_hasDerivAt y ((hasDerivAt_id y).prodMk (hasDerivAt_const y z))
    refine IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi isPreconnected_Ioi
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) (fun y hy => ?_) hs ht
    rw [(hd y).deriv]
    exact m.fderiv_field_time y z (lt_abs.2 (.inl (mem_Ioi.1 hy)))
  exact congrArg (fun L => L dz) ((h s).unique ((h t).congr_of_eventuallyEq (.of_forall heq)))

variable (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R) (hFm : F (-R) = e)

omit [ConnectedSpace M] in
include hw in
/-- Where a direction is off at the early end, the row of the early end vanishes on it. -/
theorem fderiv_map_snd_eq_zero {dq : X}
    (hdir : ∀ᶠ t in atBot, orderForms e (le_refl 2) (fderiv ℝ m.field
      (t, (q, (trivialScale e).embed 2 (c t))) (0, (dq, 0))) = 0)
    (dp : velocityPairs e F m.primitive) :
    (fderiv ℝ m.map (q, w) (dq, (0, dp))).2 = 0 := by
  refine (m.fderiv_map_snd q w.1 w.2 dq 0 dp).trans ?_
  simp only [map_zero, smul_zero, zero_add, sub_self, m.inclusion_fderiv_highForms]
  refine (congrArg (fun y => orderForms e (le_refl 2) (fderiv ℝ m.field
    (-(R + 1), (q, (trivialScale e).inclusion w.1)) (0, (dq, y))))
      (map_zero (trivialScale e).inclusion).symm).trans (tendsto_nhds_unique
        (((orderForms e (le_refl 2)).continuous.tendsto _).comp
          (m.tendsto_fderiv_field q w.1 w.2 dq 0 0)) (tendsto_const_nhds.congr' ?_))
  filter_upwards [hdir, eventually_lt_atBot (-R)] with t ht htR
  simp only [Function.comp_apply, m.inclusion_point_eq w hw, map_zero,
    BoundedContinuousFunction.coe_zero, Pi.zero_apply, add_zero,
    m.fderiv_field_eq_of_lt (show -(R + 1) < -R by linarith) htR, ht]

omit [ConnectedSpace M] in
include hl hr in
/-- The forms of the row of paths from those of the linearised equation. -/
theorem orderForms_row_eq (dq : X) (dp : velocityPairs e F m.primitive)
    {u : Completion (PairFields e)} {k χ : ℝ → ℝ}
    (hk : ∀ t, HasDerivAt k (Real.exp (-weightLog r t) * χ t) t)
    (hrow : ∀ t, m.formRow q w.1 w.2 dq 0 dp t = k t • u) (t : ℝ) :
    orderForms e (le_refl 2) ((fderiv ℝ m.map (q, w) (dq, (0, dp))).1 t) = χ t • u := by
  refine sub_eq_zero.1 (Completion.denseRange_coe.eq_zero_of_inner_left ℝ fun ψ => ?_)
  have h1 := m.hasDerivAt_inner_formRow q w.1 w.2 dq 0 dp hl hr ψ t
  simp only [hrow, real_inner_smul_left] at h1
  have h2 := h1.unique ((hk t).mul_const _)
  exact (inner_sub_left _ _ _).trans (sub_eq_zero.2 ((mul_left_cancel₀ (Real.exp_ne_zero _)
    (h2.trans (mul_assoc _ _ _))).trans (real_inner_smul_left _ _ _).symm))

omit [ConnectedSpace M] in
/-- The value of the principal part vanishes where the velocity does nearby. -/
theorem pairRhs_eq_zero (dp : velocityPairs e F m.primitive) {T : ℝ}
    (hdp : ∀ t, T < |t| → pairVelocity e F m.primitive dp t = 0) {t : ℝ} (ht : T < |t|) :
    pairRhs e F m.primitive dp t = 0 := by
  refine Completion.denseRange_coe.eq_zero_of_inner_left ℝ fun φ => ?_
  have h1 : ∀ᶠ y in 𝓝 t, ⟪pairVelocity e F m.primitive dp y, toCompletion φ⟫ = 0 :=
    ((isOpen_lt continuous_const continuous_abs).eventually_mem ht).mono fun y hy =>
      (congrArg (fun z => ⟪z, toCompletion φ⟫) (hdp y hy)).trans (inner_zero_left _)
  have h2 := (m.hasDerivAt_inner_velocity dp φ t).unique
    ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h1)
  exact (sub_zero _).symm.trans ((congrArg _ ((congrArg (fun z => ⟪z, movingOrderHessian e F 2 t φ⟫)
    (hdp t ht)).trans (inner_zero_left _)).symm).trans h2)

omit [ConnectedSpace M] in
/-- A step to a field has a row of paths which vanishes at both ends. -/
theorem tendsto_row_step (hvp : Tendsto (pairVelocity e F m.primitive w.2) atTop (𝓝 0))
    (hvm : Tendsto (pairVelocity e F m.primitive w.2) atBot (𝓝 0))
    (dp : velocityPairs e F m.primitive) {T : ℝ}
    (hdp : ∀ t, T < |t| → pairVelocity e F m.primitive dp t = 0) :
    (fderiv ℝ m.map (q, w) (0, (0, dp))).1 ∈ vanishingPaths (Completion (PairFields e)) :=
  (exists_rowTerms m.isTimeMap_forcing q
    (BoundedContinuousFunction.const ℝ w.1 + pairPrimitive e F m.primitive w.2)
    (pairVelocity e F m.primitive w.2)).elim fun _ h => h.elim fun _ h =>
      mem_vanishingPaths_of_terms (tendsto_pointTerm m.isTimeMap_forcing q _ _
        (eventually_sup.2 ⟨(eventually_ge_atTop (R + 2)).mono fun t ht x =>
            m.forcing_zero_velocity (ht.trans (le_abs_self t)) q x,
          (eventually_le_atBot (-(R + 2))).mono fun t ht x =>
            m.forcing_zero_velocity (by linarith [neg_le_abs t]) q x⟩)
        (tendsto_sup.2 ⟨hvp, hvm⟩) h.2)
      (m.fderiv_map_fst_zero q w dp h.1 h.2) (fun _ ht => m.pairRhs_eq_zero dp hdp ht) hdp

omit [ConnectedSpace M] in
include hl hr in
/-- A step to a field is a tangent vector with velocity in `[-1, 1]`. -/
theorem exists_stepTangent (pp : PairFields e) :
    ∃ dp : velocityPairs e F m.primitive,
      (∀ t, pairPrimitive e F m.primitive dp t =
        Real.smoothTransition t • (trivialScale e).embed 3 pp) ∧
      ∀ t, 1 < |t| → pairVelocity e F m.primitive dp t = 0 := by
  obtain ⟨dp, hdp, hdv⟩ := m.exists_tangent_of_fields hl hr
    (fun n t => hasDerivAt_embed_step pp n t) (isBddFieldPath_step_velocity r pp)
    (exists_bound_embed_step pp) (tendsto_embed_step pp)
  exact ⟨dp, fun t => (hdp t).trans (map_smul _ _ _), fun t ht =>
    ((hdv t).trans (congrArg _ ((congrArg _ (congrArg (· • pp)
      (deriv_smoothTransition_eq_zero ht))).trans ((congrArg _ (zero_smul ℝ pp)).trans
        (map_zero _))))).trans (smul_zero _)⟩

omit [ConnectedSpace M] in
include hw hr in
/-- The late limit of the forms of the linearised equation at a step. -/
theorem tendsto_formRow_step {P : Completion (PairFields e)}
    (hP : Tendsto (fun t => (trivialScale e).embed 2 (c t)) atTop (𝓝 P)) (pp : PairFields e)
    (dp : velocityPairs e F m.primitive)
    (hdp : ∀ t, pairPrimitive e F m.primitive dp t =
      Real.smoothTransition t • (trivialScale e).embed 3 pp)
    (hdv : ∀ t, 1 < |t| → pairVelocity e F m.primitive dp t = 0) :
    Tendsto (fun t => m.formRow q w.1 w.2 0 0 dp t) atTop
      (𝓝 (-orderForms e (le_refl 2) (orderHessian e (F R) 2 ((trivialScale e).embed 3 pp) +
        fderiv ℝ m.field (R + 1, (q, P)) (0, (0, (trivialScale e).embed 2 pp))))) := by
  have hc : Continuous fun y => -orderForms e (le_refl 2)
      (orderHessian e (F R) 2 ((trivialScale e).embed 3 pp) +
        fderiv ℝ m.field (R + 1, (q, y)) (0, (0, (trivialScale e).embed 2 pp))) :=
    ((orderForms e (le_refl 2)).continuous.comp (continuous_const.add
      (((m.isTimeMap_field.contDiff.continuous_fderiv (by simp)).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))).clm_apply
          continuous_const))).neg
  refine ((hc.tendsto P).comp hP).congr' ?_
  filter_upwards [eventually_gt_atTop (max R 1)] with t ht
  obtain ⟨htR, ht1⟩ := max_lt_iff.1 ht
  simp only [Function.comp_apply, formRow, m.inclusion_point_eq w hw, zero_add, hdp,
    hdv t (ht1.trans_le (le_abs_self t)), Real.smoothTransition.one_of_one_le ht1.le, one_smul,
    smul_zero, (trivialScale e).inclusion_embed 2, hr t htR.le,
    m.fderiv_field_eq_of_gt (show R < R + 1 by linarith) htR, zero_sub]
  rw [← map_neg, neg_add']

omit [ConnectedSpace M] in
include hl hr hFm in
/-- The forms of the linearised equation are the primitive of the forms of the row of paths. -/
theorem formRow_eq_primitive (hr0 : 0 < r) (dq : X) (dx : Completion (PairFields e))
    (dp : velocityPairs e F m.primitive)
    (h2 : (fderiv ℝ m.map (q, w) (dq, (dx, dp))).2 = 0) {g : FieldPaths e}
    (hg : ∀ t, g t = orderForms e (le_refl 2) ((fderiv ℝ m.map (q, w) (dq, (dx, dp))).1 t))
    (t : ℝ) : m.formRow q w.1 w.2 dq dx dp t = m.primitive g t :=
  m.formRow_eq_of_primitive q w.1 w.2 dq dx dp hl hr hFm hr0 ((congrArg _ h2).trans (map_zero _))
    (g := m.primitive g) (g' := fun s => Real.exp (-weightLog r s) • g s)
    (fun s => m.hasDerivAt_primitive g s) (m.tendsto_primitive_atBot g)
    (fun s => (hg s).symm.trans (exp_smul_exp_neg_smul _ _).symm) t

omit [ConnectedSpace M] in
include hw hl hr hFm in
/-- **The forms of a late value times a bump of weighted total one** are in a closed subspace with
the range and the rows of functions which has all bumps without weighted total. -/
theorem exists_lateTarget_mem (hr0 : 0 < r)
    (hvp : Tendsto (pairVelocity e F m.primitive w.2) atTop (𝓝 0))
    (hvm : Tendsto (pairVelocity e F m.primitive w.2) atBot (𝓝 0))
    {P : Completion (PairFields e)}
    (hP : Tendsto (fun t => (trivialScale e).embed 2 (c t)) atTop (𝓝 P))
    {W : Submodule ℝ (FieldPaths e × Completion (PairFields e))}
    (hW : IsClosed (W : Set (FieldPaths e × Completion (PairFields e))))
    (hrange : ∀ dp : velocityPairs e F m.primitive, fderiv ℝ m.map (q, w) (0, (0, dp)) ∈ W)
    (hfun : ∀ f : FieldPaths e, (∀ t, orderForms e (le_refl 2) (f t) = 0) → (f, 0) ∈ W)
    (hzero : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∫ t, Real.exp (-weightLog r t) * χ t = 0 → ∀ u : PairFields e, formPart u = u →
      ∃ f : FieldPaths e, (∀ t, f t = χ t • (trivialScale e).embed 2 u) ∧
        (f, (0 : Completion (PairFields e))) ∈ W)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (h1 : ∫ t, Real.exp (-weightLog r t) * χ t = 1) (pp : PairFields e) :
    ∃ f : FieldPaths e, (∀ t, f t = χ t • -orderForms e (le_refl 2)
        (orderHessian e (F R) 2 ((trivialScale e).embed 3 pp) +
          fderiv ℝ m.field (R + 1, (q, P)) (0, (0, (trivialScale e).embed 2 pp)))) ∧
      (f, (0 : Completion (PairFields e))) ∈ W := by
  obtain ⟨I, hI⟩ := exists_totalMap m.primitive fun f => ⟨_, m.tendsto_primitive_atTop f⟩
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hχ.continuous
  obtain ⟨S, hS⟩ := exists_bumpPath (H := Completion (PairFields e)) hχ.continuous
    (fun t => by simpa [Real.norm_eq_abs] using hC t)
  obtain ⟨dp, hdp, hdv⟩ := m.exists_stepTangent hl hr pp
  have hD2 := m.fderiv_map_snd_zero q w dp
  have hDv := m.tendsto_row_step q w hvp hvm dp hdv
  generalize hD : fderiv ℝ m.map (q, w) (0, (0, dp)) = D at hD2 hDv
  obtain ⟨Pc, hPc⟩ : ∃ Pc : FieldPaths e →L[ℝ] FieldPaths e,
      ∀ f t, Pc f t = orderForms e (le_refl 2) (f t) :=
    ⟨mulOp (BoundedContinuousFunction.const ℝ (orderForms e (le_refl 2))), fun f t => by simp⟩
  have hrow := m.formRow_eq_primitive q w hl hr hFm hr0 0 0 dp (hD ▸ hD2) (g := Pc D.1)
    fun t => (hPc _ t).trans (hD ▸ rfl)
  have hval := tendsto_nhds_unique ((hI (Pc D.1)).congr fun t => (hrow t).symm)
    (m.tendsto_formRow_step q w hw hr hP pp dp hdp hdv)
  have h2 : (Pc D.1 - D.1, (0 : Completion (PairFields e))) ∈ W := hfun _ fun t =>
    (map_sub _ _ _).trans (sub_eq_zero.2 ((congrArg _ (hPc _ t)).trans (orderForms_orderForms _ _)))
  have hmem := hD ▸ hrange dp
  have hcen : (Pc D.1 - S (I (Pc D.1)), (0 : Completion (PairFields e))) ∈ W :=
    vanishingPaths_le_comap_centred ((trivialScale e).denseRange_embed 2) (orderForms e (le_refl 2))
      (μ := fun t => Real.exp (-weightLog r t))
      (continuous_iff_continuousAt.2 fun t => (hasDerivAt_weightLog r t).neg.exp.continuousAt)
      (fun f ρ y hf => (tendsto_nhds_unique (hI f) (m.tendsto_primitive_atTop f)).trans (by
        simp only [hf, smul_smul, integral_smul_const]))
      hS hχ hs h1 hW (fun ρ hρ hρs hρ0 v hv => by
        obtain ⟨u, rfl⟩ := hv
        rw [orderForms_embed]
        exact hzero ρ hρ hρs hρ0 (formPart u) (formPart_formPart u)) hPc hDv
  refine ⟨S (I (Pc D.1)), fun t => (hS _ t).trans (congrArg (χ t • ·) hval), ?_⟩
  have h3 := W.sub_mem (W.add_mem hmem h2) hcen
  convert h3 using 1
  exact Prod.ext (by simp) (by simp [hD2])

omit [ConnectedSpace M] in
include hw in
/-- The forms of the linearised equation at a solution with a direction are those of the value. -/
theorem formRow_eq_of_solution {K : ℝ → Module.End ℝ (PairFields e)}
    (hlin : ∀ t v, orderForms e (le_refl 2) (fderiv ℝ m.field
        (t, (q, (trivialScale e).embed 2 (c t))) (0, (0, (trivialScale e).embed 2 v))) =
      (trivialScale e).embed 2 (-formPart (K t v)))
    {dq : X} {a g u : smoothPaths M}
    (hdir : ∀ t, orderForms e (le_refl 2) (fderiv ℝ m.field
        (t, (q, (trivialScale e).embed 2 (c t))) (0, (dq, 0))) =
      -(trivialScale e).embed 2 (formPart (pathPairFields e F a t)))
    {L : PairPath M → PairPath M} (hD : IsMovingOperator e F K L)
    (heq : ∀ t, (L u t).2 + ((a : PairPath M) t).2 = ((g : PairPath M) t).2)
    {v : ℝ → PairFields e}
    (hv : ∀ t, HasDerivAt (fun y => (trivialScale e).embed 0 (pathPairFields e F u y))
      ((trivialScale e).embed 0 (v t)) t)
    {dp : velocityPairs e F m.primitive}
    (hdp : ∀ t, pairPrimitive e F m.primitive dp t =
      (trivialScale e).embed 3 (pathPairFields e F u t))
    (hdv : ∀ t, pairVelocity e F m.primitive dp t =
      Real.exp (weightLog r t) • (trivialScale e).embed 2 (v t)) (t : ℝ) :
    m.formRow q w.1 w.2 dq 0 dp t =
      (trivialScale e).embed 2 (formPart (pathPairFields e F g t)) := by
  refine (m.formRow_eq_of_fields q w hw hlin hdir hdp hdv t).trans (congrArg _ ?_)
  obtain ⟨z, hz, hzd⟩ := hD u t
  refine Eq.trans (congrArg _ ?_) (formPart_value_add_eq F (hz ▸ heq t))
  rw [eq_velocity_of_hasDerivAt (hv t) hzd]
  abel

include hl hr in
/-- A weighted path is a tangent vector. -/
theorem exists_tangent_of_weighted {s : ℝ} (hr0 : 0 < r) (hrs : r ≤ s) {u : smoothPaths M}
    (hu : IsBddPairPath e fun t => Real.exp (weightExponent (-s) s t) • (u : PairPath M) t) :
    ∃ (v : ℝ → PairFields e) (dp : velocityPairs e F m.primitive),
      (∀ t, HasDerivAt (fun y => (trivialScale e).embed 0 (pathPairFields e F u y))
        ((trivialScale e).embed 0 (v t)) t) ∧
      (∀ t, pairPrimitive e F m.primitive dp t =
        (trivialScale e).embed 3 (pathPairFields e F u t)) ∧
      ∀ t, pairVelocity e F m.primitive dp t =
        Real.exp (weightLog r t) • (trivialScale e).embed 2 (v t) :=
  (exists_weightedFields_of_weighted hF hl hr hr0 hrs hu).elim fun v h =>
    (m.exists_tangent_of_fields hl hr h.1 h.2.1 h.2.2.1 h.2.2.2).elim fun dp h' =>
      Exists.intro v (Exists.intro dp (And.intro (h.1 0) h'))

include hw hl hr in
/-- **A bump without weighted total** is the forms of the row of paths at a weighted solution. -/
theorem exists_tangent_bump_forms {s : ℝ} (hr0 : 0 < r) (hrs : r ≤ s)
    {K : ℝ → Module.End ℝ (PairFields e)}
    (hlin : ∀ t v, orderForms e (le_refl 2) (fderiv ℝ m.field
        (t, (q, (trivialScale e).embed 2 (c t))) (0, (0, (trivialScale e).embed 2 v))) =
      (trivialScale e).embed 2 (-formPart (K t v)))
    {σ : X → smoothPaths M}
    (hdir : ∀ dq t, orderForms e (le_refl 2) (fderiv ℝ m.field
        (t, (q, (trivialScale e).embed 2 (c t))) (0, (dq, 0))) =
      -(trivialScale e).embed 2 (formPart (pathPairFields e F (σ dq) t)))
    (hσ : ∀ dq, ∀ᶠ t in atBot, (σ dq : PairPath M) t = 0)
    {L : PairPath M → PairPath M} (hD : IsMovingOperator e F K L) {S : Set X}
    (hsol : ∀ g : smoothPaths M,
      IsBddPairPath e (fun t => Real.exp (weightExponent (-s) s t) • (g : PairPath M) t) →
      ∃ dq ∈ S, ∃ u : smoothPaths M,
        IsBddPairPath e (fun t => Real.exp (weightExponent (-s) s t) • (u : PairPath M) t) ∧
          ∀ t, (L u t).2 + ((σ dq : PairPath M) t).2 = ((g : PairPath M) t).2)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (h0 : ∫ t, Real.exp (-weightLog r t) * χ t = 0) {u₀ : PairFields e}
    (hu₀ : formPart u₀ = u₀) :
    ∃ dq ∈ S, ∃ dp : velocityPairs e F m.primitive,
      (∀ t, orderForms e (le_refl 2) ((fderiv ℝ m.map (q, w) (dq, (0, dp))).1 t) =
        χ t • (trivialScale e).embed 2 u₀) ∧
      (fderiv ℝ m.map (q, w) (dq, (0, dp))).2 = 0 := by
  refine (exists_primitiveTarget hF hl hr s r hχ hc h0 hu₀).elim fun k h => h.elim fun g h => ?_
  exact (hsol g h.2.2).elim fun dq h1 => h1.2.elim fun u h2 =>
    (m.exists_tangent_of_weighted hl hr hr0 hrs h2.1).elim fun v h3 => h3.elim fun dp h4 =>
      Exists.intro dq (And.intro h1.1 (Exists.intro dp (And.intro
        (m.orderForms_row_eq q w hl hr dq dp h.1 fun t =>
          (m.formRow_eq_of_solution q w hw hlin (hdir dq) hD h2.2 h4.1 h4.2.1 h4.2.2 t).trans
            (h.2.1 t))
        (m.fderiv_map_snd_eq_zero q w hw ((hσ dq).mono fun t ht =>
          (hdir dq t).trans (neg_embed_formPart_eq_zero (pathPairFields_eq_zero ht))) dp))))

include hw hl hr in
/-- A bump without weighted total times a form is in a subspace with the range, the directions and
the rows of functions. -/
theorem exists_zeroTarget_mem {s : ℝ} (hr0 : 0 < r) (hrs : r ≤ s)
    {K : ℝ → Module.End ℝ (PairFields e)}
    (hlin : ∀ t v, orderForms e (le_refl 2) (fderiv ℝ m.field
        (t, (q, (trivialScale e).embed 2 (c t))) (0, (0, (trivialScale e).embed 2 v))) =
      (trivialScale e).embed 2 (-formPart (K t v)))
    {σ : X → smoothPaths M}
    (hdir : ∀ dq t, orderForms e (le_refl 2) (fderiv ℝ m.field
        (t, (q, (trivialScale e).embed 2 (c t))) (0, (dq, 0))) =
      -(trivialScale e).embed 2 (formPart (pathPairFields e F (σ dq) t)))
    (hσ : ∀ dq, ∀ᶠ t in atBot, (σ dq : PairPath M) t = 0)
    {L : PairPath M → PairPath M} (hD : IsMovingOperator e F K L) {S : Submodule ℝ X}
    (hsol : ∀ g : smoothPaths M,
      IsBddPairPath e (fun t => Real.exp (weightExponent (-s) s t) • (g : PairPath M) t) →
      ∃ dq ∈ S, ∃ u : smoothPaths M,
        IsBddPairPath e (fun t => Real.exp (weightExponent (-s) s t) • (u : PairPath M) t) ∧
          ∀ t, (L u t).2 + ((σ dq : PairPath M) t).2 = ((g : PairPath M) t).2)
    {W : Submodule ℝ (FieldPaths e × Completion (PairFields e))}
    (hrange : ∀ dq ∈ S, ∀ d, fderiv ℝ m.map (q, w) (dq, d) ∈ W)
    (hfun : ∀ f : FieldPaths e, (∀ t, orderForms e (le_refl 2) (f t) = 0) → (f, 0) ∈ W)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (h0 : ∫ t, Real.exp (-weightLog r t) * χ t = 0) {u₀ : PairFields e}
    (hu₀ : formPart u₀ = u₀) :
    ∃ f : FieldPaths e, (∀ t, f t = χ t • (trivialScale e).embed 2 u₀) ∧
      (f, (0 : Completion (PairFields e))) ∈ W := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hχ.continuous
  obtain ⟨S', hS'⟩ := exists_bumpPath (H := Completion (PairFields e)) hχ.continuous
    (fun t => by simpa [Real.norm_eq_abs] using hC t)
  obtain ⟨dq, hdq, dp, h1, h2⟩ := m.exists_tangent_bump_forms q w hw hl hr hr0 hrs hlin hdir hσ
    hD hsol hχ hc h0 hu₀
  refine ⟨S' ((trivialScale e).embed 2 u₀), hS' _, ?_⟩
  have hmem := hrange dq hdq (0, dp)
  generalize fderiv ℝ m.map (q, w) (dq, (0, dp)) = D at h1 h2 hmem
  have h3 : (S' ((trivialScale e).embed 2 u₀) - D.1, (0 : Completion (PairFields e))) ∈ W :=
    hfun _ fun t => (map_sub _ _ _).trans (sub_eq_zero.2
      ((congrArg _ (hS' _ t)).trans ((map_smul _ _ _).trans ((congrArg (χ t • ·)
        ((orderForms_embed (le_refl 2) u₀).trans (congrArg _ hu₀))).trans (h1 t).symm))))
  convert W.add_mem hmem h3 using 1
  exact Prod.ext (by simp) (by simp [h2])

include hw hl hr hFm in
/-- **Bumps of forms** are in every closed subspace with the range, the directions and the rows of
functions, where the equation with the directions has weighted solutions and the late linearised
equation reaches every form. -/
theorem exists_formTarget_mem {s : ℝ} (hr0 : 0 < r) (hrs : r ≤ s)
    (hvp : Tendsto (pairVelocity e F m.primitive w.2) atTop (𝓝 0))
    (hvm : Tendsto (pairVelocity e F m.primitive w.2) atBot (𝓝 0))
    {K : ℝ → Module.End ℝ (PairFields e)}
    (hlin : ∀ t v, orderForms e (le_refl 2) (fderiv ℝ m.field
        (t, (q, (trivialScale e).embed 2 (c t))) (0, (0, (trivialScale e).embed 2 v))) =
      (trivialScale e).embed 2 (-formPart (K t v)))
    {σ : X → smoothPaths M}
    (hdir : ∀ dq t, orderForms e (le_refl 2) (fderiv ℝ m.field
        (t, (q, (trivialScale e).embed 2 (c t))) (0, (dq, 0))) =
      -(trivialScale e).embed 2 (formPart (pathPairFields e F (σ dq) t)))
    (hσ : ∀ dq, ∀ᶠ t in atBot, (σ dq : PairPath M) t = 0)
    {L : PairPath M → PairPath M} (hD : IsMovingOperator e F K L) {S : Submodule ℝ X}
    (hsol : ∀ g : smoothPaths M,
      IsBddPairPath e (fun t => Real.exp (weightExponent (-s) s t) • (g : PairPath M) t) →
      ∃ dq ∈ S, ∃ u : smoothPaths M,
        IsBddPairPath e (fun t => Real.exp (weightExponent (-s) s t) • (u : PairPath M) t) ∧
          ∀ t, (L u t).2 + ((σ dq : PairPath M) t).2 = ((g : PairPath M) t).2)
    {P : Completion (PairFields e)}
    (hP : Tendsto (fun t => (trivialScale e).embed 2 (c t)) atTop (𝓝 P))
    (hlate : ∀ u : PairFields e, formPart u = u → ∃ pp : PairFields e,
      orderForms e (le_refl 2) (orderHessian e (F R) 2 ((trivialScale e).embed 3 pp) +
        fderiv ℝ m.field (R + 1, (q, P)) (0, (0, (trivialScale e).embed 2 pp))) =
      (trivialScale e).embed 2 u)
    {W : Submodule ℝ (FieldPaths e × Completion (PairFields e))}
    (hW : IsClosed (W : Set (FieldPaths e × Completion (PairFields e))))
    (hrange : ∀ dq ∈ S, ∀ d, fderiv ℝ m.map (q, w) (dq, d) ∈ W)
    (hfun : ∀ f : FieldPaths e, (∀ t, orderForms e (le_refl 2) (f t) = 0) → (f, 0) ∈ W)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {u₀ : PairFields e}
    (hu₀ : formPart u₀ = u₀) :
    ∃ f : FieldPaths e, (∀ t, f t = χ t • (trivialScale e).embed 2 u₀) ∧
      (f, (0 : Completion (PairFields e))) ∈ W := by
  have hzero := fun ρ hρ hρs hρ0 u hu => m.exists_zeroTarget_mem q w hw hl hr hr0 hrs hlin hdir hσ
    hD hsol hrange hfun (χ := ρ) hρ hρs hρ0 (u₀ := u) hu
  refine (exists_bump_total_one (continuous_exp_neg_weightLog r) fun t => Real.exp_pos _).elim
    fun χ₁ h₁ => (hlate u₀ hu₀).elim fun pp hpp => ?_
  refine exists_mem_of_total_one (continuous_exp_neg_weightLog r) h₁.1 h₁.2.1 h₁.2.2
    (fun ρ hρ hρs hρ0 => hzero ρ hρ hρs hρ0 u₀ hu₀) ?_ hχ hc
  exact hpp ▸ m.exists_lateTarget_mem q w hw hl hr hFm hr0 hvp hvm hP hW
    (fun dp => hrange 0 S.zero_mem (0, dp)) hfun hzero h₁.1 h₁.2.1 h₁.2.2 pp

end MovingVelocityModel

end FarTopology.InstantonClosed

end
