/-
Trajectories are zeros of the model map.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.FunctionRow
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityReading

/-!
# Trajectories in the model

At a point of the model which reads a trajectory the second coordinate is the weighted derivative
of the vector field less its shifted image, so a trajectory from a critical point in the Coulomb
slice at `α` is a zero of the model map.  A trajectory with weighted bounded velocity is read by
some point.

## Main results

* `FarTopology.InstantonClosed.exists_weight_vectorField`: decay of the vector field.
* `FarTopology.InstantonClosed.VelocityModel.Reads.snd_eq`: the second coordinate.
* `FarTopology.InstantonClosed.VelocityModel.exists_reads`: the reading point.
* `FarTopology.InstantonClosed.VelocityModel.Reads.map_eq_zero`: it is a zero.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {q : P.Element} {α α' β' : Form M} {hα : IsConnection α}
  {A : ℝ → Form M}

omit [ConnectedSpace M] in
/-- In every order the vector field along a trajectory moves by the Hessian. -/
theorem hasDerivAt_embed_vectorField (h : IsFlowLine P q α' β' A) (hα' : IsConnection α')
    (hβ' : IsConnection β') (hβ : IsConnection α) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => (solvableOperator_extendedHessianEnd hβ).embed n
        (formField e (vectorField P q (A s)) (isConnection_vectorField P q (h.1 s))))
      ((solvableOperator_extendedHessianEnd hβ).embed n (hessianEnd P q (h.1 t)
        (formField e (vectorField P q (A t)) (isConnection_vectorField P q (h.1 t))))) t := by
  have hu := (isBddPairPath_sub_of_isFlowLine h hα' hβ' hβ).timeDeriv
  have hX : ∀ s, timeDeriv (fun r => ((0 : M → ℍ[ℝ]), A r - α)) s =
      (0, vectorField P q (A s)) := fun s => by
    refine Prod.ext (funext fun x => by simp [timeDeriv]) (funext fun a => funext fun x => ?_)
    simp [timeDeriv, deriv_sub_const, h.2.2.1]
  have heq : ∀ s, hu.fieldPath s =
      formField e (vectorField P q (A s)) (isConnection_vectorField P q (h.1 s)) := fun s =>
    toPair_injective <| by rw [IsBddPairPath.toPair_fieldPath, toPair_formField, hX]
  refine ((hu.hasDerivAt_fieldPath hβ n t).congr_of_eventuallyEq
    (Eventually.of_forall fun s => congrArg _ (heq s).symm)).congr_deriv (congrArg _ ?_)
  refine toPair_injective ?_
  have hv : velocity A = fun s => ((0 : M → ℍ[ℝ]), vectorField P q (A s)) := funext fun s =>
    Prod.ext rfl (formVelocity_of_isFlowLine h s)
  have hlin := congrFun (linearizedOperator_velocity h) t
  rw [linearizedOperator, hv, Pi.zero_apply, sub_eq_zero] at hlin
  rw [IsBddPairPath.toPair_fieldPath, toPair_hessianEnd, toPair_formField, funext hX, hlin]

omit [ConnectedSpace M] in
/-- The extended Hessian is symmetric in every order. -/
theorem inner_embed_extendedHessianEnd (hβ : IsConnection α) (n : ℕ) (u ψ : PairFields e) :
    ⟪(solvableOperator_extendedHessianEnd hβ).embed n u,
        ((extendedHessianEnd hβ ψ : PairFields e) : Completion (PairFields e))⟫ =
      ⟪(solvableOperator_extendedHessianEnd hβ).embed n (extendedHessianEnd hβ u),
        (ψ : Completion (PairFields e))⟫ := by
  simp only [SolvableOperator.embed_apply, Completion.inner_coe]
  rw [← SolvableOperator.apply_shiftEquiv_pow, isSymmetric_extendedHessianEnd hβ]

omit [ConnectedSpace M] in
/-- The inclusion is symmetric. -/
theorem inner_inclusion_shiftEquiv (hα : IsConnection α) (X : Completion (PairFields e))
    (ψ : PairFields e) :
    ⟪(solvableOperator_extendedHessianEnd hα).inclusion X,
      ((solvableOperator_extendedHessianEnd hα).shiftEquiv ψ : Completion (PairFields e))⟫ =
      ⟪X, (ψ : Completion (PairFields e))⟫ := by
  induction X using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u =>
    rw [SolvableOperator.inclusion_coe, Completion.inner_coe, Completion.inner_coe]
    have h := (solvableOperator_extendedHessianEnd hα).inner_shiftEquiv_pow 1
      ((solvableOperator_extendedHessianEnd hα).shiftEquiv.symm u) ψ
    rwa [pow_one, LinearEquiv.apply_symm_apply, eq_comm] at h

omit [ConnectedSpace M] in
/-- In every order a trajectory starts at its early end. -/
theorem tendsto_embed_sub_atBot (h : IsFlowLine P q α' β' A) (hα' : IsConnection α')
    (hβ' : IsConnection β') (hβ : IsConnection α) (n : ℕ) :
    Tendsto (fun s => (solvableOperator_extendedHessianEnd hβ).embed n
        (formField e (A s - α) ((h.1 s).sub hβ))) atBot
      (𝓝 ((solvableOperator_extendedHessianEnd hβ).embed n
        (formField e (α' - α) (hα'.sub hβ)))) := by
  obtain ⟨δ, hδ, hp⟩ := exists_isDecayingPiece_flowLine h hα' hβ' hβ
    (hα'.sub hβ) (hβ'.sub hβ)
  obtain ⟨C, -, hm⟩ := hp n
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero_norm' (a := fun s => C * Real.exp (δ * s)) ?_ ?_)
  · filter_upwards [eventually_le_atBot 0] with s hs
    rw [norm_norm]
    simpa using hm.norm_sub_le (-s) (neg_nonneg.2 hs)
  · simpa using ((Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_pos hδ).2 tendsto_id)).const_mul C)

omit [ConnectedSpace M] [T2Space M] in
/-- **The vector field along a trajectory decays** with all derivatives at every small rate. -/
theorem exists_weight_vectorField (h : IsFlowLine P q α' β' A) (hα' : IsConnection α')
    (hβ' : IsConnection β') : ∃ δ > 0, ∀ s ≤ δ, IsBddPairPath e fun t =>
      Real.exp (weightExponent (-s) s t) • ((0 : M → ℍ[ℝ]), vectorField P q (A t)) := by
  obtain ⟨δ, hδ, hm, hp⟩ := exists_weight_sub_of_isFlowLine h hα' hβ'
  refine ⟨δ, hδ, fun s hs =>
    isBddPairPath_exp_smul_of_le (neg_le_neg hs) hs (a := -δ) (b := δ) ?_⟩
  have hv := fun c => show timeDeriv (fun r => ((0 : M → ℍ[ℝ]), A r - c)) =
      fun t => ((0 : M → ℍ[ℝ]), vectorField P q (A t)) from funext fun t => by
    refine Prod.ext (funext fun x => by simp [timeDeriv]) (funext fun a => funext fun x => ?_)
    simp [timeDeriv, deriv_sub_const, h.2.2.1]
  have hu := (isBddPairPath_sub_of_isFlowLine h hα' hβ' hα').timeDeriv
  rw [hv] at hu
  rw [isBddPairPath_exp_smul_iff] at hm hp ⊢
  refine ⟨(isBddPairPath_iff.1 hu).1, (isBddPairPath_iff.1 hu).2.1, ?_⟩
  rw [← Iic_union_Ici (a := (0 : ℝ))]
  have hb : ∀ {c : Form M} {f : ℝ → ℝ},
      IsBoundedBy e univ f (fun r => ((0 : M → ℍ[ℝ]), A r - c)) →
        IsBoundedBy e univ f fun t => ((0 : M → ℍ[ℝ]), vectorField P q (A t)) :=
    fun {c f} hb j w => by simpa [← hv c, Function.iterate_succ_apply] using hb (j + 1) w
  refine IsBoundedBy.union
    (((hb hm.2.2).subset (subset_univ _)).mono_mul (fun t _ => (Real.exp_pos _).le)
      (K := Real.exp (2 * δ)) fun t ht => ?_)
    (((hb hp.2.2).subset (subset_univ _)).mono_mul (fun t _ => (Real.exp_pos _).le)
      (K := Real.exp (2 * δ)) fun t ht => ?_) fun t _ => (Real.exp_pos _).le
  all_goals
    rw [← Real.exp_add, Real.exp_le_exp]
  · have h1 := abs_le.1 (abs_weightExponent_sub_le_of_nonpos (a := -δ) (b := 0) ht)
    have h2 := abs_le.1 (abs_weightExponent_sub_le_of_nonpos (a := -δ) (b := δ) ht)
    rw [abs_neg, abs_of_pos hδ] at *
    linarith
  · have h1 := abs_le.1 (abs_weightExponent_sub_le_of_nonneg (a := 0) (b := δ) ht)
    have h2 := abs_le.1 (abs_weightExponent_sub_le_of_nonneg (a := -δ) (b := δ) ht)
    rw [abs_of_pos hδ] at *
    linarith

namespace VelocityModel

variable {r : ℝ} {m : VelocityModel P hα r}
  {w : Completion (PairFields e) × VelocityPaths e}

omit [ConnectedSpace M] in
/-- **The second coordinate of a reading of a trajectory.** -/
theorem Reads.snd_eq (h : IsFlowLine P q α' β' A) (hα' : IsConnection α') (hβ' : IsConnection β')
    (hw : m.Reads A h.1 w) (t : ℝ) :
    w.2 t = Real.exp (weightLog r t) • (solvableOperator_extendedHessianEnd hα).embed 2
      ((r * Real.tanh t - m.σ) •
          formField e (vectorField P q (A t)) (isConnection_vectorField P q (h.1 t)) +
        hessianEnd P q (h.1 t)
          (formField e (vectorField P q (A t)) (isConnection_vectorField P q (h.1 t))) -
        extendedHessianEnd hα
          (formField e (vectorField P q (A t)) (isConnection_vectorField P q (h.1 t)))) := by
  set hT := solvableOperator_extendedHessianEnd (e := e) hα
  refine sub_eq_zero.1 (Completion.denseRange_coe.eq_zero_of_inner_left ℝ fun ψ => ?_)
  have h1 := m.isEndOperator.isWeak w.2 ψ t
  rw [show (fun s => ⟪m.green w.2 s, toCompletion ψ⟫) = fun s =>
      ⟪Real.exp (weightLog r s) • hT.embed 2 (formField e (vectorField P q (A s))
        (isConnection_vectorField P q (h.1 s))), toCompletion ψ⟫ from
    funext fun s => by rw [hw.green_eq h hα' hβ' s]] at h1
  have h2 := h1.unique ((((hasDerivAt_weightLog r t).exp).smul
    (hasDerivAt_embed_vectorField h hα' hβ' hα 2 t)).inner ℝ
      (hasDerivAt_const t (toCompletion ψ)))
  simp only [hw.green_eq h hα' hβ', toCompletion_apply, LinearMap.neg_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
    inner_neg_right, zero_apply, inner_zero_left, Completion.coe_add,
    Completion.coe_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_embed_extendedHessianEnd, inner_zero_right] at h2
  rw [inner_sub_left]
  simp only [map_sub, map_add, map_smul, smul_sub, smul_add, inner_sub_left, inner_add_left,
    real_inner_smul_left]
  linarith

omit [ConnectedSpace M] in
/-- The weighted vector field along a trajectory is bounded smooth in every order where it is so
with a larger piecewise linear weight. -/
theorem isBddSmooth_weightedVectorField (hA : ∀ t, IsConnection (A t)) {s : ℝ} (hr : 0 ≤ r)
    (hrs : r ≤ s) (hv : IsBddPairPath e fun t =>
      Real.exp (weightExponent (-s) s t) • ((0 : M → ℍ[ℝ]), vectorField P q (A t)))
    (hβ : IsConnection α) (n j : ℕ) :
    IsBddSmooth j fun t => (solvableOperator_extendedHessianEnd hβ).embed n
      (Real.exp (weightLog r t) •
        formField e (vectorField P q (A t)) (isConnection_vectorField P q (hA t))) := by
  have hd : ∀ j, IsBddSmooth j fun t => r * Real.tanh t - deriv (weightExponent (-s) s) t :=
    fun j => ((isBddSmooth_tanh j).map (ContinuousLinearMap.mul ℝ ℝ r)).sub
      (isBddSmooth_deriv_weightExponent (-s) s j)
  obtain ⟨C, hC⟩ := exists_weightLog_sub_le hr hrs
  have he := isBddSmooth_exp (ψ := fun t => weightLog r t - weightExponent (-s) s t)
    (fun t => (hasDerivAt_weightLog r t).fun_sub
      ((contDiff_weightExponent (-s) s).differentiable (by simp) t).hasDerivAt) hd hC
  convert (he j).bilinear (hv.isBddFieldPath_fieldPath hβ n j)
    (ContinuousLinearMap.lsmul ℝ ℝ) using 1
  funext t
  rw [ContinuousLinearMap.lsmul_apply, ← map_smul]
  refine congrArg _ (toPair_injective ?_)
  rw [map_smul, map_smul, IsBddPairPath.toPair_fieldPath, smul_smul, ← Real.exp_add,
    sub_add_cancel, toPair_formField]

omit [ConnectedSpace M] in
/-- The weighted vector field tends to zero where the time is large in absolute value. -/
theorem tendsto_weightedVectorField (hA : ∀ t, IsConnection (A t)) {s : ℝ} (hr : 0 ≤ r)
    (hrs : r < s) (hv : IsBddPairPath e fun t =>
      Real.exp (weightExponent (-s) s t) • ((0 : M → ℍ[ℝ]), vectorField P q (A t)))
    (hβ : IsConnection α) (n : ℕ) {l : Filter ℝ} (hl : Tendsto (fun t : ℝ => |t|) l atTop) :
    Tendsto (fun t => (solvableOperator_extendedHessianEnd hβ).embed n
      (Real.exp (weightLog r t) •
        formField e (vectorField P q (A t)) (isConnection_vectorField P q (hA t)))) l (𝓝 0) := by
  obtain ⟨K, hK⟩ := (hv.isBddFieldPath_fieldPath hβ n 0).exists_bound
  refine squeeze_zero_norm (a := fun t => K * Real.exp (|s| - (s - r) * |t|)) (fun t => ?_) ?_
  · rw [show Real.exp (weightLog r t) •
        formField e (vectorField P q (A t)) (isConnection_vectorField P q (hA t)) =
      Real.exp (weightLog r t - weightExponent (-s) s t) • hv.fieldPath t from
      toPair_injective (by rw [map_smul, map_smul, IsBddPairPath.toPair_fieldPath, smul_smul,
        ← Real.exp_add, sub_add_cancel, toPair_formField]), map_smul, norm_smul,
      Real.norm_eq_abs, Real.abs_exp, mul_comm]
    refine mul_le_mul (hK t) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      ((norm_nonneg _).trans (hK t))
    have h1 : weightLog r t ≤ r * |t| := by
      refine mul_le_mul_of_nonneg_left ?_ hr
      rw [Real.log_le_iff_le_exp (Real.cosh_pos t), Real.cosh_eq]
      nlinarith [Real.exp_le_exp.2 (le_abs_self t), Real.exp_le_exp.2 (neg_le_abs t)]
    rcases le_total t 0 with ht | ht
    · have := abs_le.1 (abs_weightExponent_sub_le_of_nonpos (a := -s) (b := s) ht)
      rw [abs_of_nonpos ht, abs_neg] at *
      linarith
    · have := abs_le.1 (abs_weightExponent_sub_le_of_nonneg (a := -s) (b := s) ht)
      rw [abs_of_nonneg ht] at *
      linarith
  · simpa [Function.comp_def, sub_eq_add_neg] using (Real.tendsto_exp_atBot.comp
      (tendsto_atBot_add_const_left l |s| (tendsto_neg_atTop_atBot.comp
        (hl.const_mul_atTop (sub_pos.2 hrs))))).const_mul K

omit [ConnectedSpace M] in
/-- A bounded smooth path of fields is the value of the Green operator at some point. -/
theorem exists_green_eq (m : VelocityModel P hα r) {p : ℝ → PairFields e}
    (h₂ : IsBddSmooth 1 fun t => (solvableOperator_extendedHessianEnd hα).embed 2 (p t))
    (h₃ : IsBddSmooth 0 fun t => (solvableOperator_extendedHessianEnd hα).embed 3 (p t)) :
    ∃ z, ∀ t, m.green z t = (solvableOperator_extendedHessianEnd hα).embed 2 (p t) := by
  set hT := solvableOperator_extendedHessianEnd (e := e) hα
  obtain ⟨-, d, hd₂, hd₀⟩ := id h₂
  have hz := hd₀.sub ((h₃.map (SolvableOperator.scaleMap (hT.isScaleBounded_self 2))).add
    (h₂.of_succ.map (m.σ • ContinuousLinearMap.id ℝ _)))
  obtain ⟨Cz, hCz⟩ := hz.exists_bound
  obtain ⟨Cw, hCw⟩ := h₂.exists_bound
  set z : VelocityPaths e :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ hz.continuous Cz hCz
  set W : VelocityPaths e :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ h₂.continuous Cw hCw
  refine ⟨z, fun t => congrArg (fun F : VelocityPaths e => F t)
    (show m.green z = W from m.isEndOperator.apply_eq fun ψ t => ?_)⟩
  refine ((hd₂ t).inner ℝ (hasDerivAt_const t (toCompletion ψ))).congr_deriv ?_
  simp only [z, W, BoundedContinuousFunction.coe_ofNormedAddCommGroup, toCompletion_apply,
    LinearMap.neg_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_coe, id_eq, inner_neg_right, inner_zero_right,
    zero_apply, inner_zero_left, Completion.coe_add, Completion.coe_smul,
    inner_add_right, real_inner_smul_right, SolvableOperator.scaleMap_embed,
    inner_embed_extendedHessianEnd, inner_sub_left, inner_add_left, smul_apply,
    ContinuousLinearMap.id_apply, real_inner_smul_left]
  ring

omit [ConnectedSpace M] in
/-- **A trajectory with weighted bounded velocity is read by some point.** -/
theorem exists_reads (m : VelocityModel P hα r) (h : IsFlowLine P q α' β' A)
    (hα' : IsConnection α') (hβ' : IsConnection β') {s : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    (hv : IsBddPairPath e fun t =>
      Real.exp (weightExponent (-s) s t) • ((0 : M → ℍ[ℝ]), vectorField P q (A t))) :
    ∃ w, m.Reads A h.1 w := by
  set hT := solvableOperator_extendedHessianEnd (e := e) hα
  have hq := isBddSmooth_weightedVectorField h.1 hr hrs.le hv hα
  obtain ⟨z, hW⟩ := exists_green_eq m (hq 2 1) (hq 3 0)
  have hlim : ∀ l : Filter ℝ, Tendsto (fun t : ℝ => |t|) l atTop →
      Tendsto (m.green z) l (𝓝 0) := fun l hl =>
    (tendsto_weightedVectorField h.1 hr hrs hv hα 2 hl).congr fun t => (hW t).symm
  refine ⟨(hT.embed 2 (formField e (α' - α) (hα'.sub hα)), z), fun t => ?_,
    hlim _ tendsto_abs_atBot_atTop, hlim _ tendsto_abs_atTop_atTop⟩
  set D := fun u => hT.embed 2 (formField e (α' - α) (hα'.sub hα)) + m.primitive (m.green z) u -
    hT.embed 2 (formField e (A u - α) ((h.1 u).sub hα))
  have hD : ∀ u, HasDerivAt D 0 u := fun u => by
    refine (((m.hasDerivAt_primitive (m.green z) u).const_add _).sub
      (hasDerivAt_flowLine h hα' hβ' hα 2 u)).congr_deriv ?_
    rw [hW, map_smul, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, sub_self]
  have h0 : Tendsto D atBot (𝓝 0) := by
    simpa [D, hT] using ((m.tendsto_primitive_atBot (m.green z)).const_add
      (hT.embed 2 (formField e (α' - α) (hα'.sub hα)))).sub
      (tendsto_embed_sub_atBot h hα' hβ' hα 2)
  have hc := fun u => is_const_of_deriv_eq_zero (fun u => (hD u).differentiableAt)
    (fun u => (hD u).deriv) u t
  exact sub_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds (x := D t) (f := atBot))
    (h0.congr hc))

omit [ConnectedSpace M] in
/-- At a trajectory the row of paths vanishes. -/
theorem Reads.map_fst_eq_zero (h : IsFlowLine P q α' β' A) (hα' : IsConnection α')
    (hβ' : IsConnection β') (hw : m.Reads A h.1 w) (t : ℝ) :
    (m.map (q, w)).1 t = 0 := by
  obtain ⟨x, z⟩ := w
  set hT := solvableOperator_extendedHessianEnd (e := e) hα
  set V := formField e (vectorField P q (A t)) (isConnection_vectorField P q (h.1 t))
  set y := hT.embed 2 (formField e (A t - α) ((h.1 t).sub hα))
  set c := Real.exp (weightLog r t)
  have hd : fderiv ℝ m.field (q, y) (0, c • hT.embed 2 V) + m.gauge y (c • hT.embed 2 V) =
      c • hT.embed 2 (hessianEnd P q (h.1 t) V - extendedHessianEnd hα V) := by
    rw [show ((0 : P.Element), c • hT.embed 2 V) = c • ((0 : P.Element), hT.embed 2 V) by
        rw [Prod.smul_mk, smul_zero], map_smul, map_smul, ← smul_add,
      m.fderiv_field_form q (A t - α) ((h.1 t).sub hα) V,
      show hessianEnd P q (hα.add ((h.1 t).sub hα)) V = hessianEnd P q (h.1 t) V from
        toPair_injective (by rw [toPair_hessianEnd, toPair_hessianEnd, add_sub_cancel])]
  rw [m.map_fst, hw.point, sub_sub, hw.green_eq h hα' hβ', hd, velocityShift_apply,
    hw.snd_eq h hα' hβ', map_smul, formMap_embed, formPart_formField]
  simp only [map_add, map_sub, map_smul]
  module

omit [ConnectedSpace M] in
/-- At a critical point in the slice the row of the early end vanishes. -/
theorem Reads.map_snd_eq_zero (h : IsFlowLine P q α' β' A) (hα' : α' ∈ criticalSet P q)
    (hβ' : IsConnection β') (hslice : covAdjoint e α (α' - α) = 0)
    (hw : m.Reads A h.1 w) : (m.map (q, w)).2 = 0 := by
  have hx := hw.fst_eq h hα'.1 hβ'
  obtain ⟨x, z⟩ := w
  subst hx
  set hT := solvableOperator_extendedHessianEnd (e := e) hα
  rw [m.map_snd, formMap_embed, formPart_formField, m.field_embed,
    ← map_smul, ← map_smul, ← map_sub, ← map_add, hT.inclusion_embed 1, hT.embed_succ_eq 1,
    ← map_smul, ← map_sub, ← map_add]
  set u := formField e (α' - α) (hα'.1.sub hα)
  have hzero : extendedHessianEnd hα u + fieldTerm P q hα u = 0 := toPair_injective <| by
    rw [toPair_extendedHessianEnd_add_fieldTerm, map_zero, toPair_formField, add_sub_cancel,
      hα'.2]
    refine Prod.ext hslice ?_
    rw [Prod.snd_zero, zero_add]
    funext a x
    simp [covDeriv, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
      Ring.lie_def]
    exact add_zero _
  show _ = (0 : Completion (PairFields e))
  rw [← map_zero (hT.embed 1), ← hzero]
  refine congrArg _ ?_
  module

omit [ConnectedSpace M] in
/-- **A trajectory from a critical point in the slice is a zero of the map.** -/
theorem Reads.map_eq_zero (h : IsFlowLine P q α' β' A) (hα' : α' ∈ criticalSet P q)
    (hβ' : IsConnection β') (hslice : covAdjoint e α (α' - α) = 0)
    (hw : m.Reads A h.1 w) : m.map (q, w) = 0 :=
  Prod.ext (BoundedContinuousFunction.ext fun t => hw.map_fst_eq_zero h hα'.1 hβ' t)
    (hw.map_snd_eq_zero h hα' hβ' hslice)

end VelocityModel

end FarTopology.InstantonClosed

end
