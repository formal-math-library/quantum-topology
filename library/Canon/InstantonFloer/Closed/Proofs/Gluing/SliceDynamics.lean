/-
The forms of two trajectories with the same start, and the rows of an adjoint solution.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.SliceFields
import Canon.InstantonFloer.Closed.Proofs.Gluing.FlowLinePiece
import Canon.InstantonFloer.Closed.Proofs.Spectral.HessianContinuity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.GaugeRow
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SquareMeanRemainder

/-!
# The forms along trajectories

Along a trajectory the gauge action moves by the Hessian on forms.  The difference `b` of two
trajectories moves by the Hessian and terms of second order, and its pairing with an orbit
direction moves only by the brackets with the two velocities, since the vector field is orthogonal
to the orbits.  A solution of the adjoint linearised equation splits into a function and a form
solving the two rows.

## Main definitions

* `FarTopology.InstantonClosed.diffField`, `FarTopology.InstantonClosed.vectorFieldForm`: the forms
  as fields.
* `FarTopology.InstantonClosed.funProj`: the projection to the functions.

## Main results

* `FarTopology.InstantonClosed.hasDerivAt_gaugeEnd_flowLine`: the gauge action along a trajectory.
* `FarTopology.InstantonClosed.exists_norm_velocity_sub_formHessian_le`: the second order.
* `FarTopology.InstantonClosed.abs_inner_gaugeEnd_le`: the constraint.
* `FarTopology.InstantonClosed.adjoint_rows`: the two rows.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed UniformSpace
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

variable (e) in
/-- The form from one connection to another, as a field. -/
def diffField {A A' : Form M} (hA : IsConnection A) (hA' : IsConnection A') : formFields e :=
  toFormFields e (A' - A) (by simpa [sub_eq_add_neg] using hA'.add (hA.smul (-1)))

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The form of the difference field. -/
@[simp]
theorem toPair_diffField {A A' : Form M} (hA : IsConnection A) (hA' : IsConnection A') :
    toPair (diffField e hA hA' : PairFields e) = (0, A' - A) :=
  toPair_toFormFields ..

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Differences add up. -/
theorem diffField_sub {c A A' : Form M} (hc : IsConnection c) (hA : IsConnection A)
    (hA' : IsConnection A') :
    diffField e hA hA' = diffField e hc hA' - diffField e hc hA :=
  formFields_ext (by simp)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The gauge actions of two connections differ by the bracket with the difference field. -/
theorem gaugeEnd_diffField {A A' : Form M} (hA : IsConnection A) (hA' : IsConnection A')
    (ψ : functionFields e) : (gaugeEnd hA' ψ : PairFields e) =
      (gaugeEnd hA ψ : PairFields e) + bracketMap (diffField e hA hA').1 ψ.1 :=
  gaugeEnd_sub hA hA' (by simpa [sub_eq_add_neg] using hA'.add (hA.smul (-1))) ψ

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- A form bounded pointwise gives a field bounded pointwise. -/
theorem norm_toFormFields_apply_le {b : Form M} (hb : IsConnection b) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a x, ‖b a x‖ ≤ C) (x : M) : ‖(toFormFields e b hb).1 x‖ ≤ 2 * C :=
  norm_apply_le _ _ hC (by rw [toPair_toFormFields]; exact ⟨by simpa using hC, fun a => h a x⟩)

/-- The projection to the forms does not increase the square mean. -/
theorem norm_formProj_le (v : PairFields e) : ‖formProj v‖ ≤ ‖v‖ := by
  show ‖formPart v‖ ≤ ‖v‖
  rw [FrameFields.norm_eq, FrameFields.norm_eq]
  refine (meanNorm_le_mul e.isFrame v.contMDiff.continuous zero_le_one fun x => ?_).trans_eq
    (one_mul _)
  rw [one_mul, formPart_apply, Submodule.coe_norm, Submodule.coe_norm]
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum fun k _ => Fin.cases (by simp) (fun a => by simp) k

/-- The projection to the functions. -/
def funProj : PairFields e →ₗ[ℝ] functionFields e :=
  (LinearMap.id - (formFields e).subtype ∘ₗ formProj).codRestrict (functionFields e) fun v =>
    mem_functionFields.2 <| by simp

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- A field is its function and its form. -/
theorem funProj_add_formProj (v : PairFields e) :
    (funProj v : PairFields e) + (formProj v : PairFields e) = v :=
  sub_add_cancel v _

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The function of a field. -/
theorem toPair_funProj (v : PairFields e) :
    toPair (funProj v : PairFields e) = ((toPair v).1, 0) := by
  show toPair (v - (formProj v : PairFields e)) = _
  rw [map_sub, toPair_formProj]
  exact Prod.ext (sub_zero _) (sub_self _)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- A form projects to itself. -/
theorem formProj_coe (x : formFields e) : formProj (x : PairFields e) = x :=
  formFields_ext (by simp)

/-- A form and a function are orthogonal. -/
theorem inner_form_function (x : formFields e) (ψ : functionFields e) :
    ⟪(x : PairFields e), (ψ : PairFields e)⟫ = 0 := by
  rw [inner_eq_integral_pairInner]
  simp [pairInner, mem_formFields.1 x.2, mem_functionFields.1 ψ.2]

/-- The projection to the functions is bounded. -/
theorem norm_funProj_le (v : PairFields e) : ‖funProj v‖ ≤ 2 * ‖v‖ := by
  show ‖v - (formProj v : PairFields e)‖ ≤ 2 * ‖v‖
  refine (norm_sub_le _ _).trans ?_
  rw [two_mul]
  exact add_le_add le_rfl (norm_formProj_le v)

/-- The bracket with a fixed field is bounded in the other one. -/
theorem exists_norm_bracketMap_left_le (ψ : PairFields e) :
    ∃ C, 0 ≤ C ∧ ∀ f, ‖bracketMap f ψ‖ ≤ C * ‖f‖ := by
  obtain ⟨R, hR⟩ := (isCompact_range ψ.contMDiff.continuous).isBounded.exists_norm_le
  refine ⟨‖hessianBracket‖ * max R 0, by positivity, fun f => ?_⟩
  rw [FrameFields.norm_eq, FrameFields.norm_eq]
  refine meanNorm_le_mul e.isFrame f.contMDiff.continuous (by positivity) fun x => ?_
  rw [bracketMap_apply, mul_right_comm]
  exact (hessianBracket.le_opNorm₂ _ _).trans
    (mul_le_mul_of_nonneg_left ((hR _ (mem_range_self x)).trans (le_max_left _ _))
      (by positivity))

variable (P : PerturbationFamily e) (π : P.Element)

/-- The vector field at a connection, as a field. -/
def vectorFieldForm {A : Form M} (hA : IsConnection A) : formFields e :=
  toFormFields e (vectorField P π A) (isConnection_vectorField P π hA)

/-- The Hessian of a function is its gauge action. -/
theorem hessianEnd_functionFields {A : Form M} (hA : IsConnection A) (ψ : functionFields e) :
    hessianEnd P π hA ψ.1 = (gaugeEnd hA ψ : PairFields e) := by
  have h0 : gradientDerivEnd P π hA ψ.1 = gradientDerivEnd P π hA 0 := toPair_injective <| by
    rw [gradientDerivEnd_eq, gradientDerivEnd_eq, toPair_formField, toPair_formField,
      mem_functionFields.1 ψ.2, map_zero, Prod.snd_zero]
  rw [hessianEnd, LinearMap.add_apply, h0, map_zero, add_zero]
  rfl

variable [T2Space M]

/-- The Hessian on the fields is symmetric. -/
theorem inner_hessianEnd_comm {A : Form M} (hA : IsConnection A) (u v : PairFields e) :
    ⟪hessianEnd P π hA u, v⟫ = ⟪u, hessianEnd P π hA v⟫ := by
  rw [hessianEnd, LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right,
    isSymmetric_extendedHessianEnd hA, isSymmetric_gradientDerivEnd P π hA]

/-- The vector field is orthogonal to the orbit. -/
theorem inner_vectorFieldForm_gaugeEnd {A : Form M} (hA : IsConnection A) (ψ : functionFields e) :
    ⟪vectorFieldForm P π hA, gaugeEnd hA ψ⟫ = 0 := by
  rw [Submodule.coe_inner]
  show ⟪formField e (vectorField P π A) (isConnection_vectorField P π hA),
    (gaugeEnd hA ψ : PairFields e)⟫ = 0
  rw [inner_formField, toPair_gaugeEnd]
  exact l2Inner_vectorField_covDeriv P π hA (isSmoothPair_toPair ψ.1).1
    (isSmoothPair_toPair ψ.1).2.1

omit [T2Space M] in
/-- The Hessian of an orbit direction is the bracket with the vector field. -/
theorem formHessian_gaugeEnd [T2Space M] {A : Form M} (hA : IsConnection A)
    (ψ : functionFields e) : (formHessian P π hA (gaugeEnd hA ψ) : PairFields e) =
      bracketMap (vectorFieldForm P π hA).1 ψ.1 := by
  have hψ : ∀ (a : Fin 3) (x : M), (ψ.1 x).1 a.succ = 0 := fun a x =>
    congrFun (congrFun (mem_functionFields.1 ψ.2) a) x
  have hv : ∀ (a : Fin 3) (x : M), ((vectorFieldForm P π hA).1 x).1 a.succ =
      vectorField P π A a x := fun a x => congrFun (congrFun (congrArg Prod.snd
        (toPair_toFormFields (e := e) _ (isConnection_vectorField P π hA))) a) x
  refine toPair_injective (Prod.ext ?_ (funext fun a => funext fun x => ?_))
  · rw [mem_formFields.1 (formHessian P π hA (gaugeEnd hA ψ)).2]
    funext x
    show 0 = (bracketMap (vectorFieldForm P π hA).1 ψ.1 x).1 0
    simp [bracketValue, hψ, Ring.lie_def]
  · obtain ⟨hs, hre, -⟩ := isSmoothPair_toPair ψ.1
    rw [toPair_formHessian, show toPair (gaugeEnd hA ψ : PairFields e) =
      (0, covDeriv e A (toPair ψ.1).1) from Prod.ext
        (mem_formFields.1 (gaugeEnd hA ψ).2) (toPair_gaugeEnd hA ψ)]
    show _ = (bracketMap (vectorFieldForm P π hA).1 ψ.1 x).1 a.succ
    have hbr : (bracketMap (vectorFieldForm P π hA).1 ψ.1 x).1 a.succ =
        ⁅vectorField P π A a x, (toPair ψ.1).1 x⁆ := by
      simp [bracketValue, hψ, hv, Ring.lie_def]
      rfl
    rw [hbr, ← starCovCurl_add_gradientDeriv_covDeriv P π hA hs hre a x]
    simp [hessian, extendedHessian, covDeriv, OrientedFrame.deriv, Manifold.frameDeriv,
      Pi.zero_def, mfderiv_const, Ring.lie_def]
    exact zero_add _

/-- The extended Hessian of a connection is continuous along a bounded smooth path of fields. -/
theorem continuous_extendedHessianEnd_fieldPath {u : PairPath M} (hu : IsBddPairPath e u)
    {A : Form M} (hA : IsConnection A) :
    Continuous fun t => extendedHessianEnd hA (hu.fieldPath t) := by
  refine (Completion.toComplₗᵢ : PairFields e →ₗᵢ[ℝ] _).isometry.isEmbedding.isInducing
    |>.continuous_iff.2 ?_
  refine ((SolvableOperator.scaleMap
    ((solvableOperator_extendedHessianEnd hA).isScaleBounded_self 0)).continuous.comp
      (hu.continuous_embed_fieldPath hA 1)).congr fun t => ?_
  rw [Function.comp_apply, SolvableOperator.scaleMap_embed, SolvableOperator.embed_zero]
  rfl

/-- The Hessian along a Lipschitz path of connections is continuous along a bounded smooth path
of fields. -/
theorem continuous_hessianEnd_fieldPath {u : PairPath M} (hu : IsBddPairPath e u)
    {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t)) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ s t a x, ‖A t a x - A s a x‖ ≤ L * |t - s|) :
    Continuous fun t => hessianEnd P π (hA t) (hu.fieldPath t) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_hessianEnd_sub_le P π
  obtain ⟨C', -, hC'⟩ := exists_norm_gradientDerivEnd_le P π
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  set F : ℝ → PairFields e := fun t => hessianEnd P π (hA t₀) (hu.fieldPath t) with hFdef
  have hFc : Continuous F := (continuous_extendedHessianEnd_fieldPath hu (hA t₀)).add
    (((gradientDerivEnd P π (hA t₀)).mkContinuous C' (hC' (hA t₀))).continuous.comp
      (continuous_iff_continuousAt.2 fun t => (hasDerivAt_fields hu t).continuousAt))
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun t => C * L * |t - t₀| * ‖hu.fieldPath t‖ + ‖F t - F t₀‖) (𝓝 t₀)
      (𝓝 0) := by
    have h1 : Continuous fun t => C * L * |t - t₀| * ‖hu.fieldPath t‖ + ‖F t - F t₀‖ :=
      ((continuous_const.mul (continuous_id.sub continuous_const).abs).mul
        (continuous_iff_continuousAt.2 fun t => (hasDerivAt_fields hu t).continuousAt).norm).add
          (hFc.sub continuous_const).norm
    simpa using h1.tendsto t₀
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hlim
  refine (norm_sub_le_norm_sub_add_norm_sub _ (F t) _).trans (add_le_add ?_ le_rfl)
  rcases eq_or_ne t t₀ with rfl | hne
  · simp [hFdef]
  · exact (hC (hA t₀) (hA t) (L * |t - t₀|) (mul_pos hL (abs_pos.2 (sub_ne_zero.2 hne)))
      (fun a x => hlip t₀ t a x) _).trans_eq (by ring)

/-- The difference of the vector fields at two connections less the Hessian is of second
order. -/
theorem exists_norm_velocity_sub_formHessian_le : ∃ E : ℝ, 0 ≤ E ∧ ∀ {A A' : Form M}
    (hA : IsConnection A) (hA' : IsConnection A') (r : ℝ), 0 < r →
    (∀ a x, ‖A' a x - A a x‖ ≤ r) →
      ‖vectorFieldForm P π hA' - vectorFieldForm P π hA -
        formHessian P π hA (diffField e hA hA')‖ ≤ E * r * ‖diffField e hA hA'‖ := by
  obtain ⟨K, hK0, hK⟩ := exists_sqMean_gradientRemainder_le P
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  refine ⟨‖hessianBracket‖ + K * P.norm π, by positivity, fun {A A'} hA hA' r hr hdr => ?_⟩
  set b := A' - A with hb
  have hd : IsConnection b := by simpa [b, sub_eq_add_neg] using hA'.add (hA.smul (-1))
  set xb := diffField e hA hA'
  have hg : IsConnection (gradientRemainder P π A b) := fun a =>
    ⟨(((P.isConnection_gradient π (hA.add hd)) a).1.sub (P.isConnection_gradient π hA a).1).sub
      (isConnection_gradientDeriv P π hA hd a).1, fun x => by
      simp [gradientRemainder, (P.isConnection_gradient π (hA.add hd) a).2 x,
        (P.isConnection_gradient π hA a).2 x, (isConnection_gradientDeriv P π hA hd a).2 x]⟩
  have hform : formPart (xb : PairFields e) = xb := formPart_formField hd
  have heq : ((vectorFieldForm P π hA' - vectorFieldForm P π hA -
      formHessian P π hA xb : formFields e) : PairFields e) =
      bracketMap (xb : PairFields e) ((xb : PairFields e) - (1 / 2 : ℝ) • (xb : PairFields e)) +
        formField e _ hg := by
    have hbr := toPair_bracketMap_formPart (e := e) (xb : PairFields e)
    rw [hform] at hbr
    refine toPair_injective ?_
    rw [Submodule.coe_sub, Submodule.coe_sub, map_sub, map_sub, map_add, hbr, toPair_formField,
      vectorFieldForm, vectorFieldForm, toPair_toFormFields, toPair_toFormFields]
    refine Prod.ext (by simp [mem_formFields.1 (formHessian P π hA xb).2]) ?_
    funext a x
    have h := vectorField_add_covDeriv P π hA (u := ((0 : M → ℍ[ℝ]), b))
      ⟨contMDiff_const, fun _ => by simp, hd⟩ a x
    have hAb : A + b = A' := by rw [hb, add_sub_cancel]
    simp only [hAb] at h
    have hcov : covDeriv e A' (0 : M → ℍ[ℝ]) a x = 0 := by
      simp [covDeriv, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
        Ring.lie_def]
      exact add_zero 0
    simp only [hcov, add_zero, cylinderRemainder] at h
    simp only [Prod.snd_sub, Prod.snd_add, Pi.sub_apply, Pi.add_apply, toPair_formHessian, xb,
      toPair_diffField, Pi.zero_apply, ← hb]
    rw [h]
    simp [Ring.lie_def]
    abel
  rw [Submodule.coe_norm, heq, Submodule.coe_norm, add_mul, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_bracketMap_le (mul_nonneg zero_le_two hr.le)
      (norm_toFormFields_apply_le _ hr.le hdr) _).trans_eq ?_
    rw [show (xb : PairFields e) - (1 / 2 : ℝ) • (xb : PairFields e) =
      (1 / 2 : ℝ) • (xb : PairFields e) by module, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring
  · refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [← real_inner_self_eq_norm_sq, mul_pow, ← real_inner_self_eq_norm_sq, inner_formField,
      toPair_formField]
    refine (hK π A b r hA hd hr hdr).trans_eq ?_
    show _ = _ * ⟪formField e b hd, formField e b hd⟫
    rw [inner_formField, toPair_formField]

variable {P π} {α β γ : Form M} {Z B : ℝ → Form M}

/-- The field of a trajectory less a connection moves by the field of the vector field. -/
theorem hasDerivAt_diffField_flowLine (hZ : IsFlowLine P π α β Z) (hα : IsConnection α)
    (hβ : IsConnection β) (t : ℝ) :
    HasDerivAt (fun s => (diffField e hα (hZ.1 s) : PairFields e))
      (vectorFieldForm P π (hZ.1 t) : PairFields e) t := by
  have hu := isBddPairPath_sub_of_isFlowLine hZ hα hβ hα
  have h1 : (fun s => (diffField e hα (hZ.1 s) : PairFields e)) = hu.fieldPath :=
    funext fun s => toPair_injective <| by
      rw [toPair_diffField, IsBddPairPath.toPair_fieldPath]
  have h2 : (vectorFieldForm P π (hZ.1 t) : PairFields e) = hu.timeDeriv.fieldPath t :=
    toPair_injective <| by
      rw [vectorFieldForm, toPair_toFormFields, IsBddPairPath.toPair_fieldPath]
      refine Prod.ext (funext fun x => by simp [timeDeriv]) (funext fun a => funext fun x => ?_)
      simp [timeDeriv, deriv_sub_const, hZ.2.2.1]
  rw [h1, h2]
  exact hasDerivAt_fields hu t

/-- The gauge action along a trajectory moves by the bracket with the velocity. -/
theorem hasDerivAt_gaugeEnd_bracket (hZ : IsFlowLine P π α β Z) (hα : IsConnection α)
    (hβ : IsConnection β) (ψ : functionFields e) (t : ℝ) :
    HasDerivAt (fun s => (gaugeEnd (e := e) (hZ.1 s) ψ : PairFields e))
      (bracketMap (vectorFieldForm P π (hZ.1 t)).1 ψ.1) t := by
  obtain ⟨C, -, hC⟩ := exists_norm_bracketMap_left_le (e := e) ψ.1
  exact ((((bracketMap.flip ψ.1).mkContinuous C hC).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_diffField_flowLine hZ hα hβ t)).const_add
      (gaugeEnd (e := e) hα ψ : PairFields e)).congr_of_eventuallyEq
        (.of_forall fun s => gaugeEnd_diffField hα (hZ.1 s) ψ)

/-- **The gauge action along a trajectory** moves by the Hessian. -/
theorem hasDerivAt_gaugeEnd_flowLine (hZ : IsFlowLine P π α β Z) (hα : IsConnection α)
    (hβ : IsConnection β) (ψ : functionFields e) (t : ℝ) :
    HasDerivAt (fun s => gaugeEnd (e := e) (hZ.1 s) ψ)
      (formHessian P π (hZ.1 t) (gaugeEnd (hZ.1 t) ψ)) t := by
  refine hasDerivAt_of_isometry (formFields e).subtypeₗᵢ ?_
  show HasDerivAt (fun s => (gaugeEnd (e := e) (hZ.1 s) ψ : PairFields e))
    (formHessian P π (hZ.1 t) (gaugeEnd (hZ.1 t) ψ) : PairFields e) t
  rw [formHessian_gaugeEnd]
  exact hasDerivAt_gaugeEnd_bracket hZ hα hβ ψ t

/-- The difference of two trajectories with the same start moves by the difference of the
velocities. -/
theorem hasDerivAt_diffField (hZ : IsFlowLine P π α β Z) (hB : IsFlowLine P π α γ B)
    (hα : IsConnection α) (hβ : IsConnection β) (hγ : IsConnection γ) (t : ℝ) :
    HasDerivAt (fun s => diffField e (hZ.1 s) (hB.1 s))
      (vectorFieldForm P π (hB.1 t) - vectorFieldForm P π (hZ.1 t)) t := by
  refine hasDerivAt_of_isometry (formFields e).subtypeₗᵢ ?_
  exact ((hasDerivAt_diffField_flowLine hB hα hγ t).sub
    (hasDerivAt_diffField_flowLine hZ hα hβ t)).congr_of_eventuallyEq (.of_forall fun s =>
      congrArg Subtype.val (diffField_sub hα (hZ.1 s) (hB.1 s)))

omit [T2Space M] in
/-- Two paths exponentially near one connection at the start come together. -/
theorem tendsto_diffField_atBot_of_isExpSmall (hZc : ∀ t, IsConnection (Z t))
    (hBc : ∀ t, IsConnection (B t)) (hZ : IsExpSmall e (Iic 0) fun t => (0, Z t - α))
    (hB : IsExpSmall e (Iic 0) fun t => (0, B t - α)) :
    Tendsto (fun t => diffField e (hZc t) (hBc t)) atBot (𝓝 0) := by
  obtain ⟨δ₁, hδ₁, hZs⟩ := hZ
  obtain ⟨δ₂, hδ₂, hBs⟩ := hB
  obtain ⟨C₁, hC₁⟩ := hZs 0 []
  obtain ⟨C₂, hC₂⟩ := hBs 0 []
  set q : ℝ → ℝ := fun t => |C₁| * Real.exp (-δ₁ * |t|) + |C₂| * Real.exp (-δ₂ * |t|)
  refine squeeze_zero_norm' (a := fun t => 2 * meanNorm e.toFun (fun _ : M => (1 : ℝ)) * q t)
    ?_ ?_
  · filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    rw [Submodule.coe_norm]
    refine norm_fields_le _ (by positivity) fun x => ?_
    rw [toPair_diffField]
    refine ⟨by simpa using (by positivity : (0 : ℝ) ≤ q t), fun a => ?_⟩
    have h1 := ((hC₁ t ht x).2 a).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C₁) (Real.exp_pos _).le)
    have h2 := ((hC₂ t ht x).2 a).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C₂) (Real.exp_pos _).le)
    simp only [Function.iterate_zero, id_eq, OrientedFrame.iteratedDeriv, List.foldr_nil,
      Pi.sub_apply] at h1 h2 ⊢
    rw [show B t a x - Z t a x = (B t a x - α a x) - (Z t a x - α a x) by abel]
    exact (norm_sub_le _ _).trans (by simp only [q]; linarith)
  · have he : ∀ {δ : ℝ}, 0 < δ → Tendsto (fun t : ℝ => Real.exp (-δ * |t|)) atBot (𝓝 0) :=
      fun {δ} hδ => Real.tendsto_exp_atBot.comp
        (tendsto_abs_atBot_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))
    simpa [q] using (((he hδ₁).const_mul |C₁|).add ((he hδ₂).const_mul |C₂|)).const_mul
      (2 * meanNorm e.toFun (fun _ : M => (1 : ℝ)))

omit [T2Space M] in
/-- Two trajectories with the same start come together. -/
theorem tendsto_diffField_atBot (hZ : IsFlowLine P π α β Z) (hB : IsFlowLine P π α γ B) :
    Tendsto (fun t => diffField e (hZ.1 t) (hB.1 t)) atBot (𝓝 0) :=
  tendsto_diffField_atBot_of_isExpSmall hZ.1 hB.1 hZ.2.2.2.1 hB.2.2.2.1

omit [T2Space M] in
/-- A trajectory is Lipschitz in the time. -/
theorem exists_lipschitz_flowLine (hZ : IsFlowLine P π α β Z) (hα : IsConnection α)
    (hβ : IsConnection β) :
    ∃ L, 0 < L ∧ ∀ s t a x, ‖Z t a x - Z s a x‖ ≤ L * |t - s| := by
  have hu := isBddPairPath_sub_of_isFlowLine hZ hα hβ hα
  obtain ⟨L₀, hL₀⟩ := hu.exists_bound 1 []
  refine ⟨max L₀ 0 + 1, by positivity, fun s t a x => ?_⟩
  have hd : Differentiable ℝ fun r => (Z r - α) a x :=
    (contDiff_time (F := fun r => (Z r - α) a) (hu.smooth_snd a) x).differentiable (by simp)
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := max L₀ 0 + 1)
    (fun r _ => (hd r).hasDerivAt.hasDerivWithinAt)
    (fun r _ => ((hL₀ r x).2 a).trans ((le_max_left L₀ 0).trans
      (le_add_of_nonneg_right zero_le_one))) (mem_univ s) (mem_univ t)
  simpa using h

omit [T2Space M] in
/-- The gauge action is bounded along a trajectory. -/
theorem exists_norm_gaugeEnd_le (hZ : IsFlowLine P π α β Z) (hα : IsConnection α)
    (hβ : IsConnection β) (ψ : functionFields e) :
    ∃ C, ∀ t, ‖gaugeEnd (e := e) (hZ.1 t) ψ‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isBddPairPath_sub_of_isFlowLine hZ hα hβ hα).exists_bound 0 []
  refine ⟨‖(gaugeEnd (e := e) hα ψ : PairFields e)‖ +
    ‖hessianBracket‖ * (2 * max C 0) * ‖ψ.1‖, fun t => ?_⟩
  rw [Submodule.coe_norm, gaugeEnd_diffField hα (hZ.1 t)]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_bracketMap_le (by positivity)
    (norm_toFormFields_apply_le _ (le_max_right _ _)
      fun a x => ((hC t x).2 a).trans (le_max_left _ _)) _))

/-- **The constraint.**  The pairing of the difference with an orbit direction grows no faster
than the velocities times the difference. -/
theorem abs_inner_gaugeEnd_le (hZ : IsFlowLine P π α β Z) (hB : IsFlowLine P π α γ B)
    (hα : IsConnection α) (hβ : IsConnection β) (hγ : IsConnection γ) {ν Y : ℝ → ℝ}
    (hV : ∀ t a x, ‖vectorField P π (Z t) a x‖ ≤ ν t ∧ ‖vectorField P π (B t) a x‖ ≤ ν t)
    (hν : ∀ t, 0 ≤ ν t) (hYd : ∀ t, HasDerivAt Y (ν t * ‖diffField e (hZ.1 t) (hB.1 t)‖) t)
    {Y₀ : ℝ} (hY : Tendsto Y atBot (𝓝 Y₀)) (ψ : functionFields e) (t : ℝ) :
    |⟪diffField e (hZ.1 t) (hB.1 t), gaugeEnd (hZ.1 t) ψ⟫| ≤
      4 * ‖hessianBracket‖ * ‖ψ‖ * (Y t - Y₀) := by
  set b : ℝ → formFields e := fun s => diffField e (hZ.1 s) (hB.1 s)
  set g : ℝ → ℝ := fun s => ⟪b s, gaugeEnd (hZ.1 s) ψ⟫
  set g' : ℝ → ℝ := fun s => ⟪(b s : PairFields e), bracketMap (vectorFieldForm P π (hB.1 s)).1 ψ.1⟫
    + ⟪(b s : PairFields e), bracketMap (vectorFieldForm P π (hZ.1 s)).1 ψ.1⟫
  have hg : ∀ s, HasDerivAt g (g' s) s := fun s => by
    refine ((hasDerivAt_diffField hZ hB hα hβ hγ s).inner ℝ
      (hasDerivAt_gaugeEnd_flowLine hZ hα hβ ψ s)).congr_deriv ?_
    have h1 := inner_vectorFieldForm_gaugeEnd P π (hB.1 s) ψ
    rw [Submodule.coe_inner, gaugeEnd_diffField (hZ.1 s) (hB.1 s), inner_add_right,
      inner_bracketMap_comm, ← Submodule.coe_inner] at h1
    rw [inner_sub_left, inner_vectorFieldForm_gaugeEnd, sub_zero,
      Submodule.coe_inner (formFields e) (diffField e (hZ.1 s) (hB.1 s)), formHessian_gaugeEnd]
    simp only [g', b] at h1 ⊢
    linarith
  set q := 4 * ‖hessianBracket‖ * ‖ψ‖
  have hg' : ∀ s, |g' s| ≤ q * (ν s * ‖b s‖) := fun s => by
    have h1 : ∀ {A : Form M} (hA : IsConnection A), (∀ a x, ‖A a x‖ ≤ ν s) →
        |⟪(b s : PairFields e), bracketMap (toFormFields e A hA).1 ψ.1⟫| ≤
          2 * ‖hessianBracket‖ * ‖ψ‖ * (ν s * ‖b s‖) := fun hA hAν => by
      refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
        (norm_bracketMap_le (mul_nonneg zero_le_two (hν s))
          (norm_toFormFields_apply_le hA (hν s) hAν) _) (norm_nonneg _)).trans_eq ?_)
      rw [← Submodule.coe_norm, ← Submodule.coe_norm]
      ring
    refine (abs_add_le _ _).trans ((add_le_add (h1 _ fun a x => (hV s a x).2)
      (h1 _ fun a x => (hV s a x).1)).trans_eq (by ring))
  obtain ⟨C, hC⟩ := exists_norm_gaugeEnd_le hZ hα hβ ψ
  have hg0 : Tendsto g atBot (𝓝 0) := squeeze_zero_norm
    (fun s => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC s) (norm_nonneg _)))
    (by simpa using (tendsto_diffField_atBot hZ hB).norm.mul_const C)
  have hkey : ∀ σ : ℝ, |σ| = 1 → σ * g t ≤ q * (Y t - Y₀) := fun σ hσ => by
    have hmono : Monotone fun s => q * Y s - σ * g s :=
      monotone_of_deriv_nonneg
        (fun s => (((hYd s).const_mul q).sub ((hg s).const_mul σ)).differentiableAt) fun s => by
        rw [(((hYd s).const_mul q).fun_sub ((hg s).const_mul σ)).deriv, sub_nonneg]
        refine (le_abs_self _).trans ?_
        rw [abs_mul, hσ, one_mul]
        exact hg' s
    have h := le_of_tendsto ((hY.const_mul q).sub (hg0.const_mul σ))
      ((eventually_le_atBot t).mono fun s hs => hmono hs)
    linarith
  have h1 := hkey 1 abs_one
  have h2 := hkey (-1) (by simp)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The two rows of the adjoint equation.**  The function and the form of a solution. -/
theorem adjoint_rows (hZ : IsFlowLine P π α β Z) {v : PairPath M} (hv : IsBddPairPath e v)
    {g : ℝ → formFields e}
    (heq : ∀ t, hv.timeDeriv.fieldPath t + hessianEnd P π (hZ.1 t) (hv.fieldPath t) =
      (g t : PairFields e)) :
    (∀ t, HasDerivAt (fun s => funProj (hv.fieldPath s)) (funProj (hv.timeDeriv.fieldPath t)) t) ∧
    (∀ t, HasDerivAt (fun s => formProj (hv.fieldPath s))
      (formProj (hv.timeDeriv.fieldPath t)) t) ∧
    (Continuous fun t => gaugeEnd (e := e) (hZ.1 t) (funProj (hv.fieldPath t))) ∧
    (∀ t ψ, ⟪formProj (hv.fieldPath t), gaugeEnd (hZ.1 t) ψ⟫ =
      -⟪funProj (hv.timeDeriv.fieldPath t), ψ⟫) ∧
    ∀ t, formProj (hv.timeDeriv.fieldPath t) + gaugeEnd (hZ.1 t) (funProj (hv.fieldPath t)) +
      formHessian P π (hZ.1 t) (formProj (hv.fieldPath t)) = g t := by
  refine ⟨fun t => ((funProj (e := e)).mkContinuous 2 norm_funProj_le).hasFDerivAt.comp_hasDerivAt
      t (hasDerivAt_fields hv t),
    fun t => ((formProj (e := e)).mkContinuous 1
      fun w => (norm_formProj_le w).trans_eq (one_mul _).symm).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_fields hv t), ?_, fun t ψ => ?_, fun t => ?_⟩
  · refine (formFields e).subtypeₗᵢ.isometry.isEmbedding.isInducing.continuous_iff.2 ?_
    refine continuous_fields ?_ fun a => ?_
    · refine continuous_const (y := (0 : ℍ[ℝ])) |>.congr fun p => ?_
      exact (congrFun (mem_formFields.1 (gaugeEnd (e := e) (hZ.1 p.1) _).2) p.2).symm
    · have hs : IsSmoothPath Z := hZ.2.1
      refine (isSmoothFamily_covDeriv (e := e) (F := fun t => (v t).1) hs hv.smooth_fst
        a).continuous.congr fun p => ?_
      have h := toPair_gaugeEnd (e := e) (hZ.1 p.1) (funProj (hv.fieldPath p.1))
      rw [toPair_funProj, IsBddPairPath.toPair_fieldPath] at h
      exact (congrFun (congrFun h a) p.2).symm
  · rw [inner_formProj, ← hessianEnd_functionFields P π, ← inner_hessianEnd_comm,
      eq_sub_of_add_eq' (heq t), inner_sub_left, inner_form_function, zero_sub, Submodule.coe_inner]
    conv_lhs => rw [← funProj_add_formProj (hv.timeDeriv.fieldPath t), inner_add_left,
      inner_form_function, add_zero]
  · have hq : hessianEnd P π (hZ.1 t) (hv.fieldPath t) =
        (gaugeEnd (hZ.1 t) (funProj (hv.fieldPath t)) : PairFields e) +
          hessianEnd P π (hZ.1 t) (formProj (hv.fieldPath t) : PairFields e) := by
      rw [← hessianEnd_functionFields P π, ← map_add, funProj_add_formProj]
    have h := congrArg formProj (heq t)
    rw [hq, map_add, map_add, formProj_coe, formProj_coe, ← add_assoc] at h
    exact h

end FarTopology.InstantonClosed

end
