/-
The derivative of the moving model as the velocity of the first order linearised equation.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingVelocityMap
import Canon.Lemmas.Analysis.SecondDerivativeApply

/-!
# Tangents of the moving model

At a point of the model a tangent vector has a path `δ` of the third order with the weighted
velocity `w`.  The forms of `exp (-φ) w - H_t δ - DΦ (dq, δ)` in the second order are those of the
linearised first order equation, and their velocity is `exp (-φ)` times the forms of the row of
paths of the derivative.  At the early end they tend to the negative forms of the row of the early
end.  So a tangent vector with no row of the early end and a row of paths with a primitive `g` has
`g` as the forms of the linearised equation.

## Main definitions

* `FarTopology.InstantonClosed.MovingVelocityModel.formRow`: those forms.

## Main results

* `FarTopology.InstantonClosed.MovingVelocityModel.hasDerivAt_inner_formRow`: their velocity.
* `FarTopology.InstantonClosed.MovingVelocityModel.tendsto_inner_formRow_atBot`: the early limit.
* `FarTopology.InstantonClosed.MovingVelocityModel.formRow_eq_of_primitive`: the identity.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

section Abstract

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A moving operator on a continuous path, tested against a vector which sees it only through a
coarser differentiable reading, has the derivative of the product. -/
theorem hasDerivAt_inner_clm_apply {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] {A : ℝ → X →L[ℝ] H} {A' : X →L[ℝ] H}
    {δ : ℝ → X} {t : ℝ} (hA : HasDerivAt A A' t) (hδ : ContinuousAt δ t) {ξ : H} {η : K}
    {ι : X →L[ℝ] K} (hξ : ∀ x, ⟪A t x, ξ⟫ = ⟪ι x, η⟫) {v : K}
    (hι : HasDerivAt (fun s => ι (δ s)) v t) :
    HasDerivAt (fun s => ⟪A s (δ s), ξ⟫) (⟪A' (δ t), ξ⟫ + ⟪v, η⟫) t := by
  rw [hasDerivAt_iff_tendsto_slope] at hA hι ⊢
  have h1 : Tendsto (fun s => ⟪slope A t s (δ s), ξ⟫) (𝓝[≠] t) (𝓝 ⟪A' (δ t), ξ⟫) :=
    ((isBoundedBilinearMap_apply.continuous.tendsto (A', δ t)).comp
      (hA.prodMk_nhds (hδ.tendsto.mono_left nhdsWithin_le_nhds))).inner tendsto_const_nhds
  refine (h1.add (hι.inner tendsto_const_nhds)).congr fun s => ?_
  simp only [slope_def_module, sub_apply, smul_apply, real_inner_smul_left, inner_sub_left, ← hξ,
    smul_eq_mul]
  ring

/-- The velocity of a weighted vector less two others, collected. -/
theorem hasDerivAt_inner_collect {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {c : ℝ → ℝ} {w a f : ℝ → H} {ξ rh ρ D₂ D₂' D₁ D₁' : H} {rt χ Aw t : ℝ}
    (hc : HasDerivAt c (-rt * c t) t)
    (hw : HasDerivAt (fun s => ⟪w s, ξ⟫) (⟪rh, ξ⟫ - Aw) t)
    (ha : HasDerivAt (fun s => ⟪a s, ξ⟫) (⟪ρ, ξ⟫ - c t * Aw) t)
    (hf : HasDerivAt f (D₂ + D₁) t) (h1 : (c t * χ) • ρ = ρ) (h2 : c t • D₂' = D₂)
    (h3 : D₁ = c t • D₁') :
    HasDerivAt (fun s => ⟪c s • w s - a s - f s, ξ⟫)
      (c t * ⟪rh - (rt • w t + χ • ρ + (D₂' + D₁')), ξ⟫) t := by
  refine ((((hc.fun_mul hw).fun_sub ha).fun_sub
    (hf.inner ℝ (hasDerivAt_const t ξ))).congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv
      ?_
  · simp only [inner_sub_left, real_inner_smul_left]
  · have h4 := congrArg (fun y => ⟪y, ξ⟫) h1
    simp only [real_inner_smul_left] at h4
    rw [← h2, h3]
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, inner_zero_right]
    linear_combination h4

/-- The second derivative in a cut time and a position is that in the unit time, where the cut is
one or the map has no velocity in the time. -/
theorem smul_fderiv_fderiv_cut {f : ℝ × X → Y} (hf : ContDiff ℝ ∞ f) {t c χ : ℝ} (p : X)
    (h : c * χ = 1 ∨ ∀ q, fderiv ℝ f (t, q) (1, 0) = 0) (y v : X) :
    c • fderiv ℝ (fderiv ℝ f) (t, p) (0, y) (χ, v) =
      fderiv ℝ (fderiv ℝ f) (t, p) (1, c • v) (0, y) := by
  rw [(hf.contDiffAt.isSymmSndFDerivAt (x := (t, p)) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))).eq (1, c • v) (0, y), ← map_smul,
    Prod.smul_mk, smul_eq_mul]
  rcases h with h | h
  · rw [h]
  · have h1 := (SecondDerivative.hasFDerivAt_fderiv_apply (y := (t, p)) hf.contDiffAt
      ((1 : ℝ), (0 : X))).comp p (hasFDerivAt_prodMk_right t p)
    have h0 : fderiv ℝ (fderiv ℝ f) (t, p) (0, y) (1, 0) = 0 :=
      congrArg (fun L : X →L[ℝ] Y => L y) (h1.unique
        ((hasFDerivAt_const (0 : Y) p).congr_of_eventuallyEq (.of_forall fun q => h q)))
    have h2 : ∀ s : ℝ, ((s, c • v) : ℝ × X) = s • ((1 : ℝ), (0 : X)) + (0, c • v) := fun s => by
      simp
    rw [h2 (c * χ), h2 1, map_add, map_add, map_smul, map_smul, h0]
    simp

/-- A linear map on a scaled last position. -/
theorem fderiv_smul_position {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (L : ℝ × (Q × X) →L[ℝ] Y) (c : ℝ) (x : X) :
    L (0, ((0 : Q), c • x)) = c • L (0, ((0 : Q), x)) := by
  rw [← map_smul]
  simp

end Abstract

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The forms of the values of the forms. -/
theorem formValue_formValue (v : imaginaryValues) : formValue (formValue v) = formValue v :=
  Subtype.ext (PiLp.ext (Fin.cases (by simp [coe_formValue]) fun a => by simp [coe_formValue]))

/-- The inclusion commutes with the projection to the forms. -/
theorem inclusion_orderForms {n : ℕ} (hn : 2 ≤ n) (x : Completion (PairFields e)) :
    (trivialScale e).inclusion (orderForms e (hn.trans n.le_succ) x) =
      orderForms e hn ((trivialScale e).inclusion x) := by
  refine ((trivialScale e).denseRange_embed (n + 1)).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
  simp only [orderForms_embed, (trivialScale e).inclusion_embed n]

/-- A test field of the forms of the second order. -/
theorem exists_formTest (ψ : PairFields e) : ∃ φ : PairFields e, ∀ x,
    ⟪orderForms e (le_refl 2) x, toCompletion ψ⟫ = ⟪x, toCompletion φ⟫ := by
  refine ⟨((trivialScale e).shiftEquiv ^ 2).symm
    (formPart (((trivialScale e).shiftEquiv ^ 2) ψ)), fun x => ?_⟩
  refine ((trivialScale e).denseRange_embed 2).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
  rw [orderForms_embed]
  simp only [SolvableOperator.embed_apply, toCompletion_apply, Completion.inner_coe,
    SolvableOperator.inner_shiftEquiv_pow, LinearEquiv.apply_symm_apply]
  exact isSymmetric_formPart _ _

/-- The moving Hessian between two orders tested through the coarser order. -/
theorem inner_orderHessian_inclusion (F : ℝ → OrientedFrame o) (t : ℝ)
    (x : Completion (PairFields e)) (φ : PairFields e) :
    ⟪orderHessian e (F t) 2 x, toCompletion φ⟫ =
      ⟪(trivialScale e).inclusion x, -movingOrderHessian e F 2 t φ⟫ := by
  refine ((trivialScale e).denseRange_embed 3).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
  rw [orderHessian_embed, (trivialScale e).inclusion_embed 2]
  simp only [movingOrderHessian, orderOperator_apply, SolvableOperator.embed_apply,
    toCompletion_apply, inner_neg_right, Completion.inner_coe,
    SolvableOperator.inner_shiftEquiv_pow, LinearEquiv.apply_symm_apply, LinearMap.neg_apply,
    inner_frameHessian, neg_neg]

variable [ConnectedSpace M] {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {F : ℝ → OrientedFrame o} {hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b}
  {G : X → ℝ → Form M → Form M} {hG : ∀ q t b, IsConnection b → IsConnection (G q t b)}
  {α : Form M} {hα : IsConnection α} {r R : ℝ}

namespace MovingVelocityModel

variable (m : MovingVelocityModel e F hF G hG hα r R) (q : X) (x : Completion (PairFields e))
  (p : velocityPairs e F m.primitive) (dq : X) (dx : Completion (PairFields e))
  (dp : velocityPairs e F m.primitive)

/-- The forms of the linearised first order equation at a tangent vector, in the second order. -/
def formRow (t : ℝ) : Completion (PairFields e) :=
  orderForms e (le_refl 2)
    (Real.exp (-weightLog r t) • pairVelocity e F m.primitive dp t -
      orderHessian e (F t) 2 (dx + pairPrimitive e F m.primitive dp t) -
      fderiv ℝ m.field
        (t, (q, (trivialScale e).inclusion (x + pairPrimitive e F m.primitive p t)))
        (0, (dq, (trivialScale e).inclusion (dx + pairPrimitive e F m.primitive dp t))))

omit [ConnectedSpace M] in
/-- The forms of the brackets of the gauge fixing vanish. -/
theorem orderForms_gauge (t : ℝ) (y z : Completion (PairFields e)) :
    orderForms e (le_refl 2) (m.gauge t y z) = 0 := by
  refine ((trivialScale e).denseRange_embed 2).induction_on y
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
  refine ((trivialScale e).denseRange_embed 2).induction_on z
    (isClosed_eq (by fun_prop) (by fun_prop)) fun v => ?_
  rw [m.gauge_embed, orderForms_embed]
  refine (congrArg _ (FrameFields.ext' (funext fun a => ?_))).trans (map_zero _)
  simp [formPart_apply, inverseRoot, formValue_formValue]

omit [ConnectedSpace M] in
/-- The forms of the terms beside the principal part. -/
theorem orderForms_movingForcing (t : ℝ) (q : X) (u v : Completion (PairFields e)) :
    orderForms e (le_refl 2) (movingForcing e F r R m.field m.gauge m.drift m.highDrift
        (t, (q, (u, v)))) =
      orderForms e (le_refl 2) ((r * Real.tanh t) • v + cutWeight r R t • frameRate e F t u +
        fderiv ℝ m.field (t, (q, (trivialScale e).inclusion u)) (cutWeight r R t, (0, v))) := by
  simp only [movingForcing, map_add, map_sub, sub_apply, ContinuousLinearMap.id_apply,
    orderForms_orderForms, sub_self, sub_zero, m.orderForms_gauge, add_zero]

omit [ConnectedSpace M] in
/-- The derivative of the forms of the terms beside the principal part. -/
theorem orderForms_fderiv_movingForcing (t : ℝ) (z dz : X × (Completion (PairFields e) ×
    Completion (PairFields e))) :
    orderForms e (le_refl 2) (fderiv ℝ
        (fun z => movingForcing e F r R m.field m.gauge m.drift m.highDrift (t, z)) z dz) =
      orderForms e (le_refl 2) ((r * Real.tanh t) • dz.2.2 +
        cutWeight r R t • frameRate e F t dz.2.1 +
        (fderiv ℝ (fderiv ℝ m.field) (t, (z.1, (trivialScale e).inclusion z.2.1))
            (0, (dz.1, (trivialScale e).inclusion dz.2.1)) (cutWeight r R t, (0, z.2.2)) +
          fderiv ℝ m.field (t, (z.1, (trivialScale e).inclusion z.2.1)) (0, (0, dz.2.2)))) := by
  obtain ⟨q, u, v⟩ := z
  obtain ⟨dq, du, dv⟩ := dz
  set P := orderForms e (le_refl 2)
  set i := (trivialScale e).inclusion
  have hline : HasDerivAt (fun s : ℝ => (t, ((q, (u, v)) + s • (dq, (du, dv)))))
      ((0 : ℝ), (dq, (du, dv))) 0 :=
    (hasDerivAt_const 0 t).prodMk (by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (dq, (du, dv))).const_add (q, (u, v)))
  have h1 : HasDerivAt (fun s : ℝ => P (movingForcing e F r R m.field m.gauge m.drift m.highDrift
      (t, ((q, (u, v)) + s • (dq, (du, dv))))))
      (P (fderiv ℝ (fun z => movingForcing e F r R m.field m.gauge m.drift m.highDrift (t, z))
        (q, (u, v)) (dq, (du, dv)))) 0 := by
    refine P.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_
    exact (((m.isTimeMap_forcing.contDiff.comp (contDiff_prodMk_right t)).differentiable (by simp)
      (q, (u, v))).hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ)
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (dq, (du, dv))).const_add (q, (u, v)))
        (by simp)
  refine h1.unique (HasDerivAt.congr_of_eventuallyEq ?_
    (.of_forall fun s => m.orderForms_movingForcing t _ _ _))
  refine P.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_
  have hu : HasDerivAt (fun s : ℝ => u + s • du) du 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const du).const_add u
  have hv : HasDerivAt (fun s : ℝ => v + s • dv) dv 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dv).const_add v
  have hq : HasDerivAt (fun s : ℝ => q + s • dq) dq 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dq).const_add q
  refine ((hv.const_smul (r * Real.tanh t)).fun_add
    (((frameRate e F t).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hu).const_smul
      (cutWeight r R t))).fun_add ?_
  have h2 := SecondDerivative.hasDerivAt_fderiv_apply (φ := m.field)
    (V := fun s : ℝ => (t, (q + s • dq, i (u + s • du))))
    (v := fun s : ℝ => (cutWeight r R t, ((0 : X), v + s • dv)))
    m.isTimeMap_field.contDiff.contDiffAt
    ((hasDerivAt_const 0 t).prodMk (hq.prodMk (i.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hu)))
    ((hasDerivAt_const 0 (cutWeight r R t)).prodMk ((hasDerivAt_const 0 (0 : X)).prodMk hv))
  simpa using h2

omit [ConnectedSpace M] in
/-- The forms of the row of paths of the derivative. -/
theorem orderForms_row (t : ℝ) :
    orderForms e (le_refl 2) ((fderiv ℝ m.map (q, (x, p)) (dq, (dx, dp))).1 t) =
      orderForms e (le_refl 2) (pairRhs e F m.primitive dp t -
        ((r * Real.tanh t) • pairVelocity e F m.primitive dp t +
          cutWeight r R t • frameRate e F t (dx + pairPrimitive e F m.primitive dp t) +
          (fderiv ℝ (fderiv ℝ m.field)
              (t, (q, (trivialScale e).inclusion (x + pairPrimitive e F m.primitive p t)))
              (0, (dq, (trivialScale e).inclusion (dx + pairPrimitive e F m.primitive dp t)))
              (cutWeight r R t, ((0 : X), pairVelocity e F m.primitive p t)) +
            fderiv ℝ m.field
              (t, (q, (trivialScale e).inclusion (x + pairPrimitive e F m.primitive p t)))
              (0, ((0 : X), pairVelocity e F m.primitive dp t))))) :=
  ((congrArg (orderForms e (le_refl 2)) (m.fderiv_map_fst q x p dq dx dp t)).trans
    (map_sub _ _ _)).trans ((congrArg (orderForms e (le_refl 2) (pairRhs e F m.primitive dp t) - ·)
      (m.orderForms_fderiv_movingForcing t _ _)).trans (map_sub _ _ _).symm)

omit [ConnectedSpace M] in
/-- The path of a tangent vector one order lower moves by the weighted velocity. -/
theorem hasDerivAt_inclusion_point (t : ℝ) :
    HasDerivAt (fun s => (trivialScale e).inclusion (dx + pairPrimitive e F m.primitive dp s))
      (Real.exp (-weightLog r t) • pairVelocity e F m.primitive dp t) t :=
  ((m.hasDerivAt_primitive (pairVelocity e F m.primitive dp) t).const_add
    ((trivialScale e).inclusion dx)).congr_of_eventuallyEq
    (.of_forall fun s => by simp only [map_add, inclusion_pairPrimitive])

omit [ConnectedSpace M] in
/-- The weighted velocity tested against a field. -/
theorem hasDerivAt_inner_velocity (φ : PairFields e) (t : ℝ) :
    HasDerivAt (fun s => ⟪pairVelocity e F m.primitive dp s, toCompletion φ⟫)
      (⟪pairRhs e F m.primitive dp t, toCompletion φ⟫ -
        ⟪pairVelocity e F m.primitive dp t, movingOrderHessian e F 2 t φ⟫) t := by
  refine (isWeakPath_pair dp φ t).congr_deriv ?_
  simp

variable (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R)

omit [ConnectedSpace M] in
include hl hr in
/-- The cut weight against the weight on the rate of the frames and the second derivative. -/
theorem smul_cutWeight_rate (t : ℝ) (δ v : Completion (PairFields e))
    (z : X × Completion (PairFields e)) (dz : X × Completion (PairFields e)) :
    (Real.exp (-weightLog r t) * cutWeight r R t) • frameRate e F t δ = frameRate e F t δ ∧
      Real.exp (-weightLog r t) •
          fderiv ℝ (fderiv ℝ m.field) (t, z) (0, dz) (cutWeight r R t, ((0 : X), v)) =
        fderiv ℝ (fderiv ℝ m.field) (t, z)
          (1, ((0 : X), Real.exp (-weightLog r t) • v)) (0, dz) := by
  have h : Real.exp (-weightLog r t) * cutWeight r R t = 1 ∨ R < |t| := by
    rcases le_or_gt |t| R with ht | ht
    · refine .inl ?_
      rw [cutWeight_of_abs_le (by linarith), ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    · exact .inr ht
  refine ⟨?_, (smul_fderiv_fderiv_cut m.isTimeMap_field.contDiff z
    (h.imp id fun ht q => m.fderiv_field_time t q ht) dz ((0 : X), v)).trans
      (by rw [Prod.smul_mk, smul_zero])⟩
  rcases h with h | h
  · rw [h, one_smul]
  · rw [(isBddSmooth_frameRate hF hl hr).2 t h, zero_apply, smul_zero]

omit [ConnectedSpace M] in
/-- The velocity of the pairing of the moving Hessian of a tangent vector. -/
theorem hasDerivAt_inner_orderHessian (φ : PairFields e) (t : ℝ) :
    HasDerivAt
      (fun s => ⟪orderHessian e (F s) 2 (dx + pairPrimitive e F m.primitive dp s), toCompletion φ⟫)
      (⟪frameRate e F t (dx + pairPrimitive e F m.primitive dp t), toCompletion φ⟫ -
        Real.exp (-weightLog r t) *
          ⟪pairVelocity e F m.primitive dp t, movingOrderHessian e F 2 t φ⟫) t :=
  (hasDerivAt_inner_clm_apply (A := fun s => orderHessian e (F s) 2) (A' := frameRate e F t)
    (δ := fun s => dx + pairPrimitive e F m.primitive dp s)
    (((contDiff_orderHessian F hF 2).differentiable (by simp) t).hasDerivAt)
    (continuous_const.add (pairPrimitive e F m.primitive dp).continuous).continuousAt
    (ξ := toCompletion φ) (η := -movingOrderHessian e F 2 t φ) (ι := (trivialScale e).inclusion)
    (fun y => inner_orderHessian_inclusion F t y φ)
    (m.hasDerivAt_inclusion_point dx dp t)).congr_deriv
    (congrArg (_ + ·) ((inner_neg_right _ _).trans (congrArg Neg.neg (real_inner_smul_left _ _ _)))
      |>.trans (sub_eq_add_neg _ _).symm)

omit [ConnectedSpace M] in
/-- The velocity of the derivative of the field along a point in a tangent vector. -/
theorem hasDerivAt_fderiv_field (t : ℝ) :
    HasDerivAt (fun s => fderiv ℝ m.field
        (s, (q, (trivialScale e).inclusion (x + pairPrimitive e F m.primitive p s)))
        (0, (dq, (trivialScale e).inclusion (dx + pairPrimitive e F m.primitive dp s))))
      (fderiv ℝ (fderiv ℝ m.field)
          (t, (q, (trivialScale e).inclusion (x + pairPrimitive e F m.primitive p t)))
          (1, ((0 : X), Real.exp (-weightLog r t) • pairVelocity e F m.primitive p t))
          (0, (dq, (trivialScale e).inclusion (dx + pairPrimitive e F m.primitive dp t))) +
        fderiv ℝ m.field
          (t, (q, (trivialScale e).inclusion (x + pairPrimitive e F m.primitive p t)))
          (0, ((0 : X), Real.exp (-weightLog r t) • pairVelocity e F m.primitive dp t))) t :=
  SecondDerivative.hasDerivAt_fderiv_apply m.isTimeMap_field.contDiff.contDiffAt
    ((hasDerivAt_id t).prodMk ((hasDerivAt_const t q).prodMk (m.hasDerivAt_inclusion_point x p t)))
    ((hasDerivAt_const t (0 : ℝ)).prodMk ((hasDerivAt_const t dq).prodMk
      (m.hasDerivAt_inclusion_point dx dp t)))

omit [ConnectedSpace M] in
include hl hr in
/-- **The velocity of the forms of the linearised equation** is the unweighted row of paths of the
derivative. -/
theorem hasDerivAt_inner_formRow (ψ : PairFields e) (t : ℝ) :
    HasDerivAt (fun s => ⟪m.formRow q x p dq dx dp s, toCompletion ψ⟫)
      (Real.exp (-weightLog r t) * ⟪orderForms e (le_refl 2)
        ((fderiv ℝ m.map (q, (x, p)) (dq, (dx, dp))).1 t), toCompletion ψ⟫) t := by
  refine (exists_formTest ψ).elim fun φ hφ => ?_
  have h := m.smul_cutWeight_rate hl hr t (dx + pairPrimitive e F m.primitive dp t)
    (pairVelocity e F m.primitive p t)
    (q, (trivialScale e).inclusion (x + pairPrimitive e F m.primitive p t))
    (dq, (trivialScale e).inclusion (dx + pairPrimitive e F m.primitive dp t))
  refine ((hasDerivAt_inner_collect (ξ := toCompletion φ)
    (((hasDerivAt_weightLog r t).fun_neg.exp).congr_deriv (mul_comm _ _))
    (m.hasDerivAt_inner_velocity dp φ t) (m.hasDerivAt_inner_orderHessian dx dp φ t)
    (m.hasDerivAt_fderiv_field q x p dq dx dp t) h.1 h.2
    (fderiv_smul_position (fderiv ℝ m.field _) _ _)).congr_of_eventuallyEq
      (.of_forall fun s => hφ _)).congr_deriv
        (congrArg (fun y => Real.exp (-weightLog r t) * y) ?_)
  exact (hφ _).symm.trans
    (congrArg (fun y => ⟪y, toCompletion ψ⟫) (m.orderForms_row q x p dq dx dp t).symm)

omit [ConnectedSpace M] in
/-- Off the interval the field does not move with the time. -/
theorem field_eq_of_lt {s t : ℝ} (hs : s < -R) (ht : t < -R) (z : X × Completion (PairFields e)) :
    m.field (s, z) = m.field (t, z) := by
  have hd : ∀ y, HasDerivAt (fun y => m.field (y, z)) (fderiv ℝ m.field (y, z) (1, 0)) y :=
    fun y => (m.isTimeMap_field.contDiff.differentiable (by simp) (y, z)).hasFDerivAt
      |>.comp_hasDerivAt y ((hasDerivAt_id y).prodMk (hasDerivAt_const y z))
  refine IsOpen.is_const_of_deriv_eq_zero isOpen_Iio isPreconnected_Iio
    (fun y _ => (hd y).differentiableAt.differentiableWithinAt) (fun y hy => ?_) hs ht
  rw [(hd y).deriv]
  exact m.fderiv_field_time y z (lt_abs.2 (.inr (by linarith [mem_Iio.1 hy])))

omit [ConnectedSpace M] in
/-- One order lower the field of the third order is that of the second. -/
theorem inclusion_highField (t : ℝ) (q : X) (y : Completion (PairFields e)) :
    (trivialScale e).inclusion (m.highField (t, (q, y))) =
      m.field (t, (q, (trivialScale e).inclusion y)) := by
  refine ((trivialScale e).denseRange_embed 3).induction_on y
    (isClosed_eq ((trivialScale e).inclusion.continuous.comp
        (m.isTimeMap_highField.contDiff.continuous.comp (by fun_prop)))
      (m.isTimeMap_field.contDiff.continuous.comp (by fun_prop))) fun u => ?_
  rw [m.highField_embed, (trivialScale e).inclusion_embed 2, (trivialScale e).inclusion_embed 2,
    m.field_embed]

omit [ConnectedSpace M] in
/-- One order lower the forms of the derivative of the high field are those of the field's. -/
theorem inclusion_fderiv_highForms (t : ℝ) (c : Completion (PairFields e)) :
    (trivialScale e).inclusion (fderiv ℝ (fun z : X × Completion (PairFields e) =>
      orderForms e (n := 3) (by norm_num) (m.highField (t, z)) - c) (q, x) (dq, dx)) =
      orderForms e (le_refl 2) (fderiv ℝ m.field (t, (q, (trivialScale e).inclusion x))
        (0, (dq, (trivialScale e).inclusion dx))) := by
  have hs : HasDerivAt (fun s : ℝ => (q, x) + s • (dq, dx)) (dq, dx) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (dq, dx)).const_add (q, x)
  have h1 := (trivialScale e).inclusion.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((((orderForms e (n := 3) (by norm_num)).hasFDerivAt.comp (q, x)
      ((m.isTimeMap_highField.contDiff.differentiable (by simp) (t, (q, x))).hasFDerivAt.comp
        (q, x) (hasFDerivAt_prodMk_right t (q, x)))).sub_const c).differentiableAt
          |>.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hs (by simp))
  refine h1.unique (HasDerivAt.congr_of_eventuallyEq (f := fun s : ℝ => orderForms e (le_refl 2)
    (m.field (t, (q + s • dq, (trivialScale e).inclusion (x + s • dx)))) -
      (trivialScale e).inclusion c) ?_ (.of_forall fun s => ?_))
  · exact ((orderForms e (le_refl 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((m.isTimeMap_field.contDiff.differentiable (by simp)
        (t, (q, (trivialScale e).inclusion x))).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
          ((hasDerivAt_const 0 t).prodMk (((ContinuousLinearMap.id ℝ X).prodMap
            (trivialScale e).inclusion).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hs))
          (by simp))).sub_const ((trivialScale e).inclusion c)
  · simp only [Function.comp_apply, map_sub, inclusion_orderForms (le_refl 2),
      m.inclusion_highField]
    rfl

omit [ConnectedSpace M] in
/-- The forms of the brackets of the early gauge fixing vanish. -/
theorem orderForms_inclusion_highGauge (t : ℝ) (y : Completion (PairFields e)) :
    orderForms e (le_refl 2) ((trivialScale e).inclusion (m.highGauge t
      ((trivialScale e).embed 3 (formField e α hα)) y)) = 0 := by
  refine ((trivialScale e).denseRange_embed 3).induction_on y
    (isClosed_eq ((orderForms e (le_refl 2)).continuous.comp
      ((trivialScale e).inclusion.continuous.comp
        (m.highGauge t ((trivialScale e).embed 3 (formField e α hα))).continuous))
      continuous_const) fun u => ?_
  rw [m.highGauge_embed, (trivialScale e).inclusion_embed 2, orderForms_embed]
  refine (congrArg _ (FrameFields.ext' (funext fun a => ?_))).trans (map_zero _)
  simp [formPart_apply, inverseRoot, formValue_formValue]

omit [ConnectedSpace M] in
/-- The Hessian of the frame `e` between two orders is the identity and the shift. -/
theorem orderHessian_self (y : Completion (PairFields e)) :
    orderHessian e e 2 y = y + (trivialScale e).shiftConst • (trivialScale e).inclusion y := by
  refine ((trivialScale e).denseRange_embed 3).induction_on y
    (isClosed_eq (orderHessian e e 2).continuous (continuous_id.add
      ((trivialScale e).inclusion.continuous.const_smul (trivialScale e).shiftConst))) fun u => ?_
  rw [orderHessian_embed, (trivialScale e).inclusion_embed 2,
    show (trivialScale e).embed 3 u =
      (trivialScale e).embed 2 ((trivialScale e).shiftEquiv u) by
    simp [SolvableOperator.embed_apply, pow_succ],
    ← map_smul, ← map_add, SolvableOperator.shiftEquiv_apply, sub_add_cancel,
    frameHessian_apply]
  rw [show (frameFields e e).symm u = u from
    (LinearIsometryEquiv.symm_apply_eq _).2 (frameFields_self e u).symm, frameFields_self]

variable (hFm : F (-R) = e)

omit [ConnectedSpace M] in
include hl hFm in
/-- The forms of the derivative of the row of the early end. -/
theorem orderForms_fderiv_map_snd :
    orderForms e (le_refl 2) (fderiv ℝ m.map (q, (x, p)) (dq, (dx, dp))).2 =
      orderForms e (le_refl 2) (orderHessian e (F (-(R + 1))) 2 dx +
        fderiv ℝ m.field (-(R + 1), (q, (trivialScale e).inclusion x))
          (0, (dq, (trivialScale e).inclusion dx))) := by
  rw [m.fderiv_map_snd, hl (-(R + 1)) (by linarith), hFm, orderHessian_self,
    map_add (trivialScale e).inclusion, m.inclusion_fderiv_highForms]
  simp only [map_add, map_sub, map_smul, m.orderForms_inclusion_highGauge, orderForms_orderForms,
    add_zero, show orderForms e (n := 3) (by norm_num) =
      orderForms e ((le_refl 2).trans (Nat.le_succ 2)) from rfl,
    inclusion_orderForms (le_refl 2), add_smul, add_sub_cancel_right]
  abel

omit [ConnectedSpace M] in
/-- The points of a tangent vector one order lower start at the early end. -/
theorem tendsto_inclusion_point :
    Tendsto (fun s => (trivialScale e).inclusion (dx + pairPrimitive e F m.primitive dp s)) atBot
      (𝓝 ((trivialScale e).inclusion dx)) := by
  simpa [map_add, inclusion_pairPrimitive] using
    (m.tendsto_primitive_atBot (pairVelocity e F m.primitive dp)).const_add
      ((trivialScale e).inclusion dx)

omit [ConnectedSpace M] in
/-- Off the interval the derivative of the field in the position does not move with the time. -/
theorem fderiv_field_eq_of_lt {s t : ℝ} (hs : s < -R) (ht : t < -R)
    (z dz : X × Completion (PairFields e)) :
    fderiv ℝ m.field (s, z) (0, dz) = fderiv ℝ m.field (t, z) (0, dz) := by
  have h := fun y => ((m.isTimeMap_field.contDiff.differentiable (by simp)
    (y, z)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right y z))
  exact congrArg (fun L => L dz) ((h s).unique ((h t).congr_of_eventuallyEq
    (.of_forall fun z => m.field_eq_of_lt hs ht z)))

omit [ConnectedSpace M] in
/-- The early limit of the derivative of the field along a point in a tangent vector. -/
theorem tendsto_fderiv_field :
    Tendsto (fun s => fderiv ℝ m.field
        (-(R + 1), (q, (trivialScale e).inclusion (x + pairPrimitive e F m.primitive p s)))
        (0, (dq, (trivialScale e).inclusion (dx + pairPrimitive e F m.primitive dp s)))) atBot
      (𝓝 (fderiv ℝ m.field (-(R + 1), (q, (trivialScale e).inclusion x))
        (0, (dq, (trivialScale e).inclusion dx)))) := by
  have hp : Continuous fun z : Completion (PairFields e) × Completion (PairFields e) =>
      fderiv ℝ m.field (-(R + 1), (q, z.1)) ((0 : ℝ), (dq, z.2)) :=
    ((m.isTimeMap_field.contDiff.continuous_fderiv (by simp)).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_fst))).clm_apply
        (continuous_const.prodMk (continuous_const.prodMk continuous_snd))
  exact (hp.tendsto (_, _)).comp
    ((m.tendsto_inclusion_point x p).prodMk_nhds (m.tendsto_inclusion_point dx dp))

omit [ConnectedSpace M] in
include hl hFm in
/-- **The early limit** of the forms of the linearised equation is minus the forms of the row of
the early end. -/
theorem tendsto_inner_formRow_atBot (hr0 : 0 < r) (ψ : PairFields e) :
    Tendsto (fun s => ⟪m.formRow q x p dq dx dp s, toCompletion ψ⟫) atBot
      (𝓝 (-⟪orderForms e (le_refl 2) (fderiv ℝ m.map (q, (x, p)) (dq, (dx, dp))).2,
        toCompletion ψ⟫)) := by
  refine (exists_formTest ψ).elim fun φ hφ => ?_
  rw [m.orderForms_fderiv_map_snd q x p dq dx dp hl hFm, hφ, inner_add_left,
    inner_orderHessian_inclusion, neg_add, ← sub_eq_add_neg, neg_eq_zero_sub]
  have h1 : Tendsto (fun s => Real.exp (-weightLog r s) *
      ⟪pairVelocity e F m.primitive dp s, toCompletion φ⟫) atBot (𝓝 0) :=
    (tendsto_exp_neg_weightLog_atBot hr0).zero_mul_isBoundedUnder_le (isBoundedUnder_of
      ⟨‖pairVelocity e F m.primitive dp‖ * ‖toCompletion φ‖, fun s => by
        refine le_trans (le_of_eq ?_) ((norm_inner_le_norm (𝕜 := ℝ) _ (toCompletion φ)).trans
          (mul_le_mul_of_nonneg_right ((pairVelocity e F m.primitive dp).norm_coe_le_norm s)
            (norm_nonneg _)))
        simp⟩)
  have h2 := ((m.tendsto_inclusion_point dx dp).inner (𝕜 := ℝ) (tendsto_const_nhds
    (x := -movingOrderHessian e F 2 (-(R + 1)) φ)))
  have h3 := m.tendsto_fderiv_field q x p dq dx dp
  refine ((h1.sub h2).sub (h3.inner (𝕜 := ℝ) tendsto_const_nhds)).congr' ?_
  filter_upwards [eventually_lt_atBot (-R), eventually_lt_atBot (-(R + 1))] with s hs hs'
  simp only [formRow, hφ, inner_sub_left, real_inner_smul_left, inner_orderHessian_inclusion,
    movingOrderHessian, hl s hs.le, hl (-(R + 1)) (by linarith [hs]),
    m.fderiv_field_eq_of_lt hs (show -(R + 1) < -R by linarith)]

omit [ConnectedSpace M] in
include hl hr hFm in
/-- **The identity.**  With no forms in the row of the early end and `exp φ` times the velocity of
`g`, starting at zero, as the forms of the row of paths, the forms of the linearised equation are
`g`. -/
theorem formRow_eq_of_primitive (hr0 : 0 < r)
    (h2 : orderForms e (le_refl 2) (fderiv ℝ m.map (q, (x, p)) (dq, (dx, dp))).2 = 0)
    {g g' : ℝ → Completion (PairFields e)} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg0 : Tendsto g atBot (𝓝 0))
    (h1 : ∀ t, orderForms e (le_refl 2) ((fderiv ℝ m.map (q, (x, p)) (dq, (dx, dp))).1 t) =
      Real.exp (weightLog r t) • g' t) (t : ℝ) :
    m.formRow q x p dq dx dp t = g t := by
  refine sub_eq_zero.1 (Completion.denseRange_coe.eq_zero_of_inner_left ℝ fun ψ => ?_)
  have hd : ∀ s, HasDerivAt
      (fun s => ⟪m.formRow q x p dq dx dp s - g s, toCompletion ψ⟫) 0 s := fun s => by
    simp only [inner_sub_left]
    refine ((m.hasDerivAt_inner_formRow q x p dq dx dp hl hr ψ s).fun_sub
      ((hg s).inner ℝ (hasDerivAt_const s (toCompletion ψ)))).congr_deriv ?_
    rw [h1, real_inner_smul_left, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      one_mul, inner_zero_right, zero_add, sub_self]
  have h0 : Tendsto (fun s => ⟪m.formRow q x p dq dx dp s - g s, toCompletion ψ⟫) atBot (𝓝 0) := by
    simpa only [inner_sub_left, h2, inner_zero_left, neg_zero, sub_zero] using
      (m.tendsto_inner_formRow_atBot q x p dq dx dp hl hFm hr0 ψ).sub
        (hg0.inner (tendsto_const_nhds (x := toCompletion ψ)))
  have hc := fun s => is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t s
  exact tendsto_nhds_unique (tendsto_const_nhds.congr hc) h0

end MovingVelocityModel

end FarTopology.InstantonClosed

end
