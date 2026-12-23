/-
Regularity of a moving solution from the derivative of the moving model being onto in the forms.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingDirections
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingVelocityReading
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingVelocityTangent

/-!
# Regularity from the moving model

Read in order zero, the forms of the linearised equation at a tangent vector of the model, with
the directions of the parameter, are those of a right hand side of the damped equation and of a
direction.  So where every row of paths has the forms of a value of the derivative with no forms
in the row of the early end, a path of forms which annihilates the right hand sides and the
directions is orthogonal to each of its bumps, hence zero: right hand sides and directions are all
bounded paths.

## Main results

* `FarTopology.InstantonClosed.MovingVelocityModel.exists_mem_sup_of_tangent`: the order zero.
* `FarTopology.InstantonClosed.MovingVelocityModel.sup_fieldDirections_eq_top_of_range`: onto.
-/

open Set Module Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- An integral of a bump against squares vanishes only if they vanish where it is one. -/
theorem eq_zero_of_integral_bump_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p : ℝ → H} (hp : Continuous p) {t₀ : ℝ} (χ : ContDiffBump t₀)
    (h : ∫ t, χ t * ⟪p t, p t⟫ = 0) : p t₀ = 0 := by
  have hc : Continuous fun t => χ t * ⟪p t, p t⟫ := χ.continuous.mul (hp.inner hp)
  have hz := (integral_eq_zero_iff_of_nonneg (fun t => mul_nonneg χ.nonneg real_inner_self_nonneg)
    (hc.integrable_of_hasCompactSupport χ.hasCompactSupport.mul_right)).1 h
  have h0 := congrFun (hc.ae_eq_iff_eq volume continuous_zero |>.1 hz) t₀
  simp only [Pi.zero_apply, χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le),
    one_mul] at h0
  exact inner_self_eq_zero.1 h0

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [ConnectedSpace M] in
/-- The second order embedding is a right inverse of two inclusions. -/
theorem inclusion_sq_embed (v : PairFields e) :
    ((trivialScale e).inclusion ^ 2) ((trivialScale e).embed 2 v) =
      (v : Completion (PairFields e)) := by
  simpa [SolvableOperator.embed_zero] using (trivialScale e).inclusion_pow_embed 0 2 v

omit [ConnectedSpace M] in
/-- In order zero the forms of the second order are the forms. -/
theorem inclusion_sq_orderForms (x : Completion (PairFields e)) :
    ((trivialScale e).inclusion ^ 2) (orderForms e (le_refl 2) x) =
      (isJetBounded_formPart (e := e)).extension (((trivialScale e).inclusion ^ 2) x) := by
  refine ((trivialScale e).denseRange_embed 2).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
  rw [orderForms_embed, inclusion_sq_embed, inclusion_sq_embed, IsJetBounded.extension_coe]

omit [ConnectedSpace M] in
/-- In the second order a section of forms has a continuous derivative of forms. -/
theorem exists_hasDerivAt_smoothField {c : smoothPaths M} (hc : (c : PairPath M) ∈ sections e)
    (hc1 : ∀ t x, ((c : PairPath M) t).1 x = 0) :
    ∃ p' : ℝ → Completion (PairFields e), Continuous p' ∧
      (∀ t, HasDerivAt (fun s => (trivialScale e).embed 2 (smoothField e c s)) (p' t) t) ∧
      (∀ t, orderForms e (le_refl 2) ((trivialScale e).embed 2 (smoothField e c t)) =
        (trivialScale e).embed 2 (smoothField e c t)) ∧
      ∀ t, orderForms e (le_refl 2) (p' t) = p' t := by
  obtain ⟨δ, hδ, hcw⟩ := mem_sections_iff.1 hc
  have hb : IsBddPairPath e (c : PairPath M) := by
    simpa [weightExponent] using isBddPairPath_exp_smul_of_le (a := -δ) (b := δ) (a' := 0)
      (b' := 0) (neg_nonpos.2 hδ.le) hδ.le hcw
  have hpf : ∀ t, hb.fieldPath t = smoothField e c t := fun t =>
    toPair_injective (by rw [hb.toPair_fieldPath, toPair_smoothField])
  have hd : ∀ t, HasDerivAt (fun s => (trivialScale e).embed 2 (smoothField e c s))
      ((trivialScale e).embed 2 (hb.timeDeriv.fieldPath t)) t := fun t =>
    (hb.hasDerivAt_fieldPath (isConnection_trivial (M := M)) 2 t).congr_of_eventuallyEq
      (.of_forall fun s => congrArg ((trivialScale e).embed 2) (hpf s).symm)
  have hP : ∀ t, orderForms e (le_refl 2) ((trivialScale e).embed 2 (smoothField e c t)) =
      (trivialScale e).embed 2 (smoothField e c t) := fun t => by
    rw [orderForms_embed, formPart_smoothField hc1]
  refine ⟨_, hb.timeDeriv.continuous_embed_fieldPath (isConnection_trivial (M := M)) 2, hd, hP,
    fun t => ?_⟩
  exact ((orderForms e (le_refl 2)).hasFDerivAt.comp_hasDerivAt t (hd t)).unique
    ((hd t).congr_of_eventuallyEq (.of_forall fun s => hP s))

omit [ConnectedSpace M] in
/-- A section is continuous in order zero. -/
theorem continuous_coe_smoothField {c : smoothPaths M} (hc : (c : PairPath M) ∈ sections e) :
    Continuous fun t => (smoothField e c t : Completion (PairFields e)) := by
  obtain ⟨δ, hδ, hcw⟩ := mem_sections_iff.1 hc
  have hb : IsBddPairPath e (c : PairPath M) := by
    simpa [weightExponent] using isBddPairPath_exp_smul_of_le (a := -δ) (b := δ) (a' := 0)
      (b' := 0) (neg_nonpos.2 hδ.le) hδ.le hcw
  refine (((trivialScale e).inclusion ^ 2).continuous.comp
    (hb.continuous_embed_fieldPath (isConnection_trivial (M := M)) 2)).congr fun t => ?_
  rw [Function.comp_apply, show hb.fieldPath t = smoothField e c t from
    toPair_injective (by rw [hb.toPair_fieldPath, toPair_smoothField])]
  exact inclusion_sq_embed _

/-- The weighted derivative of a bump of a differentiable path is a bounded path, and the bump
has the product rule and vanishes at the early end. -/
theorem exists_bumpRow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P P' : ℝ → E}
    (hP'c : Continuous P') (hd : ∀ t, HasDerivAt P (P' t) t) (r : ℝ) {t₀ : ℝ}
    (χ : ContDiffBump t₀) :
    (∃ f : ℝ →ᵇ E, ∀ t, f t = Real.exp (weightLog r t) • (χ t • P' t + deriv χ t • P t)) ∧
      (∀ t, HasDerivAt (fun s => χ s • P s) (χ t • P' t + deriv χ t • P t) t) ∧
      Tendsto (fun s => χ s • P s) atBot (𝓝 0) := by
  have hχ : ContDiff ℝ ∞ (χ : ℝ → ℝ) := χ.contDiff
  have hfs : HasCompactSupport
      fun t => Real.exp (weightLog r t) • (χ t • P' t + deriv χ t • P t) :=
    (χ.hasCompactSupport.smul_right.add χ.hasCompactSupport.deriv.smul_right).smul_left
  have hfc : Continuous fun t => Real.exp (weightLog r t) • (χ t • P' t + deriv χ t • P t) :=
    (continuous_iff_continuousAt.2 fun t => ((hasDerivAt_weightLog r t).exp).continuousAt).smul
      ((χ.continuous.smul hP'c).add ((hχ.continuous_deriv (by simp)).smul
        (continuous_iff_continuousAt.2 fun t => (hd t).continuousAt)))
  obtain ⟨Cf, hCf⟩ := hfs.exists_bound_of_continuous hfc
  refine ⟨⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hfc Cf hCf, fun _ => rfl⟩,
    fun t => ((hχ.differentiable (by simp) t).hasDerivAt).fun_smul (hd t),
    tendsto_const_nhds.congr' ((eventually_lt_atBot (t₀ - χ.rOut)).mono fun s hs => ?_)⟩
  dsimp only
  rw [χ.zero_of_le_dist (show χ.rOut ≤ dist s t₀ by
    rw [Real.dist_eq]; exact le_abs.2 (Or.inr (by linarith))), zero_smul]

omit [ConnectedSpace M] in
/-- The Hessians of the frames are a bounded path in the second order. -/
theorem exists_boundedHessian {F : ℝ → OrientedFrame o} {R : ℝ}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R) :
    ∃ H : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      ∀ t, H t = orderHessian e (F t) 2 := by
  have h := isBddSmooth_orderHessian F hF hl hr 2 0
  exact h.exists_bound.elim fun CH hCH =>
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ h.continuous CH hCH, fun _ => rfl⟩

/-- The algebra of a row in the weak equation. -/
theorem inner_weakRow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {x y z p : H}
    {a c : ℝ} (hy : ⟪y, p⟫ = -c) : a * ⟪p, x⟫ = ⟪a • x - y + z, p⟫ - c - ⟪z, p⟫ := by
  rw [inner_add_left, inner_sub_left, real_inner_smul_left, hy, real_inner_comm]
  ring

omit [ConnectedSpace M] in
/-- The row of a tangent vector in the weak equation. -/
theorem weakRow_eq (F : ℝ → OrientedFrame o) (t a : ℝ) {V u g v : Completion (PairFields e)}
    {L : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} (φ : PairFields e)
    (hg : g = a • ((trivialScale e).inclusion ^ 2) V -
      ((trivialScale e).inclusion ^ 2) (orderHessian e (F t) 2 u) +
      L (((trivialScale e).inclusion ^ 3) u))
    (hv : v = ((trivialScale e).inclusion ^ 3) u) :
    a * ⟪toCompletion φ, ((trivialScale e).inclusion ^ 2) V⟫ =
      ⟪g, toCompletion φ⟫ - ⟪v, Cylinder.movingHessian e F t φ⟫ - ⟪L v, toCompletion φ⟫ := by
  subst hg hv
  exact inner_weakRow ((inner_inclusion_orderHessian e (F t) 2 u φ).trans
    ((neg_neg _).symm.trans (congrArg Neg.neg (inner_neg_right _ _).symm)))

omit [ConnectedSpace M] in
/-- A velocity and a primitive give a bounded row and its primitive in order zero. -/
theorem exists_rowPath {F : ℝ → OrientedFrame o} {R r : ℝ}
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R) (hr0 : 0 ≤ r)
    (V P : FieldPaths e) (c : Completion (PairFields e)) :
    ∃ g v : FieldPaths e, (∀ t, g t = Real.exp (-weightLog r t) •
        ((trivialScale e).inclusion ^ 2) (V t) -
      ((trivialScale e).inclusion ^ 2) (orderHessian e (F t) 2 (c + P t)) +
      B t (((trivialScale e).inclusion ^ 3) (c + P t))) ∧
      ∀ t, v t = ((trivialScale e).inclusion ^ 3) (c + P t) := by
  have hexpc : Continuous fun t => Real.exp (-weightLog r t) :=
    continuous_iff_continuousAt.2 fun t =>
      ((hasDerivAt_weightLog r t).fun_neg.exp).continuousAt
  have hexp : ∀ t, |Real.exp (-weightLog r t)| ≤ 1 := fun t => by
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hr0
      (Real.log_nonneg (Real.one_le_cosh t))))
  refine (exists_boundedHessian hF hl hr).elim fun H hH => ?_
  let δ := BoundedContinuousFunction.const ℝ c + P
  exact ⟨mulOp (scalePath _ hexpc hexp
      (BoundedContinuousFunction.const ℝ ((trivialScale e).inclusion ^ 2))) V -
      mulOp (BoundedContinuousFunction.const ℝ ((trivialScale e).inclusion ^ 2)) (mulOp H δ) +
      mulOp B (mulOp (BoundedContinuousFunction.const ℝ ((trivialScale e).inclusion ^ 3)) δ),
    mulOp (BoundedContinuousFunction.const ℝ ((trivialScale e).inclusion ^ 3)) δ,
    fun t => by rw [← hH]; rfl, fun t => rfl⟩

omit [ConnectedSpace M] in
/-- Three inclusions are two after one, paired with a test vector. -/
theorem inner_inclusion_cube (x p : Completion (PairFields e)) :
    ⟪((trivialScale e).inclusion ^ 3) x, p⟫ =
      ⟪p, ((trivialScale e).inclusion ^ 2) ((trivialScale e).inclusion x)⟫ := by
  rw [real_inner_comm, pow_succ, mul_apply_eq_comp]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : ℝ → OrientedFrame o}
  {hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b}
  {G : X → ℝ → Form M → Form M} {hG : ∀ q t b, IsConnection b → IsConnection (G q t b)}
  {α : Form M} {hα : IsConnection α} {r R : ℝ}

namespace MovingVelocityModel

variable {m : MovingVelocityModel e F hF G hG hα r R} {q : X} {C : ℝ → Form M}
  {hC : ∀ t, IsConnection (C t)} {w : Completion (PairFields e) × velocityPairs e F m.primitive}
  (hw : m.Reads C hC w) (hR : 0 ≤ R) (hl : ∀ t, t ≤ -R → F t = F (-R))
  (hr : ∀ t, R ≤ t → F t = F R) {K : ℝ → End ℝ (PairFields e)}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  (hK : IsZeroOrderPath isConnection_trivial K B)
  (hlin : ∀ t v, orderForms e (le_refl 2) (fderiv ℝ m.field
      (t, (q, (trivialScale e).embed 2 (formField e (C t) (hC t))))
      (0, ((0 : X), (trivialScale e).embed 2 v))) =
    (trivialScale e).embed 2 (-formPart (K t v)))
  {Q : Submodule ℝ X} {σ : X →ₗ[ℝ] smoothPaths M}
  (hσ : ∀ dq ∈ Q, (σ dq : PairPath M) ∈ sections e)
  (hdir : ∀ dq ∈ Q, ∀ t, orderForms e (le_refl 2) (fderiv ℝ m.field
      (t, (q, (trivialScale e).embed 2 (formField e (C t) (hC t)))) (0, (dq, 0))) =
    (trivialScale e).embed 2 (-formPart (pathPairFields e F (σ dq) t)))

include hw hK hlin in
omit [ConnectedSpace M] in
/-- In order zero the derivative of the field in the point is minus the term of order zero. -/
theorem inclusion_sq_fderiv_field (t : ℝ) (X₂ : Completion (PairFields e)) :
    ((trivialScale e).inclusion ^ 2) (orderForms e (le_refl 2) (fderiv ℝ m.field
        (t, (q, (trivialScale e).inclusion (w.1 + pairPrimitive e F m.primitive w.2 t)))
        (0, ((0 : X), X₂)))) =
      -(isJetBounded_formPart (e := e)).extension
        (B t (((trivialScale e).inclusion ^ 2) X₂)) := by
  rw [hw t, (trivialScale e).inclusion_embed 2]
  refine ((trivialScale e).denseRange_embed 2).induction_on X₂ (isClosed_eq ?_ ?_) fun v => ?_
  · exact ((trivialScale e).inclusion ^ 2).continuous.comp
      ((orderForms e (le_refl 2)).continuous.comp ((fderiv ℝ m.field _).continuous.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))))
  · exact ((isJetBounded_formPart (e := e)).extension.continuous.comp
      ((B t).continuous.comp ((trivialScale e).inclusion ^ 2).continuous)).neg
  rw [hlin, inclusion_sq_embed, inclusion_sq_embed, hK.apply_coe, IsJetBounded.extension_coe,
    Completion.coe_neg]

omit [ConnectedSpace M] in
/-- A functional of a tangent vector has the weighted functional of its velocity as derivative. -/
theorem hasDerivAt_functional_tangent (L : Completion (PairFields e) →L[ℝ] ℝ)
    (dx : Completion (PairFields e)) (dp : velocityPairs e F m.primitive) (t : ℝ) :
    HasDerivAt (fun s => L ((trivialScale e).inclusion (dx + pairPrimitive e F m.primitive dp s)))
      (Real.exp (-weightLog r t) * L (pairVelocity e F m.primitive dp t)) t := by
  have hd := L.hasFDerivAt.comp_hasDerivAt t (m.hasDerivAt_inclusion_point dx dp t)
  rwa [map_smul, smul_eq_mul] at hd

omit [ConnectedSpace M] in
/-- A row and a path with the values of a tangent vector solve the weak equation. -/
theorem isWeakPath_of_tangent (dx : Completion (PairFields e))
    (dp : velocityPairs e F m.primitive) {g v : FieldPaths e}
    (hg : ∀ t, g t = Real.exp (-weightLog r t) •
        ((trivialScale e).inclusion ^ 2) (pairVelocity e F m.primitive dp t) -
      ((trivialScale e).inclusion ^ 2)
        (orderHessian e (F t) 2 (dx + pairPrimitive e F m.primitive dp t)) +
      B t (((trivialScale e).inclusion ^ 3) (dx + pairPrimitive e F m.primitive dp t)))
    (hv : ∀ t, v t = ((trivialScale e).inclusion ^ 3) (dx + pairPrimitive e F m.primitive dp t)) :
    IsWeakPath toCompletion (Cylinder.movingHessian e F) B g v := fun φ t => by
  have hd := m.hasDerivAt_functional_tangent
    ((innerSL ℝ (toCompletion φ)).comp ((trivialScale e).inclusion ^ 2)) dx dp t
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at hd
  have hs : ∀ s, ⟪v s, toCompletion φ⟫ = ⟪toCompletion φ, ((trivialScale e).inclusion ^ 2)
      ((trivialScale e).inclusion (dx + pairPrimitive e F m.primitive dp s))⟫ := fun s => by
    exact (congrArg (fun x => ⟪x, toCompletion φ⟫) (hv s)).trans (inner_inclusion_cube _ _)
  exact (hd.congr_of_eventuallyEq (.of_forall hs)).congr_deriv
    (weakRow_eq F t _ φ (hg t) (hv t))

include hl hr in
omit [ConnectedSpace M] in
/-- In order zero a tangent vector gives a right hand side. -/
theorem exists_mem_pathRightHandSides_of_tangent (hr0 : 0 ≤ r) (dx : Completion (PairFields e))
    (dp : velocityPairs e F m.primitive) :
    ∃ g ∈ pathRightHandSides toCompletion (Cylinder.movingHessian e F) B, ∀ t,
      g t = Real.exp (-weightLog r t) •
          ((trivialScale e).inclusion ^ 2) (pairVelocity e F m.primitive dp t) -
        ((trivialScale e).inclusion ^ 2)
          (orderHessian e (F t) 2 (dx + pairPrimitive e F m.primitive dp t)) +
        B t (((trivialScale e).inclusion ^ 3) (dx + pairPrimitive e F m.primitive dp t)) := by
  exact (exists_rowPath (B := B) hF hl hr hr0 (pairVelocity e F m.primitive dp)
    (pairPrimitive e F m.primitive dp) dx).elim fun g h => h.elim fun v h =>
      ⟨g, mem_pathRightHandSides.2 ⟨v, isWeakPath_of_tangent (m := m) dx dp h.1 h.2⟩, h.1⟩

include hw hdir in
omit [ConnectedSpace M] in
/-- In order zero the derivative of the field in the parameter is minus the direction. -/
theorem inclusion_sq_fderiv_field_direction {dq : X} (hdq : dq ∈ Q) (t : ℝ) :
    ((trivialScale e).inclusion ^ 2) (orderForms e (le_refl 2) (fderiv ℝ m.field
        (t, (q, (trivialScale e).inclusion (w.1 + pairPrimitive e F m.primitive w.2 t)))
        (0, (dq, 0)))) =
      -((formPart (pathPairFields e F (σ dq) t) : PairFields e) : Completion (PairFields e)) := by
  rw [hw t, (trivialScale e).inclusion_embed 2, hdir dq hdq, inclusion_sq_embed,
    Completion.coe_neg]

include hw hl hr hK hlin hσ hdir in
/-- **Order zero.**  The forms of the linearised equation at a tangent vector with a direction of
the parameter are the forms of a right hand side and of a direction. -/
theorem exists_mem_sup_of_tangent (hr0 : 0 ≤ r) {dq : X} (hdq : dq ∈ Q)
    (dx : Completion (PairFields e)) (dp : velocityPairs e F m.primitive) :
    ∃ f ∈ pathRightHandSides toCompletion (Cylinder.movingHessian e F) B ⊔
        fieldDirections e F (Q.map σ),
      ∀ t, (isJetBounded_formPart (e := e)).extension (f t) =
        ((trivialScale e).inclusion ^ 2) (m.formRow q w.1 w.2 dq dx dp t) := by
  obtain ⟨k, hk⟩ := exists_boundedFields_frames hF hl hr (hσ dq hdq)
  obtain ⟨g, hg, hgt⟩ := exists_mem_pathRightHandSides_of_tangent (B := B) hl hr hr0 dx dp
  refine ⟨g + k, Submodule.add_mem_sup hg ⟨σ dq, Submodule.mem_map_of_mem hdq, hk⟩, fun t => ?_⟩
  have hsplit : ((0 : ℝ),
      (dq, (trivialScale e).inclusion (dx + pairPrimitive e F m.primitive dp t))) =
      ((0 : ℝ), (dq, (0 : Completion (PairFields e)))) + ((0 : ℝ),
        ((0 : X), (trivialScale e).inclusion (dx + pairPrimitive e F m.primitive dp t))) := by simp
  show (isJetBounded_formPart (e := e)).extension (g t + k t) = _
  simp only [formRow, hsplit, map_add (fderiv ℝ m.field _), map_sub (orderForms e (le_refl 2)),
    map_add (orderForms e (le_refl 2))]
  simp only [map_sub ((trivialScale e).inclusion ^ 2), map_add ((trivialScale e).inclusion ^ 2),
    inclusion_sq_fderiv_field hw hK hlin, inclusion_sq_fderiv_field_direction hw hdir hdq]
  simp only [hgt, hk, map_smul, inclusion_sq_orderForms]
  simp only [IsJetBounded.extension_coe, map_smul, map_add, map_sub, pow_succ,
    pow_zero, one_mul, mul_assoc, mul_apply_eq_comp]
  abel

variable (hFm : F (-R) = e) (hr0 : 0 < r)
  (hrange : ∀ f : FieldPaths e, ∃ dq ∈ Q, ∃ d : Completion (PairFields e) ×
    velocityPairs e F m.primitive,
    (∀ t, orderForms e (le_refl 2) ((fderiv ℝ m.map (q, w) (dq, d)).1 t) =
      orderForms e (le_refl 2) (f t)) ∧
    orderForms e (le_refl 2) (fderiv ℝ m.map (q, w) (dq, d)).2 = 0)

include hl hr hFm hr0 hrange in
omit [ConnectedSpace M] in
/-- The forms of the linearised equation at some tangent vector and direction are a bump of a
bounded path of forms. -/
theorem exists_formRow_eq_bump {c : smoothPaths M} (hc : (c : PairPath M) ∈ sections e)
    (hc1 : ∀ t x, ((c : PairPath M) t).1 x = 0) {t₀ : ℝ} (χ : ContDiffBump t₀) :
    ∃ dq ∈ Q, ∃ (dx : Completion (PairFields e)) (dp : velocityPairs e F m.primitive),
      ∀ t, m.formRow q w.1 w.2 dq dx dp t =
        χ t • (trivialScale e).embed 2 (smoothField e c t) := by
  obtain ⟨p', hp'c, hp2, hP, hP'⟩ := exists_hasDerivAt_smoothField hc hc1
  obtain ⟨⟨f, hf⟩, hg, hg0⟩ := exists_bumpRow hp'c hp2 r χ
  obtain ⟨dq, hdq, ⟨dx, dp⟩, h1, h2⟩ := hrange f
  exact ⟨dq, hdq, dx, dp, fun t => m.formRow_eq_of_primitive q w.1 w.2 dq dx dp hl hr hFm hr0 h2
    hg hg0 (fun s => (h1 s).trans (by rw [hf, map_smul, map_add, map_smul, map_smul, hP, hP'])) t⟩

include hw hl hr hK hlin hσ hdir hFm hr0 hrange in
/-- Some right hand side and direction pair with a bounded path of forms as a bump of it does. -/
theorem exists_mem_sup_inner_eq {c : smoothPaths M} (hc : (c : PairPath M) ∈ sections e)
    (hc1 : ∀ t x, ((c : PairPath M) t).1 x = 0) {t₀ : ℝ} (χ : ContDiffBump t₀) :
    ∃ f ∈ pathRightHandSides toCompletion (Cylinder.movingHessian e F) B ⊔
        fieldDirections e F (Q.map σ),
      ∀ t, ⟪f t, (smoothField e c t : Completion (PairFields e))⟫ =
        χ t * ⟪(smoothField e c t : Completion (PairFields e)),
          (smoothField e c t : Completion (PairFields e))⟫ := by
  obtain ⟨dq, hdq, dx, dp, hrow⟩ := exists_formRow_eq_bump hl hr hFm hr0 hrange hc hc1 χ
  obtain ⟨f, hf, hfeq⟩ := exists_mem_sup_of_tangent hw hl hr hK hlin hσ hdir hr0.le hdq dx dp
  refine ⟨f, hf, fun t => ?_⟩
  rw [← real_inner_smul_left]
  refine inner_smoothField_congr hc1 ?_ t
  rw [hfeq, hrow, map_smul, map_smul, IsJetBounded.extension_coe, formPart_smoothField hc1,
    inclusion_sq_embed]

variable {κ Cκ μp μm : ℝ}
  {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} (hκ : 0 < κ)
  (hp : IsEndGap toCompletion (Cylinder.movingHessian e F R) Bp μp)
  (hm : IsEndGap toCompletion (Cylinder.movingHessian e F (-R)) Bm μm)
  (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ Cκ * Real.exp (-κ * t))
  (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ Cκ * Real.exp (κ * t))
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {α' β' : Form M} {A : ℝ → Form M}
  (hGd : HasChainRule e F (G q))
  (hGc : ∀ g ∈ gaugeGroup M, ∀ t B, IsConnection B →
    G q t (gaugeTransform e g B) = fun a x => star (g x) * G q t B a x * g x)
  (hA : IsPathSolution e F (G q) α' β' A) {d d' : ℝ → ℝ} (hd : ∀ t, HasDerivAt d (d' t) t)
  (hd'c : Continuous d') (hrate : ∀ t x, d' t ≤ d t * (pathVelocity e F t x).trace)
  (hdb : ∃ Q, ∀ t, |d t| ≤ Q)
  (hD : IsMovingOperator e F K fun u t => pathLinearization e F (G q) A u t - (d t • (u t).1, 0))
  {K' : ℝ → End ℝ (PairFields e)}
  {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  (hK' : IsZeroOrderPath isConnection_trivial K' B')
  (hadj : ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) (hBp : ∀ p q, ⟪Bp p, q⟫ = ⟪p, Bp q⟫)
  (hBm : ∀ p q, ⟪Bm p, q⟫ = ⟪p, Bm q⟫)

include hw hR hl hr hK hlin hσ hdir hκ hp hm hKp hKm hM hGd hGc hA hd hd'c hrate hdb hD hK' hadj
  hBp hBm hFm hr0 hrange in
/-- **Right hand sides and directions are everything** where every row of paths has the forms of a
value of the derivative without forms in the row of the early end. -/
theorem sup_fieldDirections_eq_top_of_range :
    pathRightHandSides toCompletion (Cylinder.movingHessian e F) B ⊔
      fieldDirections e F (Q.map σ) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun f₀ => by_contra fun hne => ?_
  obtain ⟨Λ, hΛf, hΛ⟩ := Submodule.exists_le_ker_of_notMem hne
  obtain ⟨c, hc, hc1, -, hΛc⟩ := exists_section_of_annihilates hF hR hl hr hκ hp hm hK hKp hKm hM
    hGd hGc hA hd hd'c hrate hdb hD hK' hadj hBp hBm (le_sup_left.trans hΛ)
  have hc0 : ∀ t₀, (smoothField e c t₀ : Completion (PairFields e)) = 0 := fun t₀ => by
    obtain ⟨f, hf, hfp⟩ := exists_mem_sup_inner_eq hw hl hr hK hlin hσ hdir hFm hr0 hrange hc
      hc1 (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump t₀)
    exact eq_zero_of_integral_bump_sq (continuous_coe_smoothField hc) _
      ((integral_congr_ae (Eventually.of_forall fun t => (hfp t).symm)).trans
        ((hΛc f).symm.trans (LinearMap.mem_ker.1 (hΛ hf))))
  refine hΛf ((hΛc f₀).trans (integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)))
  show ⟪f₀ t, (smoothField e c t : Completion (PairFields e))⟫ = 0
  rw [hc0, inner_zero_right]

end MovingVelocityModel

end FarTopology.InstantonClosed

end
