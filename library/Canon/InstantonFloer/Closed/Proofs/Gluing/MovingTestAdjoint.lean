/-
The adjoint equation of time dependent data from solvability of the moving equation.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTermNear
import Canon.InstantonFloer.Closed.Proofs.Gluing.AdjointFields
import Canon.InstantonFloer.Closed.Proofs.Gluing.BorderedAdjoint
import Canon.InstantonFloer.Closed.Proofs.Gluing.FrameOrderInverse
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedUniqueness
import Canon.InstantonFloer.Closed.Proofs.Grading.PathValue
import Canon.InstantonFloer.Closed.Proofs.Grading.ShiftGap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingReverse

/-!
# The adjoint equation from solvability

Let the linearised operator of time dependent data along a path of connections be on the fields of
the first frame a moving equation with a term of order zero.  A strong solution of the equation
with the adjoint term, times the root of the density on the forms and over it on the functions,
then solves the two rows of the adjoint equation.  So, along frames that rest early and late with
gaps at both ends, where every bounded right hand side has exactly one bounded solution with a
linear bound, the adjoint equation has for every forcing a decaying solution of bounded integral.

* `FarTopology.InstantonClosed.inner_timeDeriv_add_pathOperatorAt`: the adjoint identity.
* `FarTopology.InstantonClosed.testRows_of_adjointPath`: the two rows.
* `FarTopology.InstantonClosed.hasTestAdjoint_of_solvable`: the adjoint equation.
-/

open Set Module MeasureTheory Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- An integral over a symmetric interval of a function below a multiple of one of bounded
support. -/
theorem intervalIntegral_le_of_support {φ ψ : ℝ → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (h0 : ∀ t, 0 ≤ ψ t) {c : ℝ} (hc : 0 ≤ c) (hle : ∀ t, φ t ≤ c * ψ t) {l r : ℝ} (hlr : l ≤ r)
    (hs : ∀ t, t ∉ Icc l r → ψ t = 0) {R : ℝ} (hR : 0 ≤ R) :
    ∫ t in -R..R, φ t ≤ c * ∫ t in l..r, ψ t := by
  refine (intervalIntegral.integral_mono_on (by linarith) (hφ.intervalIntegrable _ _)
    ((hψ.const_mul _).intervalIntegrable _ _) fun t _ => hle t).trans ?_
  rw [intervalIntegral.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [← integral_eq_intervalIntegral_of_forall hlr hs,
    intervalIntegral.integral_of_le (by linarith)]
  exact setIntegral_le_integral (hψ.integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc hs)) (ae_of_all _ h0)

section Limits

variable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {L : E} {κ C : ℝ}

/-- An exponentially close path tends to its limit late. -/
theorem tendsto_of_norm_sub_le_exp (hκ : 0 < κ)
    (h : ∀ t, 0 ≤ t → ‖f t - L‖ ≤ C * Real.exp (-κ * t)) : Tendsto f atTop (𝓝 L) :=
  tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop 0).mono h) (by simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hκ))).const_mul C)

/-- An exponentially close path tends to its limit early. -/
theorem tendsto_atBot_of_norm_sub_le_exp (hκ : 0 < κ)
    (h : ∀ t, t ≤ 0 → ‖f t - L‖ ≤ C * Real.exp (κ * t)) : Tendsto f atBot (𝓝 L) :=
  tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ((eventually_le_atBot 0).mono h) (by simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atBot hκ)).const_mul C)

end Limits

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- The root of the ratio of the volumes as a smooth function. -/
def rootMap (e f : OrientedFrame o) : C^∞⟮𝓡 3, M; ℝ⟯ :=
  ⟨rootDensity e f, contMDiff_rootDensity e f⟩

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- Its values. -/
@[simp]
theorem rootMap_apply (e f : OrientedFrame o) (x : M) : rootMap e f x = rootDensity e f x := rfl

variable (e) in
/-- The extended Hessian of a frame on the fields of the first. -/
def frameExtended (f : OrientedFrame o) {A : Form M} (hA : IsConnection A) :
    End ℝ (PairFields e) :=
  liftPairMap (extendedHessian f A) (fun _ hu => isSmoothPair_extendedHessian f hA hu)
    (fun _ _ hu hv => extendedHessian_add f A hu hv)
    (fun _ r hu => extendedHessian_smul f A hu r)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- On functions it is the gauge action. -/
theorem frameExtended_function (f : OrientedFrame o) {A : Form M} (hA : IsConnection A)
    (ψ : functionFields e) :
    frameExtended e f hA ψ.1 = (frameGauge f hA ψ : PairFields e) := by
  refine toPair_injective (Prod.ext ?_ ?_)
  · rw [mem_formFields.1 (frameGauge f hA ψ).2]
    simp only [frameExtended, toPair_liftPairMap, extendedHessian, mem_functionFields.1 ψ.2]
    funext x
    simp [covAdjoint, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, Ring.lie_def]
    exact Finset.sum_eq_zero fun _ _ => add_zero _
  · simp only [frameGauge, LinearMap.comp_apply, Submodule.subtype_apply, toPair_formProj,
      frameExtended]

variable [T2Space M]

/-- **It is symmetric** in the square mean of its frame. -/
theorem inner_scaleFields_frameExtended (f : OrientedFrame o) {A : Form M} (hA : IsConnection A)
    (u v : PairFields e) :
    ⟪scaleFields e (rootMap e f) (frameExtended e f hA u), scaleFields e (rootMap e f) v⟫ =
      ⟪scaleFields e (rootMap e f) u, scaleFields e (rootMap e f) (frameExtended e f hA v)⟫ := by
  set Φ := frameFields e f
  set J : PairFields e → PairFields f := fun w => ofPair f (toPair w) (isSmoothPair_toPair w)
  have hJ : ∀ w, Φ (J w) = scaleFields e (rootMap e f) w := fun w => FrameFields.ext' <|
    funext fun x => by
      have h : J w x = w x := Subtype.ext <| by
        rw [← pairVec_toPair, ← pairVec_toPair, toPair_ofPair]
      simp [Φ, h]
  have hL : ∀ w, J (frameExtended e f hA w) = extendedHessianEnd (e := f) hA (J w) := fun w =>
    toPair_injective <| by
      simp only [J, toPair_ofPair, toPair_extendedHessianEnd, frameExtended, toPair_liftPairMap]
  simp only [← hJ, LinearIsometryEquiv.inner_map_map, hL]
  exact isSymmetric_extendedHessianEnd hA _ _

/-- **Onto from the kernels**: along frames which rest outside an interval an equation whose
limits have Green operators is onto, where it and a reversed one with the limits swapped have no
bounded solutions. -/
theorem pathRightHandSides_eq_top_of_frame_kernels [ConnectedSpace M]
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (F : ℝ → OrientedFrame o)
    (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) {a : ℝ} (ha : 0 ≤ a)
    (hr : ∀ t, a ≤ t → F t = F a) (hl : ∀ t, t ≤ -a → F t = F (-a))
    {B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    {Gp Gm : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    (hGp : IsEndOperator toCompletion (Cylinder.movingHessian e F a) Bp Gp)
    (hGm : IsEndOperator toCompletion (Cylinder.movingHessian e F (-a)) Bm Gm)
    (hBp : Tendsto B atTop (𝓝 Bp)) (hBm : Tendsto B atBot (𝓝 Bm))
    (hBp' : Tendsto B' atTop (𝓝 Bm)) (hBm' : Tendsto B' atBot (𝓝 Bp))
    (hv : ∀ v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (Cylinder.movingHessian e F) B 0 v → v = 0)
    (hv' : ∀ v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (fun t => Cylinder.movingHessian e F (-t)) B' 0 v → v = 0) :
    pathRightHandSides toCompletion (Cylinder.movingHessian e F) B = ⊤ := by
  obtain ⟨c, hc, hgap⟩ := exists_gap_frameHessian hM F hF (isCompact_Icc (a := -a) (b := a))
  have hclamp : ∀ t, Cylinder.movingHessian e F (max (-a) (min a t)) =
      Cylinder.movingHessian e F t := fun t => by
    rcases le_total a t with h | h
    · rw [min_eq_left h, max_eq_right (by linarith), Cylinder.movingHessian,
        Cylinder.movingHessian, hr t h]
    rcases le_total t (-a) with h' | h'
    · rw [max_eq_left ((min_le_right _ _).trans h'), Cylinder.movingHessian,
        Cylinder.movingHessian, hl t h']
    · rw [min_eq_right h, max_eq_right h']
  have h := pathRightHandSides_eq_top_of_kernels (A := Cylinder.movingHessian e F)
    (inner_movingHessian F) (eventually_norm_movingHessian_sub_le F hF)
    (exists_eigenBasis_movingHessian F) (θ := fun t => max (-a) (min a t)) (lo := -a) (hi := a)
    (a := a) (c := c) (by fun_prop) (fun t ht => max_eq_left ((min_le_right _ _).trans ht))
    (fun t ht => by rw [min_eq_left ht]; exact max_eq_right (by linarith))
    (fun σ hσ φ hφ => ?_) hGp hGm hBp hBm hBp' hBm'
    (fun v hv₀ => hv v (by simpa only [hclamp] using hv₀))
    fun v hv₀ => hv' v (by simpa only [hclamp] using hv₀)
  · simpa only [hclamp] using h
  · have h0 : (frameHessian e (F (-a + (a - -a) * σ)) - c • LinearMap.id :
        End ℝ (PairFields e)) φ = 0 := by
      refine Completion.coe_injective (PairFields e) ?_
      simp only [Cylinder.movingHessian, LinearMap.neg_apply, LinearMap.comp_apply,
        toCompletion_apply] at hφ
      rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Completion.coe_sub,
        Completion.coe_smul, Completion.coe_zero, sub_eq_zero]
      exact neg_add_eq_zero.1 hφ
    rw [hgap _ ⟨by nlinarith [hσ.1], by nlinarith [hσ.2]⟩ c hc.ne' (abs_of_pos hc).le
      (h0.trans (map_zero _).symm), map_zero]

/-- A strong solution of the equation of the frames run backwards, read backwards. -/
theorem hasDerivAt_reversed {F : ℝ → OrientedFrame o} {K' : ℝ → End ℝ (PairFields e)}
    {D' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hK' : IsZeroOrderPath isConnection_trivial K' D') {x : ℝ → Completion (PairFields e)}
    {p g : ℝ → PairFields e} {t : ℝ}
    (hd : HasDerivAt x ((g (-t) + (frameHessian e (F (- -t)) (p (-t)) - K' (-t) (p (-t))) :
      PairFields e) : Completion (PairFields e)) (-t))
    (hpx : ∀ t, (p t : Completion (PairFields e)) = x t) :
    HasDerivAt (fun s => (p (-s) : Completion (PairFields e)))
      (Cylinder.movingHessian e F t (p (-t)) + D' (-t) (p (-t) : Completion (PairFields e)) +
        ((-g (-t) : PairFields e) : Completion (PairFields e))) t := by
  have h := hd.scomp t (hasDerivAt_neg t)
  simp only [Function.comp_def, ← hpx] at h
  refine h.congr_deriv ?_
  simp only [neg_neg, hK'.apply_coe, Cylinder.movingHessian, LinearMap.neg_apply,
    LinearMap.comp_apply, toCompletion_apply, Completion.coe_add, Completion.coe_sub,
    Completion.coe_neg, neg_smul, one_smul]
  abel

variable {F : ℝ → OrientedFrame o} {G : ℝ → Form M → Form M} {K₂ : ℝ}
  (hD : IsSliceData e F G K₂)

include hD

omit [T2Space M] in
/-- The square of the root is the density. -/
theorem rootDensity_mul_self (t : ℝ) (x : M) :
    rootDensity e (F t) x * rootDensity e (F t) x = density hD t x :=
  eq_inv_of_mul_eq_one_left (rootDensity_mul_self_mul_det e (F t) x)

/-- The linearised field of time dependent data on the fields of the first frame. -/
def pathOperatorFields (t : ℝ) {A : Form M} (hA : IsConnection A) : End ℝ (PairFields e) :=
  liftPairMap (pathOperatorAt e F G t A)
    (fun _ hu => isSmoothPair_pathOperatorAt hD.smooth hD.slope t hA hu)
    (fun _ _ hu hv => pathOperatorAt_add hD.slope t hA hu hv)
    (fun _ r hu => pathOperatorAt_smul hD.slope t hA hu r)

omit [T2Space M] in
/-- On forms it is the linearised field with the function of the extended Hessian. -/
theorem pathOperatorFields_form (t : ℝ) {A : Form M} (hA : IsConnection A) (x : formFields e) :
    pathOperatorFields hD t hA x.1 =
      (movingHessian hD.smooth hD.slope t hA x : PairFields e) +
        (funProj (frameExtended e (F t) hA x.1) : PairFields e) := by
  refine toPair_injective ?_
  simp only [map_add, toPair_funProj, movingHessian, LinearMap.comp_apply,
    Submodule.subtype_apply, toPair_formProj, pathOperatorFields, frameExtended,
    toPair_liftPairMap]
  refine Prod.ext ?_ ?_
  · funext z
    simp [pathOperatorAt, mem_formFields.1 x.2]
  · simp

omit [T2Space M] in
/-- On functions it is the gauge action with the trace of the velocity. -/
theorem pathOperatorFields_function (t : ℝ) {A : Form M} (hA : IsConnection A)
    (ψ : functionFields e) :
    pathOperatorFields hD t hA ψ.1 = (frameGauge (F t) hA ψ : PairFields e) +
      scaleFields e (velocityTrace hD.smooth t) ψ.1 := by
  have h0 : IsConnection (0 : Form M) := isConnection_trivial
  have hs : pathSlope e F G t A 0 = 0 := by
    have h := hD.slope.smul t A 0 hA h0 0
    rwa [zero_smul, zero_smul] at h
  refine toPair_injective ?_
  rw [← frameExtended_function]
  simp only [map_add, toPair_scaleFields, pathOperatorFields, frameExtended, toPair_liftPairMap,
    pathOperatorAt, mem_functionFields.1 ψ.2]
  refine Prod.ext rfl ?_
  funext i z
  have hsz : deriv (fun s : ℝ => pathGradient e F G t (A + s • (0 : Form M)) i z) 0 = 0 :=
    congrFun (congrFun hs i) z
  simp only [Prod.snd_add, Pi.add_apply, hsz]
  simp [matForm]

variable {Z : ℝ → Form M} {hZ : ∀ t, IsConnection (Z t)} {K : ℝ → End ℝ (PairFields e)}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  (hop : IsMovingOperator e F K (pathLinearization e F G Z))
  (hB : ∀ t (p : PairFields e), B t p = (K t p : Completion (PairFields e)))
  {B' : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
  (hadj : ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫)
  {w gf : ℝ → PairFields e}
  (hw : ∀ t, HasDerivAt (fun s => (w s : Completion (PairFields e)))
    (Cylinder.movingHessian e F t (w t) + B' (-t) (w t : Completion (PairFields e)) +
      (gf t : Completion (PairFields e))) t)
  {c : PairPath M} (hc : IsBddPairPath e c)
  (hcw : ∀ t, hc.fieldPath t = scaleFields e (rootMap e (F t)) (w t))

include hop hB hadj hw hcw

/-- **The adjoint identity.**  A solution of the equation with the adjoint term, times the root,
solves the adjoint of the linearised field against every field. -/
theorem inner_timeDeriv_add_pathOperatorAt (t : ℝ) (v : PairFields e) :
    ⟪v, hc.timeDeriv.fieldPath t⟫ + ⟪pathOperatorFields hD t (hZ t) v, hc.fieldPath t⟫ =
      ⟪scaleFields e (rootMap e (F t)) v, gf t⟫ := by
  obtain ⟨hv₁, hv₂, hv₃⟩ := isSmoothPair_toPair v
  set us : smoothPaths M := ⟨fun _ => toPair v,
    ⟨⟨hv₁.comp contMDiff_snd, fun i => (hv₃ i).1.comp contMDiff_snd⟩,
      fun _ x => ⟨hv₂ x, fun i => (hv₃ i).2 x⟩⟩⟩
  set p := pathPairFields e F us
  have hus : ∀ s, smoothField e us s = v := fun s =>
    toPair_injective (toPair_smoothField us s)
  have hp : ∀ s, p s = scaleFields e (rootMap e (F s)) v := fun s =>
    FrameFields.ext' <| funext fun x => by simp [p, pathPairFields_apply, hus]
  have hpc : Continuous p := by
    have hr := (isSmoothFamily_rootDensity (e := e) F hD.smooth).continuous
    refine continuous_fields ?_ fun i => ?_
    · simp only [hp, toPair_scaleFields]
      exact hr.smul (hv₁.continuous.comp continuous_snd)
    · simp only [hp, toPair_scaleFields]
      exact hr.smul ((hv₃ i).1.continuous.comp continuous_snd)
  obtain ⟨z, hz, hzd⟩ := hop us t
  have hzv : (frameFields e (F t) z : PairFields e) =
      -scaleFields e (rootMap e (F t)) (pathOperatorFields hD t (hZ t) v) := by
    refine FrameFields.ext' <| funext fun x => ?_
    have h1 : toPair z = -toPair (pathOperatorFields hD t (hZ t) v) := by
      rw [← hz, pathOperatorFields, toPair_liftPairMap]
      simp only [pathLinearization, us]
      rw [show timeDeriv (fun _ => toPair v) t = 0 from ?_, zero_sub]
      exact Prod.ext (funext fun x => deriv_const _ _)
        (funext fun i => funext fun x => deriv_const _ _)
    have h2 : z x = -pathOperatorFields hD t (hZ t) v x := Subtype.ext <| by
      rw [Submodule.coe_neg, ← pairVec_toPair, ← pairVec_toPair, h1]
      refine PiLp.ext (Fin.cases ?_ fun i => ?_) <;> [skip; fin_cases i] <;> simp [pairVec]
    show _ = -(rootDensity e (F t) x • pathOperatorFields hD t (hZ t) v x)
    rw [frameFields_apply, h2, smul_neg]
  have hd := hasDerivAt_inner_test (ContinuousLinearMap.id ℝ (Completion (PairFields e)))
    (v := fun s => (p s : Completion (PairFields e)))
    (q := fun s => (w s : Completion (PairFields e)))
    ((Completion.continuous_coe _).comp hpc).continuousAt
    (by simpa only [ContinuousLinearMap.id_apply, Completion.inner_coe] using hzd (w t)) (hw t)
  simp only [ContinuousLinearMap.id_apply, Completion.inner_coe, inner_add_right,
    Cylinder.movingHessian, LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply,
    inner_neg_right] at hd
  rw [real_inner_comm (B' (-t) _) (p t : Completion (PairFields e)), hadj, neg_neg, hB,
    Completion.inner_coe, real_inner_comm (K t (p t)) (w t), inner_add_left, inner_sub_left,
    inner_frameHessian] at hd
  have he : (fun s => ⟪p s, w s⟫) = fun s => ⟪v, hc.fieldPath s⟫ := funext fun s => by
    rw [hp, hcw, inner_scaleFields]
  rw [he] at hd
  have h' := (hasDerivAt_const t v).inner ℝ (hasDerivAt_fields hc t)
  rw [inner_zero_left, add_zero] at h'
  have h := h'.unique hd
  rw [hzv, inner_neg_left] at h
  rw [← hp, hcw, ← inner_scaleFields]
  linarith

variable {u : PairPath M} (hu : IsBddPairPath e u)
  (huf : ∀ t, formProj (hc.fieldPath t) = formProj (hu.fieldPath t))
  (hu0 : ∀ t, funProj (hc.fieldPath t) =
    scaleFunctions e (density hD t) (funProj (hu.fieldPath t)))
  (hgf : ∀ t, funProj (gf t) = 0)

include huf hu0 hgf

/-- **The two rows.**  With the forms of that path and its functions over the density the
adjoint equation holds row by row. -/
theorem testRows_of_adjointPath (t : ℝ) :
    (∀ φ, ⟪formProj (hu.fieldPath t), frameGauge (F t) (hZ t) φ⟫ =
      -⟪scaleFunctions e (density hD t) (funProj (hu.timeDeriv.fieldPath t)), φ⟫) ∧
    ∀ x : formFields e, ⟪formProj (hu.timeDeriv.fieldPath t) + scaleForms e (density hD t)
        (frameGauge (F t) (hZ t) (funProj (hu.fieldPath t))), x⟫ +
      ⟪formProj (hu.fieldPath t), movingHessian hD.smooth hD.slope t (hZ t) x⟫ =
        ⟪scaleFields e (rootMap e (F t)) x.1, gf t⟫ := by
  have hkey := inner_timeDeriv_add_pathOperatorAt hD hop hB hadj hw hc hcw (hZ := hZ) t
  have hf0 : ∀ φ : functionFields e, formProj φ.1 = 0 := fun φ => formFields_ext <| by
    simp [mem_functionFields.1 φ.2]
  have hx0 : ∀ x : formFields e, funProj x.1 = 0 := fun x => Subtype.ext <| toPair_injective <| by
    simp [toPair_funProj, mem_formFields.1 x.2]
  have hsplit : ∀ q r : PairFields e, ⟪q, r⟫ =
      ⟪funProj q, funProj r⟫ + ⟪formProj q, formProj r⟫ := fun q r => by
    have hcross : ∀ a b : PairFields e,
        ⟪(funProj a : PairFields e), (formProj b : PairFields e)⟫ = 0 := fun a b => by
      rw [← inner_formProj, hf0, inner_zero_left]
    have hcross' : ⟪(formProj q : PairFields e), (funProj r : PairFields e)⟫ = 0 := by
      rw [real_inner_comm]
      exact hcross r q
    conv_lhs => rw [← funProj_add_formProj q, ← funProj_add_formProj r]
    simp only [inner_add_left, inner_add_right, hcross, hcross', ← Submodule.coe_inner]
    ring
  have hfid : ∀ φ : functionFields e, funProj φ.1 = φ := fun φ => Subtype.ext <| by
    have h := funProj_add_formProj φ.1
    rwa [hf0, Submodule.coe_zero, add_zero] at h
  have hxid : ∀ x : formFields e, formProj x.1 = x := fun x => Subtype.ext <| by
    have h := funProj_add_formProj x.1
    rwa [hx0, Submodule.coe_zero, zero_add] at h
  have hfun : ∀ (φ : functionFields e) (q : PairFields e), ⟪φ.1, q⟫ = ⟪φ, funProj q⟫ :=
    fun φ q => by rw [hsplit, hf0, inner_zero_left, add_zero, hfid]
  have hform : ∀ (x : formFields e) (q : PairFields e), ⟪x.1, q⟫ = ⟪x, formProj q⟫ :=
    fun x q => by rw [hsplit, hx0, inner_zero_left, zero_add, hxid]
  have hfs : ∀ (f : C^∞⟮𝓡 3, M; ℝ⟯) (q : PairFields e),
      funProj (scaleFields e f q) = scaleFunctions e f (funProj q) := fun f q =>
    Subtype.ext <| toPair_injective <| by simp [toPair_funProj, toPair_scaleFields]; rfl
  constructor
  · intro φ
    have hder : ⟪φ.1, hc.timeDeriv.fieldPath t⟫ =
        ⟪φ.1, scaleFields e (densityRate hD t) (hu.fieldPath t)⟫ +
          ⟪φ.1, scaleFields e (density hD t) (hu.timeDeriv.fieldPath t)⟫ := by
      have h1 := (hasDerivAt_const t φ.1).inner ℝ (hasDerivAt_fields hc t)
      have h2 := (hasDerivAt_const t φ.1).inner ℝ (hasDerivAt_scaleFields_density hD hu t)
      rw [inner_zero_left, add_zero] at h1 h2
      rw [← inner_add_right]
      refine h1.unique (h2.congr_of_eventuallyEq (.of_forall fun s => ?_))
      show ⟪φ.1, _⟫ = ⟪φ.1, _⟫
      rw [hfun, hfun, hu0, hfs]
    have h := hkey φ.1
    rw [pathOperatorFields_function, inner_add_left, inner_scaleFields (velocityTrace _ t), hder,
      hform, huf, hsplit (scaleFields e _ φ.1), hgf, inner_zero_right, zero_add,
      hfun φ (scaleFields e (velocityTrace _ t) _), hfs, hu0] at h
    rw [real_inner_comm φ]
    have hz : formProj (scaleFields e (rootMap e (F t)) φ.1) = 0 := formFields_ext <| by
      simp [toPair_scaleFields, mem_functionFields.1 φ.2]
      rfl
    have hcancel : scaleFields e (densityRate hD t) (hu.fieldPath t) =
        -scaleFields e (velocityTrace hD.smooth t)
          (scaleFields e (density hD t) (hu.fieldPath t)) :=
      FrameFields.ext' <| funext fun z => by
        show _ = -(velocityTrace hD.smooth t z • density hD t z • hu.fieldPath t z)
        simp [densityRate, smul_smul]
    rw [hz, inner_zero_left, hcancel, inner_neg_right] at h
    simp only [hfun, hfs] at h
    rw [real_inner_comm (frameGauge (F t) (hZ t) φ)]
    linarith
  · intro x
    have hder : ⟪x.1, hc.timeDeriv.fieldPath t⟫ = ⟪x.1, hu.timeDeriv.fieldPath t⟫ := by
      have h1 := (hasDerivAt_const t x.1).inner ℝ (hasDerivAt_fields hc t)
      have h2 := (hasDerivAt_const t x.1).inner ℝ (hasDerivAt_fields hu t)
      rw [inner_zero_left, add_zero] at h1 h2
      exact h1.unique (h2.congr_of_eventuallyEq (.of_forall fun s => by
        show ⟪x.1, _⟫ = ⟪x.1, _⟫
        rw [hform, hform, huf]))
    have h := hkey x.1
    rw [pathOperatorFields_form, inner_add_left, hder, hform, hform, huf, hfun, hu0] at h
    have hsym := inner_scaleFields_frameExtended (e := e) (F t) (hZ t) x.1
      (funProj (hu.fieldPath t) : PairFields e)
    have hrr : ∀ a b : PairFields e, ⟪scaleFields e (rootMap e (F t)) a,
        scaleFields e (rootMap e (F t)) b⟫ = ⟪a, scaleFields e (density hD t) b⟫ := fun a b => by
      rw [inner_scaleFields]
      refine congrArg (inner ℝ a) (FrameFields.ext' <| funext fun z => ?_)
      simp [smul_smul, rootDensity_mul_self hD]
    rw [hrr, hrr, frameExtended_function, ← coe_scaleFunctions, real_inner_comm, hfun,
      ← coe_scaleForms, ← Submodule.coe_inner] at hsym
    rw [inner_add_left, real_inner_comm x, real_inner_comm x,
      real_inner_comm (movingHessian hD.smooth hD.slope t (hZ t) x)]
    rw [real_inner_comm] at hsym
    linarith

section Solvable

variable [ConnectedSpace M] (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
  {a : ℝ} (ha : 0 ≤ a) (hFl : ∀ t, t ≤ -a → F t = F (-a)) (hFr : ∀ t, a ≤ t → F t = F a)
  (hK : IsZeroOrderPath isConnection_trivial K B) {K' : ℝ → End ℝ (PairFields e)}
  {D' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  (hK' : IsZeroOrderPath isConnection_trivial K' D')
  (hadjD : ∀ t p q, ⟪D' t p, q⟫ = ⟪p, B (-t) q⟫)
  {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {κ C μp μm : ℝ}
  (hκ : 0 < κ) (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ * t))
  (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (κ * t))
  (hsp : ContinuousLinearMap.adjoint Bp = Bp) (hsm : ContinuousLinearMap.adjoint Bm = Bm)
  (hgp : IsEndGap toCompletion (Cylinder.movingHessian e F a) Bp μp)
  (hgm : IsEndGap toCompletion (Cylinder.movingHessian e F (-a)) Bm μm)
  (hzero : ∀ v : ℝ →ᵇ Completion (PairFields e),
    IsWeakPath toCompletion (Cylinder.movingHessian e F) B 0 v → v = 0)
  {c₀ : ℝ}
  (hsolve : ∀ f : ℝ →ᵇ Completion (PairFields e), ∃ v : ℝ →ᵇ Completion (PairFields e),
    IsWeakPath toCompletion (Cylinder.movingHessian e F) B f v ∧ ‖v‖ ≤ c₀ * ‖f‖)

include hM ha hFl hFr hK' hadjD hκ hKp hKm hsp hsm hgp hgm hzero hsolve

omit hop hB hadj hw hcw huf hu0 hgf hK in
/-- The reversed equation has a bounded weak solution for such a right hand side. -/
theorem exists_reversedWeakPath {g : ℝ → PairFields e}
    (hg : IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial) g) :
    ∃ x : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (Cylinder.movingHessian e fun t => F (-t)) D'
        (fun t => (g t : Completion (PairFields e))) x := by
  let F' : ℝ → OrientedFrame o := fun t => F (-t)
  have hF' : ∀ i j, IsSmoothFamily fun t y => e.transition (F' t) y i j := fun i j =>
    ((hD.smooth i j).comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd) :)
  have hFl' : ∀ t, t ≤ -a → F' t = F' (-a) := fun t ht => by
    show F (-t) = F (-(-a))
    rw [neg_neg, hFr (-t) (by linarith)]
  have hFr' : ∀ t, a ≤ t → F' t = F' a := fun t ht => hFl (-t) (by linarith)
  have hp' : IsEndGap toCompletion (Cylinder.movingHessian e F' a) Bm μm := hgm
  have hm' : IsEndGap toCompletion (Cylinder.movingHessian e F' (-a)) Bp μp := by
    have h : Cylinder.movingHessian e F' (-a) = Cylinder.movingHessian e F a := by
      simp only [Cylinder.movingHessian, F', neg_neg]
    rwa [h]
  have hDp : ∀ t, 0 ≤ t → ‖D' t - Bm‖ ≤ C * Real.exp (-κ * t) := fun t ht => by
    rw [norm_sub_eq_of_adjoint hsm (hadjD t), show -κ * t = κ * -t by ring]
    exact hKm (-t) (by linarith)
  have hDm : ∀ t, t ≤ 0 → ‖D' t - Bp‖ ≤ C * Real.exp (κ * t) := fun t ht => by
    rw [norm_sub_eq_of_adjoint hsp (hadjD t), show κ * t = -κ * -t by ring]
    exact hKp (-t) (by linarith)
  have htop : pathRightHandSides toCompletion (Cylinder.movingHessian e F) B = ⊤ :=
    Submodule.eq_top_iff'.2 fun f => mem_pathRightHandSides.2 ((hsolve f).imp fun v h => h.1)
  obtain ⟨Gp, hGp⟩ := hp'.exists_end 0 (by simpa using hp'.pos)
  obtain ⟨Gm, hGm⟩ := hm'.exists_end 0 (by simpa using hm'.pos)
  rw [zero_smul, add_zero] at hGp hGm
  have hrev := pathRightHandSides_eq_top_of_frame_kernels hM F' hF' ha hFr' hFl' hGp hGm
    (tendsto_of_norm_sub_le_exp hκ hDp) (tendsto_atBot_of_norm_sub_le_exp hκ hDm)
    (tendsto_of_norm_sub_le_exp hκ hKp) (tendsto_atBot_of_norm_sub_le_exp hκ hKm)
    (fun v hv => eq_zero_of_isStrongPath_reversed hadjD htop
      (isStrongPath_of_isWeakPath hF' ha hFl' hFr' hK' hκ hDp hDm hp' hm' hv))
    (fun v hv => hzero v (by
      rwa [show (fun t => Cylinder.movingHessian e F' (-t)) = Cylinder.movingHessian e F from
        funext fun t => by simp only [F', Cylinder.movingHessian, neg_neg]] at hv))
  obtain ⟨x, hx⟩ := mem_pathRightHandSides.1 (hrev.ge (Submodule.mem_top
    (x := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t => (g t : Completion (PairFields e)))
        (by simpa only [SpectralFlow.SolvableOperator.embed_zero] using (hg 0 0).continuous) _
        (by simpa only [SpectralFlow.SolvableOperator.embed_zero] using
          (hg 0 0).exists_bound.choose_spec))))
  exact ⟨x, hx⟩

omit hop hB hadj hw hcw huf hu0 hgf hK in
/-- **The reversed equation with smooth fields of compact support** on the right has exponentially
small strong solutions. -/
theorem exists_reversedFields {g : ℝ → PairFields e}
    (hg : IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial) g)
    {R : ℝ} (hgs : ∀ t, R ≤ |t| → g t = 0) :
    ∃ (r : ℝ) (p : ℝ → PairFields e), 0 < r ∧
      IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial)
        (fun t => Real.exp (weightExponent (-r) r t) • p t) ∧
      ∀ t, HasDerivAt (fun s => (p (-s) : Completion (PairFields e)))
        (Cylinder.movingHessian e F t (p (-t)) + D' (-t) (p (-t) : Completion (PairFields e)) +
          ((-g (-t) : PairFields e) : Completion (PairFields e))) t := by
  let F' : ℝ → OrientedFrame o := fun t => F (-t)
  have hF' : ∀ i j, IsSmoothFamily fun t y => e.transition (F' t) y i j := fun i j =>
    ((hD.smooth i j).comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd) :)
  have hFl' : ∀ t, t ≤ -a → F' t = F' (-a) := fun t ht => by
    show F (-t) = F (-(-a))
    rw [neg_neg, hFr (-t) (by linarith)]
  have hFr' : ∀ t, a ≤ t → F' t = F' a := fun t ht => hFl (-t) (by linarith)
  have hp' : IsEndGap toCompletion (Cylinder.movingHessian e F' a) Bm μm := hgm
  have hm' : IsEndGap toCompletion (Cylinder.movingHessian e F' (-a)) Bp μp := by
    have h : Cylinder.movingHessian e F' (-a) = Cylinder.movingHessian e F a := by
      simp only [Cylinder.movingHessian, F', neg_neg]
    rwa [h]
  have hDp : ∀ t, 0 ≤ t → ‖D' t - Bm‖ ≤ C * Real.exp (-κ * t) := fun t ht => by
    rw [norm_sub_eq_of_adjoint hsm (hadjD t), show -κ * t = κ * -t by ring]
    exact hKm (-t) (by linarith)
  have hDm : ∀ t, t ≤ 0 → ‖D' t - Bp‖ ≤ C * Real.exp (κ * t) := fun t ht => by
    rw [norm_sub_eq_of_adjoint hsp (hadjD t), show κ * t = -κ * -t by ring]
    exact hKp (-t) (by linarith)
  obtain ⟨x, hx⟩ := exists_reversedWeakPath hD hM ha hFl hFr hK' hadjD hκ hKp hKm hsp hsm hgp hgm
    hzero hsolve hg
  obtain ⟨r, p, hr, hpb, hpx, -, hd⟩ :=
    exists_strongFields_of_isWeakPath hF' ha hFl' hFr' hK' hκ hDp hDm hp' hm' hg hgs hx
  exact ⟨r, p, hr, hpb, fun t => hasDerivAt_reversed hK' (hd (-t)) hpx⟩

omit hD hop hB hadj hw hcw huf hu0 hgf hM ha hFl hFr hK hK' hadjD hκ hKp hKm hsp hsm hgp hgm
  hzero hsolve in
/-- A reversed path with exponential weights at both ends is a decaying section. -/
theorem reverse_mem_sections {s : ℝ} (hs : 0 < s) {q : ℝ → PairFields e}
    (hq : IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial)
      (fun t => Real.exp (weightExponent (-s) s t) • q t)) :
    (fun t => toPair (q (-t))) ∈ sections e := by
  refine mem_sections_iff.2 ⟨s, hs, ?_⟩
  convert (isBddPairPath_toPair isConnection_trivial hq).reverse using 1
  funext t
  rw [map_smul, weightExponent_apply_neg, neg_neg]

omit hop hB hadj hw hcw huf hu0 hgf hK hM ha hFl hFr hK' hκ hKp hKm hsp hsm hgp hgm hzero in
/-- **The integral bound** of the forms of the solution. -/
theorem integral_formProj_le_of_reversed (hc₀ : 0 ≤ c₀) {w₀ w₁ : ℝ}
    (hden : ∀ t x, density hD t x ∈ Icc w₀ w₁) {ρ : ℝ → ℝ} {b : formFields e} {l r : ℝ}
    (hlr : l ≤ r) (hρ : ContDiff ℝ ∞ ρ) (hρs : ∀ t, t ∉ Icc l r → ρ t = 0)
    {g : ℝ → PairFields e}
    (hg : IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial) g)
    (hgn : ∀ t, ‖-g (-t)‖ ≤ (√w₀)⁻¹ * ‖ρ t • b‖) {s : ℝ} (hs : 0 < s) {p : ℝ → PairFields e}
    (hpb : IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial)
      (fun t => Real.exp (weightExponent (-s) s t) • p t))
    (hpd : ∀ t, HasDerivAt (fun s => (p (-s) : Completion (PairFields e)))
      (Cylinder.movingHessian e F t (p (-t)) + D' (-t) (p (-t) : Completion (PairFields e)) +
        ((-g (-t) : PairFields e) : Completion (PairFields e))) t)
    {u cq : PairPath M} (hu : IsBddPairPath e u) (hc : IsBddPairPath e cq)
    (hcw' : ∀ t, hc.fieldPath t = scaleFields e (rootMap e (F t)) (p (-t)))
    (hfe : ∀ t, formProj (hc.fieldPath t) = formProj (hu.fieldPath t)) {R : ℝ} (hR : 0 ≤ R) :
    ∫ t in -R..R, ‖formProj (hu.fieldPath t)‖ ≤ √w₁ * c₀ / √w₀ * ∫ t in l..r, ‖ρ t • b‖ := by
  have hg0 : Continuous fun t => (g t : Completion (PairFields e)) := by
    simpa only [SpectralFlow.SolvableOperator.embed_zero] using (hg 0 0).continuous
  have hgc : Continuous fun t => ((-g (-t) : PairFields e) : Completion (PairFields e)) := by
    refine ((hg0.comp continuous_neg).neg).congr fun t => ?_
    simp only [Pi.neg_apply, Function.comp_apply, Completion.coe_neg]
  have hρb : Continuous fun t => ‖ρ t • b‖ := (hρ.continuous.smul continuous_const).norm
  have hG : ∀ R', 0 ≤ R' → ∫ t in -R'..R', ‖((-g (-t) : PairFields e) :
      Completion (PairFields e))‖ ≤ (√w₀)⁻¹ * ∫ t in l..r, ‖ρ t • b‖ := fun R' hR' =>
    intervalIntegral_le_of_support (φ := fun t => ‖((-g (-t) : PairFields e) :
      Completion (PairFields e))‖) hgc.norm hρb (fun t => norm_nonneg _)
      (inv_nonneg.2 (Real.sqrt_nonneg _)) (fun t => (Completion.norm_coe _).trans_le (hgn t)) hlr
      (fun t ht => by rw [hρs t ht, zero_smul, norm_zero]) hR'
  have hpc : Continuous fun t => (p (-t) : Completion (PairFields e)) :=
    continuous_iff_continuousAt.2 fun t => (hpd t).continuousAt
  have hp0 : Tendsto (fun t => ‖(p (-t) : Completion (PairFields e))‖) (cocompact ℝ) (𝓝 0) := by
    have h0 : IsBddPairPath e fun t => toPair (p (-t)) :=
      isBddPairPath_of_mem_sections (reverse_mem_sections hs hpb)
    simpa [show ∀ t, h0.fieldPath t = p (-t) from fun t => toPair_injective (h0.toPair_fieldPath t)]
      using tendsto_norm_fieldPath_of_mem_sections h0 (reverse_mem_sections hs hpb)
  have hL1 := integral_norm_le_of_reversed (i := toCompletion (S := PairFields e))
    (A := Cylinder.movingHessian e F) (w := fun t => p (-t)) hadjD hc₀ hsolve hgc hpd hp0 hG hR
  have hpoint : ∀ t, ‖formProj (hu.fieldPath t)‖ ≤ √w₁ * ‖p (-t)‖ := fun t => by
    rw [← hfe, hcw']
    exact (norm_formProj_le _).trans (norm_scaleFields_le _ (Real.sqrt_nonneg _) (fun x => by
      rw [rootMap_apply, abs_of_pos (rootDensity_pos e (F t) x)]
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq, rootDensity_mul_self hD]
      exact (hden t x).2) _)
  have hufc : Continuous fun t => formProj (hu.fieldPath t) := ((formProj (e := e)).mkContinuous 1
    fun w => (norm_formProj_le w).trans_eq (one_mul _).symm).continuous.comp
      (continuous_iff_continuousAt.2 fun t => (hasDerivAt_fields hu t).continuousAt)
  refine (intervalIntegral.integral_mono_on (by linarith) (hufc.norm.intervalIntegrable _ _)
    (((hpc.norm.const_mul _)).intervalIntegrable _ _) fun t _ => by
      rw [Completion.norm_coe]; exact hpoint t).trans ?_
  rw [intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hL1 (Real.sqrt_nonneg _)).trans_eq ?_
  ring

omit hB hadj hw hcw huf hu0 hgf hop hK hK' hadjD hκ hKp hKm hsp hsm hgp hgm hzero hsolve hM ha in
include hD hFl hFr in
/-- **The forcing** of the reversed equation: smooth fields of compact support without functions
whose scaled mean with a form is the given one. -/
theorem exists_reversedForcing {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (b : formFields e) {l r : ℝ}
    (hρs : ∀ t, t ∉ Icc l r → ρ t = 0) {w₀ : ℝ} (hw₀ : 0 < w₀)
    (hden : ∀ t x, w₀ ≤ density hD t x) :
    ∃ (g : ℝ → PairFields e) (R : ℝ),
      IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial) g ∧
      (∀ t, R ≤ |t| → g t = 0) ∧ (∀ t, funProj (-g (-t)) = 0) ∧
      (∀ t (x : formFields e),
        ⟪scaleFields e (rootMap e (F t)) x.1, -g (-t)⟫ = -⟪ρ t • b, x⟫) ∧
      ∀ t, ‖-g (-t)‖ ≤ (√w₀)⁻¹ * ‖ρ t • b‖ := by
  let F' : ℝ → OrientedFrame o := fun t => F (-t)
  have hF' : ∀ i j, IsSmoothFamily fun t y => e.transition (F' t) y i j := fun i j =>
    ((hD.smooth i j).comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd) :)
  have hFl' : ∀ t, t ≤ -a → F' t = F' (-a) := fun t ht => by
    show F (-t) = F (-(-a))
    rw [neg_neg, hFr (-t) (by linarith)]
  have hFr' : ∀ t, a ≤ t → F' t = F' a := fun t ht => hFl (-t) (by linarith)
  obtain ⟨-, hr₂, -, Bi, -, hBi⟩ := exists_isZeroOrderPath_rootDensity (e := e) hF' hFl' hFr'
  have hout : ∀ t, |l| + |r| + 1 ≤ |t| → -t ∉ Icc l r := fun t ht h => by
    rcases abs_cases t with h' | h' <;>
      linarith [h.1, h.2, neg_abs_le l, le_abs_self r, abs_nonneg l, abs_nonneg r]
  have hb : IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial)
      fun t => ρ (-t) • (b : PairFields e) := fun n j => by
    simp only [map_smul]
    simpa using isBddSmooth_add_of_support (0 : Completion (PairFields e))
      (ρ := fun t => ρ (-t) • (solvableOperator_extendedHessianEnd (e := e)
        isConnection_trivial).embed n (b : PairFields e))
      ((hρ.comp contDiff_neg).smul contDiff_const) (a := |l| + |r| + 1) (fun t ht => by
        show ρ (-t) • _ = _
        rw [hρs (-t) (hout t ht), zero_smul]) j
  have hgv : ∀ t, mulField _ (hr₂ t) (ρ (-t) • (b : PairFields e)) = ρ (-t) •
      mulField _ (hr₂ t) (b : PairFields e) := fun t => map_smul _ _ _
  refine ⟨_, |l| + |r| + 1, hBi.isBddFieldPath isConnection_trivial hb, fun t ht => by
    rw [hgv, hρs (-t) (hout t ht), zero_smul], fun t => ?_, fun t x => ?_, fun t => ?_⟩
  · refine Subtype.ext <| toPair_injective <| Prod.ext (funext fun x => ?_) ?_
    · rw [toPair_funProj, map_neg, hgv, map_smul]
      have h0 : ((b : PairFields e) x : PairValue) 0 = 0 := by
        rw [← pairVec_toPair]
        exact congrFun (mem_formFields.1 b.2) x
      show -(ρ _ • ((((rootDensity e (F' (-t)) x)⁻¹ • ContinuousLinearMap.id ℝ imaginaryValues)
        ((b : PairFields e) x) : imaginaryValues) : PairValue) 0) = _
      simp [h0]
    · rw [toPair_funProj]
      simp
  · rw [inner_neg_right, inner_scaleFields, real_inner_comm, Submodule.coe_inner,
      Submodule.coe_smul]
    refine congrArg (fun q => -⟪q, x.1⟫) (FrameFields.ext' <| funext fun z => ?_)
    simp [F', (rootDensity_pos e (F t) z).ne']
  · have hrb : ∀ t x, √w₀ ≤ rootDensity e (F t) x := fun t x => Real.sqrt_le_iff.2
      ⟨(rootDensity_pos e (F t) x).le, by rw [sq, rootDensity_mul_self hD]; exact hden t x⟩
    rw [norm_neg]
    refine (Cylinder.norm_mulField_le _ (inv_nonneg.2 (Real.sqrt_nonneg _)) (fun x => ?_) _
      ).trans_eq (by rw [neg_neg]; rfl)
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 (Real.sqrt_nonneg _)) fun v => ?_
    simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (rootDensity_pos e (F (- -t)) x)), F']
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (Real.sqrt_pos.2 hw₀) (hrb _ x)) (norm_nonneg _)

omit hB hadj hw hcw huf hu0 hgf hop hK hK' hadjD hκ hKp hKm hsp hsm hgp hgm hzero hsolve hM ha in
include hD hFl hFr in
/-- **The two paths of pairs** of a weighted reversed path: times the root, and times the root on
the forms and over it on the functions. -/
theorem exists_reversedPairs {s : ℝ} (hs : 0 < s) {p : ℝ → PairFields e}
    (hpb : IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial)
      (fun t => Real.exp (weightExponent (-s) s t) • p t)) :
    ∃ (c u : PairPath M) (hc : IsBddPairPath e c) (hu : IsBddPairPath e u),
      u ∈ sections e ∧ (∀ t, hc.fieldPath t = scaleFields e (rootMap e (F t)) (p (-t))) ∧
      (∀ t, formProj (hc.fieldPath t) = formProj (hu.fieldPath t)) ∧
      ∀ t, funProj (hc.fieldPath t) =
        scaleFunctions e (density hD t) (funProj (hu.fieldPath t)) := by
  let F' : ℝ → OrientedFrame o := fun t => F (-t)
  have hF' : ∀ i j, IsSmoothFamily fun t y => e.transition (F' t) y i j := fun i j =>
    ((hD.smooth i j).comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd) :)
  have hFl' : ∀ t, t ≤ -a → F' t = F' (-a) := fun t ht => by
    show F (-t) = F (-(-a))
    rw [neg_neg, hFr (-t) (by linarith)]
  have hFr' : ∀ t, a ≤ t → F' t = F' a := fun t ht => hFl (-t) (by linarith)
  obtain ⟨hr₁, -, Br, -, hBr, -⟩ := exists_isZeroOrderPath_rootDensity (e := e) hF' hFl' hFr'
  have hrs := isSmoothFamily_rootDensity (e := e) F' hF'
  set Zc : ℝ → M → imaginaryValues →L[ℝ] imaginaryValues := fun t x =>
    Cylinder.componentMap (rootDensity e (F' t) x)⁻¹ (rootDensity e (F' t) x • 1)
  have hZc : IsSmoothFamily Zc := isSmoothFamily_componentMap
    (hrs.inv₀ fun q => (rootDensity_pos e (F (-q.1)) q.2).ne') fun i j => by
      exact hrs.mul contMDiff_const
  obtain ⟨Bc, hBc⟩ := exists_isZeroOrderPath_mulField (e := e) isConnection_trivial hZc (R := a)
    (fun t ht => by simp only [Zc, hFl' t ht]) fun t ht => by simp only [Zc, hFr' t ht]
  have hus : (fun t => toPair (mulField _ (contMDiff_slice hZc (-t)) (p (-t)))) ∈ sections e :=
    reverse_mem_sections hs (q := fun t => mulField _ (contMDiff_slice hZc t) (p t))
      (by simpa only [map_smul] using hBc.isBddFieldPath isConnection_trivial hpb)
  have hcs : (fun t => toPair (mulField _ (hr₁ (-t)) (p (-t)))) ∈ sections e :=
    reverse_mem_sections hs (q := fun t => mulField _ (hr₁ t) (p t))
      (by simpa only [map_smul] using hBr.isBddFieldPath isConnection_trivial hpb)
  have hc := isBddPairPath_of_mem_sections hcs
  have hu := isBddPairPath_of_mem_sections hus
  have hcf : ∀ t, hc.fieldPath t = mulField _ (hr₁ (-t)) (p (-t)) := fun t =>
    toPair_injective (hc.toPair_fieldPath t)
  have huf' : ∀ t, hu.fieldPath t = mulField _ (contMDiff_slice hZc (-t)) (p (-t)) := fun t =>
    toPair_injective (hu.toPair_fieldPath t)
  have hcw' : ∀ t, hc.fieldPath t = scaleFields e (rootMap e (F t)) (p (-t)) := fun t =>
    FrameFields.ext' <| funext fun x => by rw [hcf]; simp [F']
  refine ⟨_, _, hc, hu, hus, hcw', fun t => ?_, fun t => ?_⟩
  · refine formFields_ext ?_
    funext i x
    rw [toPair_formProj, toPair_formProj, hcw', huf', toPair_scaleFields]
    have hcomp : ∀ q : PairFields e, (toPair q).2 i x = (q x).1 i.succ := fun q => by
      rw [← pairVec_toPair]
      fin_cases i <;> rfl
    show rootMap e (F t) x • (toPair (p (-t))).2 i x = _
    rw [hcomp, hcomp, mulField_apply]
    simp [Zc, F', Cylinder.componentMap_succ, Matrix.one_apply]
  · refine Subtype.ext <| toPair_injective <| Prod.ext (funext fun x => ?_) ?_
    · rw [toPair_funProj, coe_scaleFunctions, toPair_scaleFields, toPair_funProj, hcw', huf',
        toPair_scaleFields]
      simp only [Zc, F', neg_neg]
      show rootDensity e (F t) x • (toPair (p (-t))).1 x = density hD t x •
        ((Cylinder.componentMap (rootDensity e (F t) x)⁻¹ (rootDensity e (F t) x • 1)
          (p (-t) x) : imaginaryValues) : PairValue) 0
      rw [Cylinder.componentMap_zero, ← rootDensity_mul_self hD, smul_smul,
        mul_inv_cancel_right₀ (rootDensity_pos e (F t) x).ne', ← pairVec_toPair]
      rfl
    · rw [coe_scaleFunctions, toPair_scaleFields, toPair_funProj, toPair_funProj]
      funext i x
      simp

omit hB hadj hw hcw huf hu0 hgf in
include hop hK in
/-- **The adjoint equation from solvability.**  Where every bounded right hand side has exactly one
bounded solution, with a linear bound, the adjoint equation along the connections has solutions of
bounded integral for every forcing. -/
theorem hasTestAdjoint_of_solvable (hc₀ : 0 ≤ c₀) {w₀ w₁ : ℝ} (hw₀ : 0 < w₀)
    (hden : ∀ t x, density hD t x ∈ Icc w₀ w₁) :
    HasTestAdjoint hD hZ 0 (√w₁ * c₀ / √w₀) := by
  intro ρ b l r hlr hρ hρs
  obtain ⟨g, R₀, hg, hgs, hgf, hgi, hgn⟩ := exists_reversedForcing hD hFl hFr hρ b hρs hw₀
    fun t x => (hden t x).1
  obtain ⟨s, p, hs, hpb, hpd⟩ := exists_reversedFields hD hM ha hFl hFr hK' hadjD hκ hKp hKm
    hsp hsm hgp hgm hzero hsolve hg hgs
  obtain ⟨cq, u, hc, hu, hus, hcw', hfe, hfu⟩ := exists_reversedPairs hD hFl hFr hs hpb
  have hrow := fun t => testRows_of_adjointPath hD hop (fun t p => hK.apply_coe t p) hadjD hpd hc
    hcw' hu hfe hfu hgf (hZ := hZ) t
  refine ⟨u, hu, 0, tendsto_norm_fieldPath_of_mem_sections hu hus,
    tendsto_norm_fieldPath_of_mem_sections hu.timeDeriv (timeDeriv_mem_sections hus),
    fun t φ => (hrow t).1 φ, fun t x => ?_, fun R hR => ?_⟩
  · rw [zero_smul, sub_zero, inner_add_left, add_right_comm, (hrow t).2 x, hgi, neg_add_cancel]
  exact integral_formProj_le_of_reversed hD hadjD hsolve hc₀ hden hlr hρ hρs hg hgn hs hpb hpd
    hu hc hcw' hfe hR

end Solvable

end FarTopology.InstantonClosed

end
