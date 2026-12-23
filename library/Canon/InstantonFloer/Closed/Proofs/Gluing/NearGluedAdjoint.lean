/-
Adjoint pairs along a solution of interpolating data with one test path.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyMoving
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTerm
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTranspose
import Canon.InstantonFloer.Closed.Proofs.Gluing.AdjointFields
import Canon.InstantonFloer.Closed.Proofs.Gluing.BorderedAdjoint
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedUniqueness
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingNearUnique
import Canon.InstantonFloer.Closed.Proofs.Grading.HomotopyKernelIndex

/-!
# The adjoint pairs of uniqueness along interpolating data

Along a solution let the moving equation bordered by one function be bounded below by `c` and
solvable, and let a test path pair with the line of solutions to nearly one.  Then the reversed
equation with the adjoint term solves every right hand side up to a multiple of the test path, and
the root of the density turns its solutions into the adjoint pairs which uniqueness near a solution
asks for, with a bound that depends only on `c`, the data and the test path's integral.

## Main results

* `FarTopology.InstantonClosed.exists_adjointSolution_of_orthogonal`: solutions of the adjoint
  equation orthogonal to the line of solutions.
* `FarTopology.InstantonClosed.adjointField_rows`: the equation their pairs solve.
* `FarTopology.InstantonClosed.exists_adjointPairs_of_bordered`: the adjoint pairs.
-/

open Set Module MeasureTheory Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The covariant operators of a frame vanish at zero. -/
theorem covariant_zero (f : OrientedFrame o) (A : Form M) :
    covDeriv f A 0 = 0 ∧ starCovCurl f A 0 = 0 ∧ covAdjoint f A 0 = 0 := by
  have h0 : ∀ a, f.deriv a (0 : M → ℍ[ℝ]) = 0 := fun a => funext fun x => by
    show mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun _ => (0 : ℍ[ℝ])) x _ = 0
    rw [mfderiv_const]; rfl
  refine ⟨funext fun a => funext fun x => ?_, funext fun a => funext fun x => ?_,
    funext fun x => ?_⟩
  · simp [covDeriv, h0, Ring.lie_def]
  · simp [starCovCurl, h0, Ring.lie_def]
  · simp [covAdjoint, h0, Ring.lie_def]

/-- The pointwise product of two fields is integrable. -/
theorem integrable_pairInner (p q : PairFields e) :
    Integrable (pairInner (toPair p) (toPair q)) (Manifold.frameVolume e.toFun) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
  obtain ⟨hp1, -, hp2⟩ := isSmoothPair_toPair p
  obtain ⟨hq1, -, hq2⟩ := isSmoothPair_toPair q
  exact (hp1.continuous.inner hq1.continuous).add (continuous_finsetSum _ fun a _ =>
    (hp2 a).1.continuous.inner (hq2 a).1.continuous)

/-- The root of the density of the frame of a time, as a smooth function. -/
def rootWeight (t : ℝ) : C^∞⟮𝓡 3, M; ℝ⟯ :=
  ⟨rootDensity e (H.frame t), contMDiff_rootDensity e (H.frame t)⟩

/-- The reciprocal of the root of the density, as a smooth function. -/
def invRootWeight (t : ℝ) : C^∞⟮𝓡 3, M; ℝ⟯ :=
  ⟨fun x => (rootDensity e (H.frame t) x)⁻¹, (contMDiff_rootDensity e (H.frame t)).inv₀ fun x =>
    (rootDensity_pos e (H.frame t) x).ne'⟩

/-- The roots of the density and their reciprocals have a common bound. -/
theorem exists_rootWeight_bound : ∃ C : ℝ, 1 ≤ C ∧
    ∀ t x, |rootWeight H t x| ≤ C ∧ |invRootWeight H t x| ≤ C := by
  have hr := isSmoothFamily_rootDensity (e := e) H.frame H.smooth_frame
  have hs : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨C₁, h₁⟩ := hs.exists_bound_of_continuousOn hr.continuous.continuousOn
  obtain ⟨C₂, h₂⟩ := hs.exists_bound_of_continuousOn
    (hr.inv₀ fun p => (rootDensity_pos e (H.frame p.1) p.2).ne').continuous.continuousOn
  refine ⟨max 1 (max C₁ C₂), le_max_left _ _, fun t x => ?_⟩
  have h : H.frame t = H.frame (max 0 (min 1 t)) := by
    rcases le_total t 0 with h | h
    · rw [H.frame_left t h, H.frame_left _ (max_le le_rfl ((min_le_right _ _).trans h))]
    rcases le_total 1 t with h1 | h1
    · rw [H.frame_right t h1, H.frame_right _ (le_max_of_le_right (le_min le_rfl h1))]
    · rw [min_eq_right h1, max_eq_right h]
  have hmem : (max 0 (min 1 t), x) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set M) :=
    ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, trivial⟩
  refine ⟨?_, ?_⟩
  · show |rootDensity e (H.frame t) x| ≤ _
    rw [h, ← Real.norm_eq_abs]
    exact (h₁ _ hmem).trans ((le_max_left _ _).trans (le_max_right _ _))
  · show |(rootDensity e (H.frame t) x)⁻¹| ≤ _
    rw [h, ← Real.norm_eq_abs]
    exact (h₂ _ hmem).trans ((le_max_right _ _).trans (le_max_right _ _))

variable [T2Space M] {K₂ : ℝ} (hD : IsSliceData e H.frame H.baseGradient K₂)

omit [T2Space M] in
/-- The density is the square of its root. -/
theorem density_eq_rootDensity_mul (t : ℝ) (x : M) :
    density hD t x = rootDensity e (H.frame t) x * rootDensity e (H.frame t) x := by
  have hpos := det_transition_pos e (H.frame t) x
  rw [rootDensity_eq_sqrt, abs_of_pos hpos, Real.mul_self_sqrt (inv_nonneg.2 hpos.le)]
  rfl

/-- A multiple of a field by the root is moved in time by minus half the trace of the velocity. -/
theorem hasDerivAt_rootWeight_smul (t : ℝ) (φ : PairFields e) :
    HasDerivAt (fun s => scaleFields e (rootWeight H s) φ)
      (-mulField (fun x => ((H.frameVelocity t x).trace / 2) •
          ContinuousLinearMap.id ℝ imaginaryValues)
        ((contMDiff_half_trace H t).smul contMDiff_const)
        (scaleFields e (rootWeight H t) φ)) t := by
  have hneg : ∀ (v : PairFields e) (x : M), (-v) x = -(v x) := fun _ _ => rfl
  refine hasDerivAt_fields_of_components (u' := fun s => -mulField
      (fun x => ((H.frameVelocity s x).trace / 2) • ContinuousLinearMap.id ℝ imaginaryValues)
        ((contMDiff_half_trace H s).smul contMDiff_const) (scaleFields e (rootWeight H s) φ))
    (fun s x => ?_) ?_
  · refine ((hasDerivAt_rootDensity H s x).smul_const (φ x)).congr_deriv ?_
    simp only [hneg, mulField_apply, scaleFields_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_smul, neg_mul, neg_smul]
    rfl
  · simp only [hneg, mulField_apply, smul_apply,
      ContinuousLinearMap.id_apply, Matrix.trace_fin_three, rootWeight]
    exact ((((isSmoothFamily_frameVelocity H 0 0).continuous.add
      (isSmoothFamily_frameVelocity H 1 1).continuous).add
      (isSmoothFamily_frameVelocity H 2 2).continuous).div_const 2).smul
        ((isSmoothFamily_rootDensity (e := e) H.frame H.smooth_frame).continuous.smul
          (φ.contMDiff.continuous.comp continuous_snd)) |>.neg

variable {t : ℝ} {A : Form M} (hA : IsConnection A)

omit [T2Space M] in
/-- The operator of a time on the fields of its frame of an adjoint value and a field. -/
theorem inner_sub_homotopyTerm_rootWeight (t : ℝ) {A : Form M} (hA : IsConnection A)
    (w φ : PairFields e) :
    -⟪w, frameHessian e (H.frame t) (scaleFields e (rootWeight H t) φ) -
        homotopyTerm H t hA (scaleFields e (rootWeight H t) φ)⟫ +
      ⟪w, -mulField (fun x => ((H.frameVelocity t x).trace / 2) •
          ContinuousLinearMap.id ℝ imaginaryValues)
        ((contMDiff_half_trace H t).smul contMDiff_const)
        (scaleFields e (rootWeight H t) φ)⟫ =
    -⟪w, frameFields e (H.frame t) (operatorEnd H t hA
        ((frameFields e (H.frame t)).symm (scaleFields e (rootWeight H t) φ)))⟫ := by
  rw [frameFields_operatorEnd H (A := fun _ => A) (fun _ => hA) t,
      LinearIsometryEquiv.apply_symm_apply, inner_add_right,
    inner_neg_right]
  ring

/-- **The operator against a form**: the gauge action of the function and the adjoint of the
linearised field of the form. -/
theorem inner_operatorEnd_formFields (t : ℝ) {A : Form M} (hA : IsConnection A)
    (w : PairFields e) (x : formFields e) :
    ⟪w, frameFields e (H.frame t) (operatorEnd H t hA
        ((frameFields e (H.frame t)).symm (scaleFields e (rootWeight H t) x.1)))⟫ =
      ⟪scaleForms e (density hD t) (frameGauge (H.frame t) hA
          (scaleFunctions e (invRootWeight H t) (funProj w))), x⟫ +
        ⟪scaleForms e (rootWeight H t) (formProj w),
          movingHessian hD.smooth hD.slope t hA x⟫ := by
  set f := H.frame t
  set φ := (frameFields e f).symm (scaleFields e (rootWeight H t) x.1)
  set p : functionFields e := scaleFunctions e (invRootWeight H t) (funProj w)
  set q : PairFields f := (frameFields e f).symm (funProj w).1
  have hr : ∀ y, rootDensity e f y ≠ 0 := fun y => (rootDensity_pos e f y).ne'
  have hφ : toPair φ = (0, (toPair x.1).2) := by
    rw [toPair_frameFields_symm, toPair_scaleFields, mem_formFields.1 x.2]
    refine Prod.ext (funext fun y => ?_) (funext fun a => funext fun y => ?_)
    · simp
    · simp [rootWeight, f, smul_smul, inv_mul_cancel₀ (hr y)]
  have hq : toPair q = ((toPair p.1).1, 0) := by
    rw [toPair_frameFields_symm, toPair_funProj]
    refine Prod.ext (funext fun y => ?_) (funext fun a => funext fun y => ?_)
    · simp [p, f, toPair_scaleFields, toPair_funProj]
      rfl
    · simp
  have hEφ : toPair (extendedHessianEnd (e := f) hA φ) =
      (covAdjoint f A (toPair x.1).2, starCovCurl f A (toPair x.1).2) := by
    rw [toPair_extendedHessianEnd, hφ]
    refine Prod.ext rfl (funext fun a => funext fun y => ?_)
    simp [extendedHessian, (covariant_zero f A).1]
  have hEq : toPair (extendedHessianEnd (e := f) hA q) =
      (0, covDeriv f A (toPair p.1).1) := by
    rw [toPair_extendedHessianEnd, hq]
    refine Prod.ext ?_ (funext fun a => funext fun y => ?_)
    · simp [extendedHessian, (covariant_zero f A).2.2]
    · simp [extendedHessian, (covariant_zero f A).2.1]
  have hop : (toPair (operatorEnd H t hA φ)).1 = covAdjoint f A (toPair x.1).2 ∧
      (toPair (operatorEnd H t hA φ)).2 =
        (toPair (movingHessian hD.smooth hD.slope t hA x : PairFields e)).2 := by
    rw [toPair_operatorEnd, hφ, toPair_movingHessian]
    refine ⟨funext fun y => ?_, funext fun a => funext fun y => ?_⟩
    · simp [Homotopy.operatorAt, extendedHessian, f]
    · simp only [Homotopy.operatorAt, extendedHessian, Prod.snd_add, Pi.add_apply, pathSlope]
      rw [(covariant_zero (H.frame t) A).1, Pi.zero_apply, Pi.zero_apply, zero_add, add_assoc]
      rfl
  have hsym : ⟪frameFields e f (extendedHessianEnd (e := f) hA q), frameFields e f φ⟫ =
      ⟪frameFields e f q, frameFields e f (extendedHessianEnd (e := f) hA φ)⟫ := by
    rw [LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]
    exact isSymmetric_extendedHessianEnd (e := f) hA q φ
  have h1 : ⟪scaleForms e (density hD t) (frameGauge f hA p), x⟫ =
      ⟪frameFields e f (extendedHessianEnd (e := f) hA q), frameFields e f φ⟫ := by
    rw [Submodule.coe_inner, coe_scaleForms, inner_eq_integral_pairInner,
      inner_eq_integral_pairInner]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp [pairInner, toPair_scaleFields, toPair_frameGauge, toPair_frameFields, hEq, hφ,
      mem_formFields.1 x.2, mem_formFields.1 (frameGauge f hA p).2,
      density_eq_rootDensity_mul H hD, real_inner_smul_left, real_inner_smul_right, f,
      mul_assoc]
  rw [h1, hsym, inner_eq_integral_pairInner, inner_eq_integral_pairInner, Submodule.coe_inner,
    inner_eq_integral_pairInner, ← integral_add]
  · refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hop1 := congrFun hop.1 y
    have hop2 := fun a => congrFun (congrFun hop.2 a) y
    simp [pairInner, toPair_scaleFields, toPair_frameFields, hop1, hop2, hq, hEφ, p,
        -toPair_operatorEnd,
      toPair_funProj, toPair_formProj, show rootWeight H t y = rootDensity e f y from rfl,
      show invRootWeight H t y = (rootDensity e f y)⁻¹ from rfl, f, real_inner_smul_left,
      real_inner_smul_right, mem_formFields.1
      (movingHessian hD.smooth hD.slope t hA x).2, smul_smul, mul_inv_cancel₀ (hr y)]
  all_goals exact integrable_pairInner _ _

omit [T2Space M] in
/-- **The operator against a function**: the gauge action and the rate of the density. -/
theorem inner_operatorEnd_functionFields (t : ℝ) {A : Form M} (hA : IsConnection A)
    (w : PairFields e) (ψ : functionFields e) :
    ⟪w, frameFields e (H.frame t) (operatorEnd H t hA
        ((frameFields e (H.frame t)).symm (scaleFields e (rootWeight H t) ψ.1)))⟫ =
      ⟪scaleForms e (rootWeight H t) (formProj w), frameGauge (H.frame t) hA ψ⟫ -
        ⟪scaleFunctions e (densityRate hD t) (scaleFunctions e (invRootWeight H t) (funProj w)),
          ψ⟫ := by
  set f := H.frame t
  set φ := (frameFields e f).symm (scaleFields e (rootWeight H t) ψ.1)
  have hr : ∀ y, rootDensity e f y ≠ 0 := fun y => (rootDensity_pos e f y).ne'
  have hφ : toPair φ = ((toPair ψ.1).1, 0) := by
    rw [toPair_frameFields_symm, toPair_scaleFields, mem_functionFields.1 ψ.2]
    refine Prod.ext (funext fun y => ?_) (funext fun a => funext fun y => ?_)
    · simp [rootWeight, f, smul_smul, inv_mul_cancel₀ (hr y)]
    · simp
  have hz : homotopyGradientDeriv H t A 0 = 0 := by
    simpa using homotopyGradientDeriv_smul H t 0 hA (b := (0 : Form M)) isConnection_trivial
  have hop : toPair (operatorEnd H t hA φ) =
      (fun y => (H.frameVelocity t y).trace • (toPair ψ.1).1 y,
        covDeriv f A (toPair ψ.1).1) := by
    rw [toPair_operatorEnd, hφ, operatorAt_eq H t hA (u := ((toPair ψ.1).1, 0))
      isConnection_trivial, hz]
    refine Prod.ext (funext fun y => ?_) (funext fun a => funext fun y => ?_)
    · simp [extendedHessian, (covariant_zero f A).2.2, f]
    · simp [extendedHessian, (covariant_zero f A).2.1, matForm, f]
  rw [inner_eq_integral_pairInner, Submodule.coe_inner, Submodule.coe_inner,
    inner_eq_integral_pairInner, inner_eq_integral_pairInner,
    ← integral_sub (integrable_pairInner _ _) (integrable_pairInner _ _)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp [pairInner, toPair_scaleFields, toPair_frameFields, toPair_frameGauge, hop,
    toPair_funProj, toPair_formProj, mem_functionFields.1 ψ.2,
    mem_formFields.1 (frameGauge f hA ψ).2, -toPair_operatorEnd,
    show rootWeight H t y = rootDensity e f y from rfl,
    show invRootWeight H t y = (rootDensity e f y)⁻¹ from rfl,
    show densityRate hD t y = -((H.frameVelocity t y).trace * density hD t y) from rfl,
    density_eq_rootDensity_mul H hD, f, real_inner_smul_left, real_inner_smul_right,
    ]
  field_simp
  ring

omit [T2Space M] in
/-- Against a function a field pairs by its function part. -/
theorem inner_funProj (v : PairFields e) (ψ : functionFields e) :
    ⟪funProj v, ψ⟫ = ⟪v, (ψ : PairFields e)⟫ := by
  conv_rhs => rw [← funProj_add_formProj v, inner_add_left, inner_form_function, add_zero]
  rfl

/-- A solution of the adjoint equation against a constant field times the root. -/
theorem hasDerivAt_inner_rootWeight {Z : ℝ → Form M} (hZ : ∀ t, IsConnection (Z t))
    {w g : ℝ → PairFields e}
    (hw : ∀ t, HasDerivAt (fun s => (w s : Completion (PairFields e)))
      ((g t + (transposeTerm H t (hZ t) (w t) - frameHessian e (H.frame t) (w t)) : PairFields e) :
        Completion (PairFields e)) t) (φ : PairFields e) (t : ℝ) :
    HasDerivAt (fun s => ⟪w s, scaleFields e (rootWeight H s) φ⟫)
      (⟪g t, scaleFields e (rootWeight H t) φ⟫ -
        ⟪w t, frameFields e (H.frame t) (operatorEnd H t (hZ t)
          ((frameFields e (H.frame t)).symm (scaleFields e (rootWeight H t) φ)))⟫) t := by
  have h := (hw t).inner ℝ ((Completion.toComplL (𝕜 := ℝ) (E := PairFields e)).hasFDerivAt
    |>.comp_hasDerivAt t (hasDerivAt_rootWeight_smul H t φ))
  simp only [Function.comp_apply, Completion.coe_toComplL, Completion.inner_coe] at h
  refine h.congr_deriv ?_
  have e1 := inner_sub_homotopyTerm_rootWeight H t (hZ t) (w t) φ
  simp only [inner_sub_right, inner_add_left, inner_sub_left, inner_transposeTerm,
    inner_frameHessian] at e1 ⊢
  linarith

/-- The fields of the pair of an adjoint solution: the function over the root of the density and
the form times it. -/
def adjointField (t : ℝ) (w : PairFields e) : PairFields e :=
  (scaleFunctions e (invRootWeight H t) (funProj w) : PairFields e) +
    scaleForms e (rootWeight H t) (formProj w)

omit [CompactSpace M] [T2Space M] in
/-- The form of the pair. -/
theorem formProj_adjointField (t : ℝ) (w : PairFields e) :
    formProj (adjointField H t w) = scaleForms e (rootWeight H t) (formProj w) :=
  formFields_ext (by
    simp [adjointField, toPair_scaleFields, toPair_funProj, toPair_formProj, Pi.zero_def])

omit [CompactSpace M] [T2Space M] in
/-- The function of the pair. -/
theorem funProj_adjointField (t : ℝ) (w : PairFields e) :
    funProj (adjointField H t w) = scaleFunctions e (invRootWeight H t) (funProj w) :=
  Subtype.ext (toPair_injective (by
    simp [adjointField, toPair_scaleFields, toPair_funProj, toPair_formProj, Pi.zero_def]))

/-- The pairs of an exponentially small solution are exponentially small bounded smooth paths of
fields. -/
theorem isBddFieldPath_adjointField [ConnectedSpace M] {φ : ℝ → ℝ} {w : ℝ → PairFields e}
    (hw : IsBddFieldPath (trivialScale e) fun t => Real.exp (φ t) • w t) :
    IsBddFieldPath (trivialScale e) fun t => Real.exp (φ t) • adjointField H t (w t) := by
  have hr := isSmoothFamily_rootDensity (e := e) H.frame H.smooth_frame
  have hZ : IsSmoothFamily fun t x => pairMultiplier ((rootDensity e (H.frame t) x)⁻¹,
      fun a b : Fin 3 => if a = b then rootDensity e (H.frame t) x else 0) :=
    isSmoothFamily_pairMultiplier (hr.inv₀ fun p => (rootDensity_pos e (H.frame p.1) p.2).ne')
      fun a b => by
        by_cases h : a = b
        · simp only [h, if_true]; exact hr
        · simp only [h, if_false]; exact contMDiff_const
  obtain ⟨B, hB⟩ := exists_isZeroOrderPath_mulField (e := e) isConnection_trivial hZ (R := 1)
    (fun t ht => by rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)])
    fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]
  refine (congrArg (IsBddFieldPath _) (funext fun t => ?_)).mp
    (hB.isBddFieldPath isConnection_trivial hw)
  rw [map_smul]
  refine congrArg _ (toPair_injective (Prod.ext (funext fun x => ?_)
    (funext fun a => funext fun x => ?_)))
  · show (pairMultiplier _ (w t x) : PairValue) 0 = _
    simp [coe_pairMultiplier, adjointField, toPair_scaleFields, toPair_funProj, toPair_formProj]
    rfl
  · show (pairMultiplier _ (w t x) : PairValue) a.succ = _
    simp [coe_pairMultiplier, adjointField, toPair_scaleFields, toPair_funProj, toPair_formProj]
    rfl

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- A path bounded after a weight growing at both ends tends to zero. -/
theorem tendsto_norm_of_mem_weightedBounded {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r : ℝ} (hr : 0 < r) {v : ℝ → V} {D : ℝ}
    (hv : ∀ t, ‖Real.exp (weightExponent (-r) r t) • v t‖ ≤ D) :
    Tendsto (fun t => ‖v t‖) (cocompact ℝ) (𝓝 0) := by
  have hb : ∀ t, ‖v t‖ ≤ D * Real.exp (-weightExponent (-r) r t) := fun t => by
    have h := hv t
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h
  have hlim : Tendsto (fun t => D * Real.exp (-weightExponent (-r) r t)) (cocompact ℝ)
      (𝓝 (D * 0)) := by
    refine (Real.tendsto_exp_atBot.comp ?_).const_mul D
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    constructor
    · refine (tendsto_id.const_mul_atBot hr).congr' ?_
      filter_upwards [eventually_lt_atBot (-1)] with t ht
      rw [(weightExponent_eventuallyEq_atBot (-r) r t ht).eq_of_nhds]
      simp
    · refine (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hr)).congr' ?_
      filter_upwards [eventually_gt_atTop 1] with t ht
      rw [(weightExponent_eventuallyEq_atTop (-r) r t ht).eq_of_nhds]
      simp
  rw [mul_zero] at hlim
  exact squeeze_zero (fun t => norm_nonneg _) hb hlim

/-- An exponentially small path of fields is a bounded smooth path of pairs which tends to zero
with its derivative. -/
theorem exists_decayingPairPath [ConnectedSpace M] {r : ℝ} (hr : 0 < r) {U : ℝ → PairFields e}
    (hU : IsBddFieldPath (trivialScale e) fun t => Real.exp (weightExponent (-r) r t) • U t) :
    ∃ (u : PairPath M) (hu : IsBddPairPath e u), (∀ t, hu.fieldPath t = U t) ∧
      Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
      Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) := by
  set φ := weightExponent (-r) r
  have hu : IsBddPairPath e fun t => toPair (U t) := by
    have h := isBddPairPath_toPair isConnection_trivial hU
    simp only [map_smul] at h
    simpa [weightExponent] using
      isBddPairPath_exp_smul_of_le (a' := 0) (b' := 0) (neg_nonpos.2 hr.le) hr.le h
  have hfp : ∀ t, hu.fieldPath t = U t := fun t =>
    toPair_injective (IsBddPairPath.toPair_fieldPath hu t)
  obtain ⟨q, hq, hqd, -⟩ :=
    hU.exists_deriv (trivialScale e) (exists_jetNorm_le_extendedHessian _)
  obtain ⟨D, hD⟩ := (hU 0 0).exists_bound
  obtain ⟨Dq, hDq⟩ := (hq 0 0).exists_bound
  obtain ⟨Dd, hDd⟩ := (isBddSmooth_deriv_weightExponent (-r) r 0).exists_bound
  simp only [SolvableOperator.embed_zero, Completion.norm_coe] at hD hDq
  refine ⟨_, hu, hfp, ?_, ?_⟩
  · simpa only [hfp] using tendsto_norm_of_mem_weightedBounded hr hD
  refine tendsto_norm_of_mem_weightedBounded hr (D := Dq + Dd * D) fun t => ?_
  have hφ : HasDerivAt φ (deriv φ t) t :=
    ((contDiff_weightExponent (-r) r).differentiable (by simp) t).hasDerivAt
  have h1 := (hφ.exp.fun_smul (hasDerivAt_fields hu t))
  simp only [hfp] at h1
  have h2 := (Completion.toComplL (𝕜 := ℝ) (E := PairFields e)).hasFDerivAt.comp_hasDerivAt t h1
  have h3 : HasDerivAt (fun s => ((Real.exp (φ s) • U s : PairFields e) :
      Completion (PairFields e))) (q t : Completion (PairFields e)) t := by
    simpa only [SolvableOperator.embed_zero] using hqd 0 t
  have h4 : q t = Real.exp (φ t) • hu.timeDeriv.fieldPath t +
      (Real.exp (φ t) * deriv φ t) • U t :=
    Completion.coe_injective _ (h3.unique h2)
  rw [show Real.exp (φ t) • hu.timeDeriv.fieldPath t =
    q t - deriv φ t • Real.exp (φ t) • U t by
      rw [h4, smul_smul, mul_comm (deriv φ t), add_sub_cancel_right]]
  refine (norm_sub_le _ _).trans (add_le_add (hDq t) ?_)
  rw [norm_smul]
  exact mul_le_mul (hDd t) (hD t) (norm_nonneg _) ((norm_nonneg _).trans (hDd t))

/-- The reversed adjoint of the term along a solution tends exponentially to the ends in the other
order. -/
theorem exists_reversed_rates [ConnectedSpace M] {Z : ℝ → Form M} (hZ : ∀ t, IsConnection (Z t))
    {α β : Form M} (hα : IsConnection α) (hβ : IsConnection β)
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB₀ : IsZeroOrderPath isConnection_trivial (fun t => homotopyTerm H t (hZ t)) B) {C κ : ℝ}
    (hκ : 0 < κ) (hm : ∀ t, t ≤ 0 → ‖B t - endTerm P π hα‖ ≤ C * Real.exp (κ * t))
    (hp : ∀ t, 0 ≤ t → ‖B t - movedTerm e e' isConnection_trivial (endTerm P' π' hβ)‖ ≤
      C * Real.exp (-κ * t)) :
    ∃ (B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) (C' : ℝ),
      IsZeroOrderPath isConnection_trivial (fun t => transposeTerm H (-t) (hZ (-t))) B' ∧
      (∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) ∧
      (∀ t, 0 ≤ t → ‖B' t - endTerm P π hα‖ ≤ C' * Real.exp (-κ * t)) ∧
      ∀ t, t ≤ 0 → ‖B' t - movedTerm e e' isConnection_trivial (endTerm P' π' hβ)‖ ≤
        C' * Real.exp (κ * t) := by
  obtain ⟨B', hB', hadj, hB'B⟩ := exists_reversed_adjoint H hZ hB₀
  set Bm := endTerm P π hα
  set Bp := movedTerm e e' isConnection_trivial (endTerm P' π' hβ)
  set C' := C + (‖B'‖ + ‖Bm‖ + ‖Bp‖) * Real.exp κ
  have hC0 : 0 ≤ (‖B'‖ + ‖Bm‖ + ‖Bp‖) * Real.exp κ := by positivity
  have htriv : ∀ t, -1 ≤ t → t ≤ 1 → ∀ X, ‖X‖ ≤ ‖Bm‖ + ‖Bp‖ →
      ‖B' t - X‖ ≤ (‖B'‖ + ‖Bm‖ + ‖Bp‖) * Real.exp κ * Real.exp (-κ * |t|) := fun t h₁ h₂ X hX => by
    refine ((norm_sub_le _ _).trans (add_le_add (B'.norm_coe_le_norm t) hX)).trans ?_
    rw [mul_assoc, ← Real.exp_add, ← add_assoc]
    refine le_mul_of_one_le_right (by positivity) (Real.one_le_exp ?_)
    nlinarith [abs_le.2 ⟨h₁, h₂⟩]
  have hC' : C ≤ C' := le_add_of_nonneg_right hC0
  have hC'' : (‖B'‖ + ‖Bm‖ + ‖Bp‖) * Real.exp κ ≤ C' :=
    le_add_of_nonneg_left (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hp 0 le_rfl))
      (Real.exp_pos _))
  have hp' : ∀ t, 0 ≤ t → ‖B' t - Bm‖ ≤ C' * Real.exp (-κ * t) := fun t ht => by
    rcases ht.eq_or_lt with h | h
    · subst h
      refine (htriv 0 (by norm_num) zero_le_one Bm (by simp)).trans ?_
      rw [abs_zero]
      exact mul_le_mul_of_nonneg_right hC'' (Real.exp_pos _).le
    · rw [hB'B t fun hmem => by linarith [hmem.1]]
      refine (hm (-t) (by linarith)).trans ?_
      rw [mul_neg, ← neg_mul]
      exact mul_le_mul_of_nonneg_right hC' (Real.exp_pos _).le
  have hm' : ∀ t, t ≤ 0 → ‖B' t - Bp‖ ≤ C' * Real.exp (κ * t) := fun t ht => by
    rcases lt_or_ge t (-1) with h | h
    · rw [hB'B t fun hmem => by linarith [hmem.2]]
      refine (hp (-t) (by linarith)).trans ?_
      rw [neg_mul_neg]
      exact mul_le_mul_of_nonneg_right hC' (Real.exp_pos _).le
    · refine (htriv t h (ht.trans zero_le_one) Bp (by simp)).trans ?_
      rw [abs_of_nonpos ht, neg_mul_neg]
      exact mul_le_mul_of_nonneg_right hC'' (Real.exp_pos _).le
  exact ⟨B', C', hB', hadj, hp', hm'⟩

omit [T2Space M] in
/-- Before the interpolation the moving operator is that of the first frame. -/
theorem movingHessian_of_nonpos {t : ℝ} (ht : t ≤ 0) : Cylinder.movingHessian e H.frame t =
    -(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial) := by
  rw [Cylinder.movingHessian, H.frame_left t ht, frameHessian_self]

/-- The gaps of the ends of the two equations along a solution. -/
theorem exists_endGaps [ConnectedSpace M] {α β : Form M} (hα : IsConnection α)
    (hβ : IsConnection β) (hαi : Function.Injective (hessianEnd P π hα))
    (hβi : Function.Injective (hessianEnd P' π' hβ)) :
    ∃ μm μp : ℝ,
      IsEndGap toCompletion (Cylinder.movingHessian e H.frame (-1)) (endTerm P π hα) μm ∧
      IsEndGap toCompletion (Cylinder.movingHessian e H.frame 1)
        (movedTerm e e' isConnection_trivial (endTerm P' π' hβ)) μp ∧
      IsEndGap toCompletion (Cylinder.movingHessian e (fun t => H.frame (-t)) 1)
        (endTerm P π hα) μm ∧
      IsEndGap toCompletion
      (Cylinder.movingHessian e (fun t => H.frame (-t)) (-1))
        (movedTerm e e' isConnection_trivial (endTerm P' π' hβ)) μp := by
  set Bm := endTerm P π hα
  set Bp := movedTerm e e' isConnection_trivial (endTerm P' π' hβ)
  have hA0 := fun t ht => movingHessian_of_nonpos H (t := t) ht
  obtain ⟨μm, -, hgm⟩ := exists_isEndGap_hessian isConnection_trivial hα hαi (endTerm_coe hα)
  obtain ⟨μp, -, hgp⟩ := exists_isEndGap_hessian isConnection_trivial hβ hβi (endTerm_coe hβ)
  have hgp1 := isEndGap_movingHessian e e' isConnection_trivial (F := H.frame)
    (H.frame_right 1 le_rfl) hgp
  have hgm1 : IsEndGap toCompletion (Cylinder.movingHessian e H.frame (-1)) Bm μm := by
    rw [hA0 (-1) (by norm_num)]
    exact hgm
  have hgp2 : IsEndGap toCompletion
      (Cylinder.movingHessian e (fun t => H.frame (-t)) (-1)) Bp μp :=
    isEndGap_movingHessian e e' isConnection_trivial (F := fun t => H.frame (-t))
      (H.frame_right _ (by norm_num)) hgp
  have hgm2 : IsEndGap toCompletion
      (Cylinder.movingHessian e (fun t => H.frame (-t)) 1) Bm μm := hgm1
  exact ⟨μm, μp, hgm1, hgp1, hgm2, hgp2⟩

omit [T2Space M] in
/-- The moving operator runs through the interval of interpolation. -/
theorem exists_runPath_movingHessian : ∃ θ : ℝ → ℝ, Continuous θ ∧ (∀ t, t ≤ -1 → θ t = 0) ∧
    (∀ t, 1 ≤ t → θ t = 1) ∧
    (fun t => Cylinder.movingHessian e H.frame (θ t)) = Cylinder.movingHessian e H.frame ∧
    (fun t => Cylinder.movingHessian e H.frame (θ (-t))) =
      fun t => Cylinder.movingHessian e H.frame (-t) := by
  have h : ∀ t, Cylinder.movingHessian e H.frame (max 0 (min 1 t)) =
      Cylinder.movingHessian e H.frame t := fun t => by
    rcases le_total t 0 with h | h
    · rw [max_eq_left ((min_le_right _ _).trans h), Cylinder.movingHessian, Cylinder.movingHessian,
        H.frame_left t h, H.frame_left 0 le_rfl]
    rcases le_total 1 t with h1 | h1
    · rw [min_eq_left h1, max_eq_right zero_le_one, Cylinder.movingHessian, Cylinder.movingHessian,
        H.frame_right t h1, H.frame_right 1 le_rfl]
    · rw [min_eq_right h1, max_eq_right h]
  exact ⟨fun t => max 0 (min 1 t), by fun_prop,
    fun t ht => max_eq_left ((min_le_right _ _).trans (by linarith)),
    fun t ht => (congrArg (max 0) (min_eq_left ht)).trans (max_eq_right zero_le_one),
    funext h, funext fun t => h (-t)⟩

/-- One multiple of the fields is no solution at any time of the interpolation. -/
theorem exists_gap_movingHessian [ConnectedSpace M]
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) : ∃ gap : ℝ,
    ∀ σ ∈ Icc (0 : ℝ) 1, ∀ φ : PairFields e,
      Cylinder.movingHessian e H.frame (0 + (1 - 0) * σ) φ + gap • toCompletion φ = 0 →
        toCompletion φ = 0 := by
  obtain ⟨gap, hgap0, hgap⟩ := exists_gap_frameHessian hM H.frame H.smooth_frame
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  refine ⟨gap, fun σ hσ φ hφ => ?_⟩
  simp only [sub_zero, one_mul, zero_add] at hφ
  have h0 : (frameHessian e (H.frame σ) - gap • LinearMap.id : End ℝ (PairFields e)) φ = 0 := by
    refine Completion.coe_injective (PairFields e) ?_
    simp only [Cylinder.movingHessian, LinearMap.neg_apply, LinearMap.comp_apply,
      toCompletion_apply] at hφ
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Completion.coe_sub,
      Completion.coe_smul, Completion.coe_zero, sub_eq_zero]
    exact neg_add_eq_zero.1 hφ
  rw [hgap σ hσ gap hgap0.ne' (abs_of_pos hgap0).le (h0.trans (map_zero _).symm), map_zero]

omit [T2Space M] in
/-- A Fredholm equation has a cokernel of finite dimension. -/
theorem finiteDimensional_pathCokernel {S V : Type*} [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {i : S →ₗ[ℝ] V} {T : ℝ → S →ₗ[ℝ] V}
    {D : ℝ →ᵇ (V →L[ℝ] V)} (h : ContinuousLinearMap.IsFredholm (graphMap i T D)) :
    FiniteDimensional ℝ ((ℝ →ᵇ V) ⧸ pathRightHandSides i T D) := by
  have := h.finite_coker
  exact Module.Finite.equiv (Submodule.quotEquivOfEq _ _ range_graphMap)

/-- The indices of the two equations along a solution cancel, and the reversed one has a cokernel
of finite dimension. -/
theorem pathIndex_reversed [ConnectedSpace M] (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    {α β : Form M} (hα : IsConnection α) (hβ : IsConnection β)
    (hαi : Function.Injective (hessianEnd P π hα))
    (hβi : Function.Injective (hessianEnd P' π' hβ))
    {B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    {Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hEm : ∀ u : PairFields e, Bm u = ((extendedHessianEnd isConnection_trivial u -
      hessianEnd P π hα u : PairFields e) : Completion (PairFields e)))
    {Bp : Completion (PairFields e') →L[ℝ] Completion (PairFields e')}
    (hEp : ∀ u : PairFields e', Bp u = ((extendedHessianEnd isConnection_trivial u -
      hessianEnd P' π' hβ u : PairFields e') : Completion (PairFields e')))
    (hBm : Tendsto B atBot (𝓝 Bm))
    (hBp : Tendsto B atTop (𝓝 (movedTerm e e' isConnection_trivial Bp)))
    (hB'p : Tendsto B' atTop (𝓝 Bm))
    (hB'm : Tendsto B' atBot (𝓝 (movedTerm e e' isConnection_trivial Bp))) :
    pathIndex toCompletion (Cylinder.movingHessian e H.frame) B +
        pathIndex toCompletion (fun t => Cylinder.movingHessian e H.frame (-t)) B' = 0 ∧
      FiniteDimensional ℝ ((ℝ →ᵇ Completion (PairFields e)) ⧸
        pathRightHandSides toCompletion (fun t => Cylinder.movingHessian e H.frame (-t)) B') := by
  have hA0 := fun t ht => movingHessian_of_nonpos H (t := t) ht
  obtain ⟨Gm, hGm⟩ := exists_isEndOperator_hessian isConnection_trivial hα hαi hEm
  obtain ⟨Gp', hGp'⟩ :=
    exists_isEndOperator_hessian isConnection_trivial hβ hβi hEp
  rw [← hA0 0 le_rfl] at hGm
  obtain ⟨Gp, hGp⟩ :=
    exists_isEndOperator_movingHessian e e' isConnection_trivial (H.frame_right 1 le_rfl) hGp'
  obtain ⟨gap, hker⟩ := exists_gap_movingHessian H hM
  obtain ⟨θ, hθc, hθm, hθp, e₁, e₂⟩ := exists_runPath_movingHessian H
  have hsum := pathIndex_add_reverse (A := Cylinder.movingHessian e H.frame) (B := B) (B' := B')
    (inner_movingHessian H.frame) (eventually_norm_movingHessian_sub_le H.frame H.smooth_frame)
    (exists_eigenBasis_movingHessian H.frame) (θ := θ) (lo := 0) (hi := 1)
    (a := 1) (c := gap) hθc hθm hθp hker hGp hGm hBp hBm hB'p hB'm
  refine ⟨(congrArg₂ (fun X Y =>
    pathIndex toCompletion X B + pathIndex toCompletion Y B' = 0) e₁ e₂).mp hsum, ?_⟩
  rw [← e₂]
  exact finiteDimensional_pathCokernel
      (isFredholm_graphMap_comp (B := B') (inner_movingHessian H.frame)
    (eventually_norm_movingHessian_sub_le H.frame H.smooth_frame)
    (exists_eigenBasis_movingHessian H.frame) (lo := 1) (hi := 0) (a := 1) hGm hGp hB'p hB'm
    (θ := fun t => θ (-t)) (hθc.comp continuous_neg) (fun t ht => hθp (-t) (by linarith))
    fun t ht => hθm (-t) (by linarith))

/-- A bounded solution of the reversed equation with a reversed field of compact support gives an
exponentially small solution of the adjoint equation. -/
theorem exists_reversed_strongFields [ConnectedSpace M] {Z : ℝ → Form M}
    (hZ : ∀ t, IsConnection (Z t))
    {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB' : IsZeroOrderPath isConnection_trivial (fun t => transposeTerm H (-t) (hZ (-t))) B')
    {Bm Bp : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {C κ μm μp : ℝ}
    (hκ : 0 < κ) (hp : ∀ t, 0 ≤ t → ‖B' t - Bm‖ ≤ C * Real.exp (-κ * t))
    (hm : ∀ t, t ≤ 0 → ‖B' t - Bp‖ ≤ C * Real.exp (κ * t))
    (hgm : IsEndGap toCompletion (Cylinder.movingHessian e (fun t => H.frame (-t)) 1) Bm μm)
    (hgp : IsEndGap toCompletion (Cylinder.movingHessian e (fun t => H.frame (-t)) (-1)) Bp μp)
    {g : ℝ → PairFields e} (hg : IsBddFieldPath (trivialScale e) g) {L : ℝ}
    (hL : ∀ t, L ≤ |t| → g t = 0) {x : ℝ →ᵇ Completion (PairFields e)}
    (hx : IsWeakPath toCompletion (Cylinder.movingHessian e fun t => H.frame (-t)) B'
      (fun t => -(g (-t) : Completion (PairFields e))) x) :
    ∃ (r : ℝ) (w : ℝ → PairFields e), 0 < r ∧
      IsBddFieldPath (trivialScale e) (fun t => Real.exp (weightExponent (-r) r t) • w t) ∧
      Tendsto (fun t => ‖w t‖) (cocompact ℝ) (𝓝 0) ∧
      ∀ t, HasDerivAt (fun s => (w s : Completion (PairFields e)))
        ((g t + (transposeTerm H t (hZ t) (w t) - frameHessian e (H.frame t) (w t)) :
          PairFields e) : Completion (PairFields e)) t := by
  have hF' : ∀ a b, IsSmoothFamily fun t x => e.transition (H.frame (-t)) x a b := fun a b =>
    (H.smooth_frame a b).comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hneg : (fun t => ((-g (-t) : PairFields e) : Completion (PairFields e))) =
      fun t => -(g (-t) : Completion (PairFields e)) := funext fun t => Completion.coe_neg _
  obtain ⟨r, p, hr, hpb, hpx, -, hpd⟩ := exists_strongFields_of_isWeakPath
    (F := fun t => H.frame (-t)) hF' zero_le_one
    (fun t ht => by rw [H.frame_right _ (by linarith), H.frame_right _ (by norm_num)])
    (fun t ht => by rw [H.frame_left _ (by linarith), H.frame_left _ (by norm_num)])
    hB' hκ hp hm hgm hgp (g := fun t => -g (-t))
    (fun n j => by
      simpa using ((hg n j).comp_neg).map (-ContinuousLinearMap.id ℝ (Completion (PairFields e))))
    (R := L) (fun t ht => by rw [hL (-t) (by rwa [abs_neg]), neg_zero]) (x := x)
    (hneg.symm ▸ hx)
  have hwb : IsBddFieldPath (trivialScale e) fun t => Real.exp (weightExponent (-r) r t) • p (-t) :=
    fun n j => by simpa only [weightExponent_apply_neg, neg_neg] using (hpb n j).comp_neg
  obtain ⟨D, hD⟩ := (hwb 0 0).exists_bound
  simp only [SolvableOperator.embed_zero, Completion.norm_coe] at hD
  refine ⟨r, fun t => p (-t), hr, hwb, tendsto_norm_of_mem_weightedBounded hr hD, fun t => ?_⟩
  have h := ((hpd (-t)).scomp t (hasDerivAt_neg t)).congr_of_eventuallyEq
    (f₁ := fun s => (p (-s) : Completion (PairFields e))) (.of_forall fun s => hpx (-s))
  refine h.congr_deriv ?_
  rw [neg_one_smul, ← Completion.coe_neg]
  refine congrArg _ ?_
  simp only [neg_neg]
  abel

/-- **Solutions of the reversed equation along a solution.**  Where the moving equation bordered
by `q` is bounded below by `c` and solvable, it has one solution `k` with value one, and every
bounded smooth path of fields of compact support orthogonal to `k` is the right hand side of an
exponentially small solution of the adjoint equation, the integral of whose norm is at most `c`
times that of the right hand side. -/
theorem exists_adjointSolution_of_orthogonal [ConnectedSpace M]
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {α β : Form M} {Z : ℝ → Form M}
    (hflow : H.IsFlowLine α β Z) (hα : IsConnection α) (hβ : IsConnection β)
    (hαi : Function.Injective (hessianEnd P π hα))
    (hβi : Function.Injective (hessianEnd P' π' hβ))
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : ∀ t (u : PairFields e), B t (u : Completion (PairFields e)) =
      (homotopyTerm H t (hflow.1 t) u : Completion (PairFields e)))
    (q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hlow : ∀ f v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B f v →
        ‖v‖ ≤ c * (‖f‖ + |q v|))
    (hex : ∀ (f : ℝ →ᵇ Completion (PairFields e)) (y : ℝ), ∃ v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B f v ∧ q v = y) :
    ∃ k : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B 0 k ∧ q k = 1 ∧ ‖k‖ ≤ c ∧
      ∀ g : ℝ → PairFields e, IsBddFieldPath (trivialScale e) g → ∀ L, (∀ t, L ≤ |t| → g t = 0) →
        ∫ t, ⟪(g t : Completion (PairFields e)), k t⟫ = 0 →
        ∃ (r : ℝ) (w : ℝ → PairFields e), 0 < r ∧
          IsBddFieldPath (trivialScale e) (fun t => Real.exp (weightExponent (-r) r t) • w t) ∧
          (∀ t, HasDerivAt (fun s => (w s : Completion (PairFields e)))
            ((g t + (transposeTerm H t (hflow.1 t) (w t) -
              frameHessian e (H.frame t) (w t)) : PairFields e) : Completion (PairFields e)) t) ∧
          ∀ R G, 0 ≤ R → (∀ S, 0 ≤ S → ∫ t in -S..S, ‖g t‖ ≤ G) →
            ∫ t in -R..R, ‖w t‖ ≤ c * G := by
  obtain ⟨B₀, C, κ, hκ, hB₀, hm, hp, hBm, hBp⟩ := exists_homotopyPath H α β hflow hα hβ
  obtain rfl : B = B₀ := BoundedContinuousFunction.ext fun t => ContinuousLinearMap.ext fun x => by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih u => rw [hB, hB₀.apply_coe]
  obtain ⟨B', C', hB', hadj, hp', hm'⟩ := exists_reversed_rates H hflow.1 hα hβ hB₀ hκ hm hp
  obtain ⟨μm, μp, hgm1, hgp1, hgm2, hgp2⟩ := exists_endGaps H hα hβ hαi hβi
  obtain ⟨hsum, hfin⟩ := pathIndex_reversed H hM hα hβ hαi hβi (endTerm_coe hα)
    (endTerm_coe hβ) hBm hBp
    (tendsto_atTop_of_norm_sub_le hκ hp') (tendsto_atBot_of_norm_sub_le hκ hm')
  have hFl : ∀ t, t ≤ 0 → H.frame t = e := H.frame_left
  obtain ⟨htop, hone, hsolve, k, hk, hk1, hkc⟩ := exists_kernel_of_bordered q hlow hex
  have hks : IsStrongPath toCompletion (Cylinder.movingHessian e H.frame) B k :=
    isStrongPath_of_isWeakPath H.smooth_frame zero_le_one
      (fun t ht => by rw [hFl t (by linarith), hFl (-1) (by norm_num)])
      (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]) hB₀ hκ hp hm hgp1 hgm1 hk
  have hF' : ∀ a b, IsSmoothFamily fun t x => e.transition (H.frame (-t)) x a b := fun a b =>
    (H.smooth_frame a b).comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hrev : ∀ x : ℝ →ᵇ Completion (PairFields e), IsWeakPath toCompletion
      (fun t => Cylinder.movingHessian e H.frame (-t)) B' 0 x → x = 0 := fun x hx =>
    eq_zero_of_isStrongPath_reversed hadj htop
      (isStrongPath_of_isWeakPath (F := fun t => H.frame (-t)) hF' zero_le_one
        (fun t ht => by rw [H.frame_right _ (by linarith), H.frame_right _ (by norm_num)])
        (fun t ht => by rw [hFl _ (by linarith), hFl _ (by norm_num)])
        hB' hκ hp' hm' hgm2 hgp2 hx)
  refine ⟨k, hk, hk1, hkc, fun g hg L hL hgk => ?_⟩
  have hk0 : k ≠ 0 := fun h => by
    rw [h, map_zero] at hk1
    exact zero_ne_one hk1
  obtain ⟨D, hD⟩ := (hg 0 0).exists_bound
  simp only [SolvableOperator.embed_zero] at hD
  have hgc : Continuous fun t => (g t : Completion (PairFields e)) := by
    simpa only [SolvableOperator.embed_zero] using (hg 0 0).continuous
  obtain ⟨f, hf⟩ : ∃ f : ℝ →ᵇ Completion (PairFields e),
      ⇑f = fun t => -(g (-t) : Completion (PairFields e)) :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun t => -(g (-t) : Completion (PairFields e)))
      (hgc.comp continuous_neg).neg D fun t => by rw [norm_neg]; exact hD (-t), rfl⟩
  have hfk : ∫ t, ⟪f t, k (-t)⟫ = 0 := by
    simp only [hf, inner_neg_left, integral_neg, neg_eq_zero]
    rw [← hgk]
    exact integral_neg_eq_self (fun t => ⟪(g t : Completion (PairFields e)), k t⟫) volume
  obtain ⟨x, hx⟩ := mem_pathRightHandSides.1 (mem_reversed_rightHandSides_of_orthogonal hadj htop
    hone hrev hsum hks hk0 hfk)
  rw [hf] at hx
  obtain ⟨r, w, hr, hwb, hlim, hw⟩ :=
    exists_reversed_strongFields H hflow.1 hB' hκ hp' hm' hgm2 hgp2 hg hL (x := x) hx
  refine ⟨r, w, hr, hwb, hw, fun R G hR hG => ?_⟩
  have hint : ∫ t in -R..R, ‖toCompletion (S := PairFields e) (w t)‖ ≤ c * G := by
    refine integral_norm_le_of_reversed (i := toCompletion (S := PairFields e))
      (A := Cylinder.movingHessian e H.frame) (B' := B') hadj hc hsolve (w := w)
      (g := fun t => (g t : Completion (PairFields e))) hgc (fun t => ?_)
      (by simpa only [toCompletion_apply, Completion.norm_coe] using hlim)
      (fun S hS => by simpa only [Completion.norm_coe] using hG S hS) hR
    refine (hw t).congr_deriv ?_
    rw [toCompletion_apply, hB'.apply_coe]
    simp only [Cylinder.movingHessian, LinearMap.neg_apply, LinearMap.comp_apply,
      toCompletion_apply, neg_neg, ← Completion.coe_neg, ← Completion.coe_add]
    exact congrArg _ (by abel)
  simpa only [toCompletion_apply, Completion.norm_coe] using hint

omit H in
/-- Bounded smooth paths of fields times a smooth family of functions constant outside an interval
stay such paths. -/
theorem isBddFieldPath_scaleFields [ConnectedSpace M] {r : ℝ → C^∞⟮𝓡 3, M; ℝ⟯}
    (hr : IsSmoothFamily fun t x => r t x) (hl : ∀ t ≤ 0, r t = r 0) (hr' : ∀ t, 1 ≤ t → r t = r 1)
    {g : ℝ → PairFields e} (hg : IsBddFieldPath (trivialScale e) g) :
    IsBddFieldPath (trivialScale e) fun t => scaleFields e (r t) (g t) := by
  have hZ : IsSmoothFamily fun t x => pairMultiplier (r t x,
      fun a b : Fin 3 => if a = b then r t x else 0) :=
    isSmoothFamily_pairMultiplier hr fun a b => by
      by_cases h : a = b
      · simp only [h, if_true]; exact hr
      · simp only [h, if_false]; exact contMDiff_const
  obtain ⟨B, hB⟩ := exists_isZeroOrderPath_mulField (e := e) isConnection_trivial hZ (R := 1)
    (fun t ht => by rw [hl t (by linarith), hl (-1) (by norm_num)])
    fun t ht => by rw [hr' t ht]
  refine (congrArg (IsBddFieldPath _) (funext fun t => ?_)).mp
    (hB.isBddFieldPath isConnection_trivial hg)
  refine toPair_injective (Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_))
  · show (pairMultiplier _ (g t x) : PairValue) 0 = _
    simp [coe_pairMultiplier, toPair_scaleFields]
    rfl
  · show (pairMultiplier _ (g t x) : PairValue) a.succ = _
    simp [coe_pairMultiplier, toPair_scaleFields]
    rfl

/-- Times the root of the density bounded smooth paths of fields stay such paths. -/
theorem isBddFieldPath_rootWeight [ConnectedSpace M] {g : ℝ → PairFields e}
    (hg : IsBddFieldPath (trivialScale e) g) :
    IsBddFieldPath (trivialScale e) fun t => scaleFields e (rootWeight H t) (g t) :=
  isBddFieldPath_scaleFields (isSmoothFamily_rootDensity (e := e) H.frame H.smooth_frame)
    (fun t ht => by ext x; simp [rootWeight, H.frame_left t ht, H.frame_left 0 le_rfl])
    (fun t ht => by ext x; simp [rootWeight, H.frame_right t ht, H.frame_right 1 le_rfl]) hg

/-- Over the root of the density bounded smooth paths of fields stay such paths. -/
theorem isBddFieldPath_invRootWeight [ConnectedSpace M] {g : ℝ → PairFields e}
    (hg : IsBddFieldPath (trivialScale e) g) :
    IsBddFieldPath (trivialScale e) fun t => scaleFields e (invRootWeight H t) (g t) :=
  isBddFieldPath_scaleFields
    ((isSmoothFamily_rootDensity (e := e) H.frame H.smooth_frame).inv₀
      fun p => (rootDensity_pos e (H.frame p.1) p.2).ne')
    (fun t ht => by ext x; simp [invRootWeight, H.frame_left t ht, H.frame_left 0 le_rfl])
    (fun t ht => by ext x; simp [invRootWeight, H.frame_right t ht, H.frame_right 1 le_rfl]) hg

omit [T2Space M] in
/-- A field over the root of the density against a field times it. -/
theorem inner_invRootWeight_rootWeight (t : ℝ) (u v : PairFields e) :
    ⟪scaleFields e (invRootWeight H t) u, scaleFields e (rootWeight H t) v⟫ = ⟪u, v⟫ := by
  rw [inner_scaleFields]
  refine congrArg _ (toPair_injective (Prod.ext (funext fun x => ?_)
    (funext fun a => funext fun x => ?_))) <;>
  · simp only [toPair_scaleFields]
    show (rootDensity e (H.frame t) x)⁻¹ • rootDensity e (H.frame t) x • _ = _
    rw [smul_smul, inv_mul_cancel₀ (rootDensity_pos e (H.frame t) x).ne', one_smul]

omit [T2Space M] in
/-- An adjoint solution against a form times the root is the form of its pair against it. -/
theorem inner_rootWeight_formFields (t : ℝ) (w : PairFields e) (x : formFields e) :
    ⟪w, scaleFields e (rootWeight H t) x.1⟫ = ⟪formProj (adjointField H t w), x⟫ := by
  rw [formProj_adjointField, show scaleFields e (rootWeight H t) x.1 =
    ((scaleForms e (rootWeight H t) x : formFields e) : PairFields e) from rfl, ← inner_formProj,
    Submodule.coe_inner, Submodule.coe_inner, coe_scaleForms, coe_scaleForms, inner_scaleFields]

omit [T2Space M] in
/-- An adjoint solution against a function times the root is the function of its pair, times the
density, against it. -/
theorem inner_rootWeight_functionFields (t : ℝ) (w : PairFields e) (ψ : functionFields e) :
    ⟪w, scaleFields e (rootWeight H t) ψ.1⟫ =
      ⟪scaleFunctions e (density hD t) (funProj (adjointField H t w)), ψ⟫ := by
  rw [funProj_adjointField, show scaleFields e (rootWeight H t) ψ.1 =
    ((scaleFunctions e (rootWeight H t) ψ : functionFields e) : PairFields e) from rfl,
    ← inner_funProj, Submodule.coe_inner, Submodule.coe_inner]
  refine (inner_scaleFields (rootWeight H t) _ _).symm.trans ?_
  refine congrArg (fun y => ⟪y, (ψ : PairFields e)⟫) ?_
  show scaleFields e (rootWeight H t) (funProj w).1 =
    scaleFields e (density hD t) (scaleFields e (invRootWeight H t) (funProj w).1)
  refine toPair_injective (Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)) <;>
  · simp only [toPair_scaleFields]
    show rootDensity e (H.frame t) x • _ = density hD t x • (rootDensity e (H.frame t) x)⁻¹ • _
    rw [smul_smul, density_eq_rootDensity_mul H hD, mul_assoc,
      mul_inv_cancel₀ (rootDensity_pos e (H.frame t) x).ne', mul_one]

omit [T2Space M] in
/-- The norm of a form over the root of the density. -/
theorem norm_invRootWeight_le {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t x, |invRootWeight H t x| ≤ C) (t : ℝ)
    (u : formFields e) : ‖scaleFields e (invRootWeight H t) u.1‖ ≤ C * ‖u‖ :=
  norm_scaleFields_le _ hC (hb t) u.1

/-- A bounded smooth path of forms is continuous, with it its norm. -/
theorem continuous_norm_of_isBddFieldPath {p : ℝ → formFields e}
    (hp : IsBddFieldPath (trivialScale e) fun t => (p t : PairFields e)) :
    Continuous fun t => ‖p t‖ := by
  have h := (hp 0 0).continuous.norm
  simpa only [SolvableOperator.embed_zero, Completion.norm_coe, Submodule.coe_norm] using h

/-- **The coefficient of the test path**, with the integral of the forcing it leaves. -/
theorem exists_coefficient_forcing [ConnectedSpace M] {c N Cr : ℝ} (hc : 0 ≤ c) (hCr : 0 ≤ Cr)
    (hb : ∀ t x, |invRootWeight H t x| ≤ Cr) {k : ℝ →ᵇ Completion (PairFields e)}
    (hk : ‖k‖ ≤ c) {h : ℝ → formFields e}
    (hh : IsBddFieldPath (trivialScale e) fun t => (h t : PairFields e)) {L : ℝ}
    (hL : ∀ t, L ≤ |t| → h t = 0) (hhN : ∀ S, 0 ≤ S → ∫ t in -S..S, ‖h t‖ ≤ N)
    (hpair : |(∫ t, ⟪((scaleFields e (invRootWeight H t) (h t : PairFields e) : PairFields e) :
      Completion (PairFields e)), k t⟫) - 1| ≤ 1 / 2)
    {ρ : ℝ → ℝ} (b : formFields e) {l r : ℝ} (hlr : l ≤ r) (hρ : ContDiff ℝ ∞ ρ)
    (hρs : ∀ t, t ∉ Icc l r → ρ t = 0) :
    ∃ (m : ℝ) (g : ℝ → PairFields e) (L' : ℝ),
      (∀ t, g t = scaleFields e (invRootWeight H t) (m • h t - ρ t • b : formFields e).1) ∧
      IsBddFieldPath (trivialScale e) g ∧ (∀ t, L' ≤ |t| → g t = 0) ∧
      ∫ t, ⟪(g t : Completion (PairFields e)), k t⟫ = 0 ∧
      ∀ S, 0 ≤ S → ∫ t in -S..S, ‖g t‖ ≤ Cr * ((2 * c * Cr * N + 1) * ∫ t in l..r, ‖ρ t • b‖) := by
  have hρc : HasCompactSupport ρ := HasCompactSupport.intro (isCompact_Icc (a := l) (b := r)) hρs
  have hbp : IsBddFieldPath (trivialScale e) fun t => ((ρ t • b : formFields e) : PairFields e) :=
    fun n j => by
      simpa using (isBddSmooth_of_hasCompactSupport hρ hρc j).map
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (SolvableOperator.embed (trivialScale e) n b.1))
  have hcont : ∀ {p : ℝ → PairFields e}, IsBddFieldPath (trivialScale e) p →
      Continuous fun t => (p t : Completion (PairFields e)) := fun hp => by
    simpa only [SolvableOperator.embed_zero] using (hp 0 0).continuous
  have hgi : Integrable fun t => ((scaleFields e (invRootWeight H t) (ρ t • b : formFields e).1 :
      PairFields e) : Completion (PairFields e)) :=
    (hcont (isBddFieldPath_invRootWeight H hbp)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := l) (b := r)) fun t ht => by simp [hρs t ht])
  have hhi : Integrable fun t => ⟪((scaleFields e (invRootWeight H t) (h t).1 : PairFields e) :
      Completion (PairFields e)), k t⟫ :=
    ((hcont (isBddFieldPath_invRootWeight H hh)).inner k.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := -|L|) (b := |L|)) fun t ht => by
        rw [hL t (le_of_lt ((le_abs_self L).trans_lt (lt_of_not_ge fun h => ht (abs_le.1 h))))]
        simp [Completion.coe_zero])
  obtain ⟨m, hm, hmk⟩ := exists_coefficient_orthogonal hk hhi hgi hpair
  set I := ∫ t in l..r, ‖ρ t • b‖ with hI
  have hnb := continuous_norm_of_isBddFieldPath hbp
  have hnh := continuous_norm_of_isBddFieldPath hh
  have hm' : |m| ≤ 2 * c * (Cr * I) := by
    refine hm.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [integral_eq_intervalIntegral_of_forall hlr fun t ht => by simp [hρs t ht], hI,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hlr
      ((hcont (isBddFieldPath_invRootWeight H hbp)).norm.intervalIntegrable _ _)
      ((hnb.const_mul Cr).intervalIntegrable _ _) fun t _ => ?_
    rw [Completion.norm_coe]
    exact norm_invRootWeight_le H hCr hb t _
  have hmh : IsBddFieldPath (trivialScale e) fun t =>
      ((m • h t - ρ t • b : formFields e) : PairFields e) :=
    fun n j => by
      refine (congrArg (IsBddSmooth j) (funext fun t => ?_)).mp
        (((hh n j).map (m • ContinuousLinearMap.id ℝ _)).sub (hbp n j))
      simp only [Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul]
      rfl
  have hg := isBddFieldPath_invRootWeight H hmh
  refine ⟨m, _, max L (|l| + |r| + 1), fun t => rfl, hg, fun t ht => ?_, ?_, fun S hS => ?_⟩
  · have hρ0 : ρ t = 0 := hρs t fun hm => by
      have := abs_le.2 (show -(|l| + |r|) ≤ t ∧ t ≤ |l| + |r| from
        ⟨by linarith [hm.1, neg_abs_le l, abs_nonneg r],
          by linarith [hm.2, le_abs_self r, abs_nonneg l]⟩)
      linarith [le_of_max_le_right ht]
    simp [hρ0, hL t (le_of_max_le_left ht)]
  · refine (integral_congr_ae (ae_of_all _ fun t => ?_)).trans hmk
    simp only [Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, Completion.coe_sub,
      Completion.coe_smul]
  have hbS : ∫ t in -S..S, ‖ρ t • b‖ ≤ I := by
    rw [hI, ← integral_eq_intervalIntegral_of_forall hlr fun t ht => by simp [hρs t ht],
      intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral (hnb.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := l) (b := r)) fun t ht => by simp [hρs t ht]))
      (ae_of_all _ fun t => norm_nonneg _)
  have hgc := (hcont hg).norm
  simp only [Completion.norm_coe] at hgc
  refine (intervalIntegral.integral_mono_on (by linarith) (hgc.intervalIntegrable _ _)
    ((((hnh.const_mul |m|).add hnb).const_mul Cr).intervalIntegrable _ _)
    fun t _ => (norm_invRootWeight_le H hCr hb t _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans_eq (by simp only [Pi.add_apply, norm_smul, Real.norm_eq_abs]))
          hCr)).trans ?_
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((hnh.const_mul |m|).intervalIntegrable _ _) (hnb.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hlr fun t _ => norm_nonneg _
  have := mul_le_mul hm' (hhN S hS)
    (intervalIntegral.integral_nonneg (by linarith) fun t _ => norm_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_left (by linarith) hCr

/-- The pair of an adjoint solution with the forcing `f` over the root of the density solves the
adjoint equation with gauge fixing with forcing `f`. -/
theorem adjointField_rows [ConnectedSpace M] {Z : ℝ → Form M} (hZ : ∀ t, IsConnection (Z t))
    {w g : ℝ → PairFields e} {f : ℝ → formFields e}
    (hg : ∀ t, g t = scaleFields e (invRootWeight H t) (f t).1)
    (hw : ∀ t, HasDerivAt (fun s => (w s : Completion (PairFields e)))
      ((g t + (transposeTerm H t (hZ t) (w t) - frameHessian e (H.frame t) (w t)) : PairFields e) :
        Completion (PairFields e)) t)
    {u : PairPath M} (hu : IsBddPairPath e u) (hfp : ∀ t, hu.fieldPath t = adjointField H t (w t)) :
    (∀ t ψ, ⟪formProj (hu.fieldPath t), frameGauge (H.frame t) (hZ t) ψ⟫ =
      -⟪scaleFunctions e (density hD t) (funProj (hu.timeDeriv.fieldPath t)), ψ⟫) ∧
    ∀ t x, ⟪formProj (hu.timeDeriv.fieldPath t) + scaleForms e (density hD t)
          (frameGauge (H.frame t) (hZ t) (funProj (hu.fieldPath t))) - f t, x⟫ +
      ⟪formProj (hu.fieldPath t), movingHessian hD.smooth hD.slope t (hZ t) x⟫ = 0 := by
  refine ⟨fun t ψ => ?_, fun t x => ?_⟩
  · have h1 := hasDerivAt_inner_rootWeight H hZ hw ψ.1 t
    have h2 := (hasDerivAt_scaleFunctions_density hD hu t).inner ℝ (hasDerivAt_const t ψ)
    rw [hg, inner_invRootWeight_rootWeight, inner_form_function,
      inner_operatorEnd_functionFields H hD t (hZ t)] at h1
    simp only [inner_rootWeight_functionFields H hD, ← hfp] at h1
    have := h2.unique h1
    rw [inner_zero_right, zero_add, inner_add_left,
      ← formProj_adjointField, ← funProj_adjointField, ← hfp] at this
    linarith
  · have h1 := hasDerivAt_inner_rootWeight H hZ hw x.1 t
    have h2 := (hasDerivAt_formProj_fieldPath hu t).inner ℝ (hasDerivAt_const t x)
    rw [hg, inner_invRootWeight_rootWeight, ← Submodule.coe_inner,
      inner_operatorEnd_formFields H hD t (hZ t)] at h1
    simp only [inner_rootWeight_formFields H, ← hfp] at h1
    have := h2.unique h1
    rw [inner_zero_right, zero_add,
      ← formProj_adjointField, ← funProj_adjointField, ← hfp] at this
    rw [inner_sub_left, inner_add_left]
    linarith

/-- **The adjoint pairs.**  Along a solution whose moving equation bordered by one function is
bounded below by `c` and solvable, a test path of integral at most `N` which pairs with the line of
solutions to nearly one has adjoint pairs with a bound that depends on `c` and `N` only. -/
theorem exists_adjointPairs_of_bordered [ConnectedSpace M]
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {c N : ℝ} (hc : 0 ≤ c) (hN : 0 ≤ N) :
    ∃ c' ≥ 0, ∀ {α β : Form M} {Z : ℝ → Form M} (hflow : H.IsFlowLine α β Z)
      (hα : IsConnection α) (hβ : IsConnection β), Function.Injective (hessianEnd P π hα) →
      Function.Injective (hessianEnd P' π' hβ) →
      ∀ {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))},
      (∀ t (u : PairFields e), B t (u : Completion (PairFields e)) =
        (homotopyTerm H t (hflow.1 t) u : Completion (PairFields e))) →
      ∀ q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ,
      (∀ f v : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B f v →
          ‖v‖ ≤ c * (‖f‖ + |q v|)) →
      (∀ (f : ℝ →ᵇ Completion (PairFields e)) (y : ℝ), ∃ v : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B f v ∧ q v = y) →
      ∀ h : ℝ → formFields e, IsBddFieldPath (trivialScale e) (fun t => (h t : PairFields e)) →
      ∀ L, (∀ t, L ≤ |t| → h t = 0) → (∀ S, 0 ≤ S → ∫ t in -S..S, ‖h t‖ ≤ N) →
      (∀ k : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B 0 k → q k = 1 →
          |(∫ t, ⟪((scaleFields e (invRootWeight H t) (h t : PairFields e) : PairFields e) :
            Completion (PairFields e)), k t⟫) - 1| ≤ 1 / 2) →
      HasTestAdjoint hD hflow.1 h c' := by
  obtain ⟨Cr, hCr1, hCr⟩ := exists_rootWeight_bound H
  have hCr0 : 0 ≤ Cr := zero_le_one.trans hCr1
  refine ⟨Cr * c * Cr * (2 * c * Cr * N + 1), by positivity, fun {α β Z} hflow hα hβ hαi hβi {B}
    hB q hlow hex h hh L hL hhN hpair ρ b l r hlr hρ hρs => ?_⟩
  obtain ⟨k, hk, hk1, hkc, hgen⟩ :=
    exists_adjointSolution_of_orthogonal H hM hflow hα hβ hαi hβi hB q hc hlow hex
  obtain ⟨m, g, L', hgd, hg, hgL, hgk, hgN⟩ := exists_coefficient_forcing H hc hCr0
    (fun t x => (hCr t x).2) hkc hh hL hhN (hpair k hk hk1) b hlr hρ hρs
  obtain ⟨rate, w, hrate, hwb, hwd, hint⟩ := hgen g hg L' hgL hgk
  obtain ⟨u, hu, hfp, hu0, hud⟩ :=
    exists_decayingPairPath hrate (isBddFieldPath_adjointField H hwb)
  obtain ⟨hrow1, hrow2⟩ := adjointField_rows H hD hflow.1 hgd hwd hu hfp
  refine ⟨u, hu, m, hu0, hud, hrow1, fun t x => ?_, fun R hR => ?_⟩
  · have := hrow2 t x
    simp only [inner_sub_left, inner_add_left] at this ⊢
    linarith
  have hwc := (continuous_iff_continuousAt.2 fun t => (hwd t).continuousAt).norm
  simp only [Completion.norm_coe] at hwc
  have hvc := (continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_formProj_fieldPath hu t).continuousAt).norm
  refine (intervalIntegral.integral_mono_on (by linarith) (hvc.intervalIntegrable _ _)
    ((hwc.const_mul Cr).intervalIntegrable _ _) fun t _ => ?_).trans ?_
  · rw [hfp, formProj_adjointField]
    exact (norm_scaleFields_le _ hCr0 (fun x => (hCr t x).1) _).trans
      (mul_le_mul_of_nonneg_left (norm_formProj_le _) hCr0)
  · rw [intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hint R _ hR hgN) hCr0).trans_eq (by ring)

end FarTopology.InstantonClosed

end
