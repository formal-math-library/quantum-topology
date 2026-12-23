/-
Decaying solutions of the adjoint of a moving operator give the two adjoint rows.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingSections
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearGluedAdjoint

/-!
# The adjoint rows of moving data

Let frames with slice data have a moving operator with term `K` for the linearisation along a path
of connections.  Testing the operator on paths of pairs constant in time shows that a decaying path
of fields which solves the adjoint equation against `K` gives, with its function divided by the
root of the density and its form multiplied by it, the two rows of the adjoint equation with gauge
fixing.

* `FarTopology.InstantonClosed.inner_deriv_of_isWeakPath_reversed`: the adjoint equation of a
  solution of the reversed equation.
* `FarTopology.InstantonClosed.adjointRows_of_movingOperator`: the two rows.
* `FarTopology.InstantonClosed.exists_adjointRows_of_movingOperator`: the path with these rows.
-/

open Set Module MeasureTheory Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {F : ℝ → OrientedFrame o}

/-- The root of the density of a frame, as a smooth function. -/
def frameRoot (e f : OrientedFrame o) : C^∞⟮𝓡 3, M; ℝ⟯ :=
  ⟨rootDensity e f, contMDiff_rootDensity e f⟩

/-- The reciprocal of the root, as a smooth function. -/
def frameRootInv (e f : OrientedFrame o) : C^∞⟮𝓡 3, M; ℝ⟯ :=
  ⟨fun x => (rootDensity e f x)⁻¹,
    (contMDiff_rootDensity e f).inv₀ fun x => (rootDensity_pos e f x).ne'⟩

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The values of the root. -/
theorem frameRoot_apply (e f : OrientedFrame o) (x : M) :
    frameRoot e f x = rootDensity e f x := rfl

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The values of the reciprocal. -/
theorem frameRootInv_apply (e f : OrientedFrame o) (x : M) :
    frameRootInv e f x = (rootDensity e f x)⁻¹ := rfl

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The extended Hessian of a function is its covariant derivative. -/
theorem extendedHessian_function_eq (f : OrientedFrame o) (X : Form M) (ψ : M → ℍ[ℝ]) :
    extendedHessian f X (ψ, 0) = (0, covDeriv f X ψ) := by
  simp [extendedHessian, (covariant_zero f X).2.1, (covariant_zero f X).2.2]

/-- **The adjoint equation of a solution of the reversed equation** with the adjoint of a term of
order zero. -/
theorem inner_deriv_of_isWeakPath_reversed {K : ℝ → End ℝ (PairFields e)}
    {B B' : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hB : ∀ t (v : PairFields e), B t (v : Completion (PairFields e)) =
      (K t v : Completion (PairFields e)))
    (hadj : ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) {c : smoothPaths M}
    (hc : IsBddPairPath e (c : PairPath M)) {g : ℝ → PairFields e}
    (hx : IsWeakPath toCompletion (fun t => Cylinder.movingHessian e F (-t)) B'
      (fun t => (g t : Completion (PairFields e)))
      fun t => (smoothField e c (-t) : Completion (PairFields e))) (t : ℝ) (φ : PairFields e) :
    ⟪hc.timeDeriv.fieldPath t, φ⟫ + ⟪g (-t), φ⟫ +
      ⟪hc.fieldPath t, frameHessian e (F t) φ - K t φ⟫ = 0 := by
  have hcf : ∀ t, hc.fieldPath t = smoothField e c t := fun t => toPair_injective (by
    rw [hc.toPair_fieldPath, toPair_smoothField])
  have h1 : HasDerivAt (fun s => ⟪hc.fieldPath (-s), φ⟫)
      ⟪-hc.timeDeriv.fieldPath t, φ⟫ (-t) := by
    have h := hasDerivAt_fields hc t
    rw [← neg_neg t] at h
    simpa [Function.comp_def] using (h.scomp (-t) (hasDerivAt_neg _)).inner ℝ
      (hasDerivAt_const (-t) φ)
  have h2 := hx φ (-t)
  simp only [toCompletion_apply, neg_neg, ← hcf, Cylinder.movingHessian, LinearMap.neg_apply,
    LinearMap.comp_apply, inner_neg_right, hadj, hB, Completion.inner_coe] at h2
  have h3 := h1.unique h2
  simp only [inner_neg_left, inner_sub_right] at h3 ⊢
  linarith

variable (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  {G : ℝ → Form M → Form M} {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
  {K : ℝ → End ℝ (PairFields e)} (hop : IsMovingOperator e F K (pathLinearization e F G A))
  {c : smoothPaths M} (hc : IsBddPairPath e (c : PairPath M)) {g : ℝ → PairFields e}
  (heq : ∀ t φ, ⟪hc.timeDeriv.fieldPath t, φ⟫ + ⟪g t, φ⟫ +
    ⟪hc.fieldPath t, frameHessian e (F t) φ - K t φ⟫ = 0)

include hF hop heq in
/-- **The derivative of the pairing with a field times the root**: the forcing and the linearised
operator on the field. -/
theorem hasDerivAt_inner_frameRoot (v : PairFields e) (t : ℝ)
    (hv : IsSmoothPair (pathOperatorAt e F G t (A t) (toPair v))) :
    HasDerivAt (fun s => ⟪hc.fieldPath s, scaleFields e (frameRoot e (F s)) v⟫)
      (-⟪g t, scaleFields e (frameRoot e (F t)) v⟫ -
        ⟪hc.fieldPath t, frameFields e (F t) (ofPair (F t) _ hv)⟫) t := by
  obtain ⟨hv0, hvr, hv1⟩ := isSmoothPair_toPair v
  set u : smoothPaths M := ⟨fun _ => toPair v, ⟨⟨hv0.comp contMDiff_snd,
    fun a => (hv1 a).1.comp contMDiff_snd⟩, fun _ x => ⟨hvr x, fun a => (hv1 a).2 x⟩⟩⟩
  have hu : ∀ s, scaleFields e (frameRoot e (F s)) v = pathPairFields e F u s := fun s =>
    FrameFields.ext' (funext fun x => by
      rw [scaleFields_apply, pathPairFields_apply,
        show smoothField e u s = v from toPair_injective (toPair_smoothField u s)]
      rfl)
  obtain ⟨z, hz, hd⟩ := hop u t
  have hz' : z = -ofPair (F t) _ hv := toPair_injective (by
    rw [← hz, map_neg, toPair_ofPair]
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      simp [pathLinearization, timeDeriv, u])
  have hcont : Continuous fun s => (pathPairFields e F u s : Completion (PairFields e)) := by
    refine (Completion.continuous_coe _).comp (continuous_fields ?_ fun a => ?_)
    · simp only [← hu, toPair_scaleFields]
      exact (isSmoothFamily_rootDensity (e := e) F hF).continuous.smul
        (hv0.continuous.comp continuous_snd)
    · simp only [← hu, toPair_scaleFields]
      exact (isSmoothFamily_rootDensity (e := e) F hF).continuous.smul
        ((hv1 a).1.continuous.comp continuous_snd)
  set Q : PairFields e →L[ℝ] Completion (PairFields e) :=
    (Completion.toComplₗᵢ : PairFields e →ₗᵢ[ℝ] _).toContinuousLinearMap
  have hQ : ∀ x, Q x = (x : Completion (PairFields e)) := fun _ => rfl
  have h := hasDerivAt_inner_test (H := Completion (PairFields e)) Q
    (v := fun s => (pathPairFields e F u s : Completion (PairFields e)))
    (q := fun s => hc.fieldPath s) hcont.continuousAt
    (by simpa only [hQ, Completion.inner_coe] using hd (hc.fieldPath t)) (hasDerivAt_fields hc t)
  simp only [hQ, Completion.inner_coe] at h
  refine (h.congr_of_eventuallyEq
    (.of_forall fun s => by rw [hu, real_inner_comm])).congr_deriv ?_
  have he := heq t (pathPairFields e F u t)
  rw [hz', map_neg, inner_add_left, inner_neg_left,
    real_inner_comm (hc.timeDeriv.fieldPath t) (pathPairFields e F u t), hu,
    real_inner_comm (hc.fieldPath t) (frameFields e (F t) _),
    real_inner_comm (hc.fieldPath t) (frameHessian e (F t) _ - K t _)]
  linarith

omit [T2Space M] in
/-- The root squared is the density. -/
theorem frameRoot_mul_self {K₂ : ℝ} (hD : IsSliceData e F G K₂) (t : ℝ) (x : M) :
    rootDensity e (F t) x * rootDensity e (F t) x = density hD t x := by
  rw [rootDensity_eq_sqrt, abs_of_pos (det_transition_pos e (F t) x)]
  exact Real.mul_self_sqrt (inv_pos.2 (det_transition_pos e (F t) x)).le

/-- The gauge action is adjoint to the divergence for the volume of the moving frame. -/
theorem inner_density_frameGauge_eq {K₂ : ℝ} (hD : IsSliceData e F G K₂) (t : ℝ)
    {X : Form M} (hX : IsConnection X) (φ : functionFields e) (x : formFields e) :
    ⟪scaleForms e (density hD t) (frameGauge (F t) hX φ), x⟫ =
      ∫ y, density hD t y * ⟪(toPair φ.1).1 y, (extendedHessian (F t) X (toPair x.1)).1 y⟫
        ∂Manifold.frameVolume e.toFun := by
  have h := isSymmetric_extendedHessianEnd (e := F t) hX
    (ofPair _ _ (isSmoothPair_toPair φ.1)) (ofPair _ _ (isSmoothPair_toPair x.1))
  simp only [inner_eq_integral_pairInner, toPair_extendedHessianEnd, toPair_ofPair,
    Manifold.integral_frameVolume_eq_integral_frameRatio_smul e.isFrame (F t).isFrame] at h
  rw [Submodule.coe_inner, coe_scaleForms, inner_eq_integral_pairInner, toPair_scaleFields]
  rw [show toPair φ.1 = ((toPair φ.1).1, (0 : Form M)) from
    Prod.ext rfl (mem_functionFields.1 φ.2), extendedHessian_function_eq] at h
  refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans
    (h.trans (integral_congr_ae (ae_of_all _ fun y => ?_)))
  · simp [pairInner, density, toPair_frameGauge, Finset.mul_sum,
      mem_formFields.1 x.2, mem_formFields.1 (frameGauge (F t) hX φ).2,
      Manifold.frameRatio, ← transition_eq_frameMatrix,
      abs_of_pos (det_transition_pos e (F t) y), real_inner_smul_left]
  · simp [pairInner, density, Manifold.frameRatio,
      ← transition_eq_frameMatrix, abs_of_pos (det_transition_pos e (F t) y)]

variable {u : PairPath M} (hu : IsBddPairPath e u)
  (huc : ∀ t, u t = (fun x => (rootDensity e (F t) x)⁻¹ • ((c : PairPath M) t).1 x,
    fun a x => rootDensity e (F t) x • ((c : PairPath M) t).2 a x))
  {q : ℝ → formFields e}
  (hgq : ∀ t, g t = scaleFields e (frameRootInv e (F t)) (q t).1)

include hF hA hop heq huc hgq in
/-- **The two rows** of the adjoint equation with gauge fixing and forcing `q`. -/
theorem adjointRows_of_movingOperator {K₂ : ℝ} (hD : IsSliceData e F G K₂) :
    (∀ t ψ, ⟪formProj (hu.fieldPath t), frameGauge (F t) (hA t) ψ⟫ =
      -⟪scaleFunctions e (density hD t) (funProj (hu.timeDeriv.fieldPath t)), ψ⟫) ∧
    ∀ t x, ⟪formProj (hu.timeDeriv.fieldPath t) + scaleForms e (density hD t)
          (frameGauge (F t) (hA t) (funProj (hu.fieldPath t))) + q t, x⟫ +
      ⟪formProj (hu.fieldPath t), movingHessian hD.smooth hD.slope t (hA t) x⟫ = 0 := by
  have hint : ∀ a b : PairFields e, Integrable (pairInner (toPair a) (toPair b))
      (Manifold.frameVolume e.toFun) := integrable_pairInner
  have hr : ∀ t y, rootDensity e (F t) y ≠ 0 := fun t y => (rootDensity_pos e (F t) y).ne'
  have hsm := fun t (v : PairFields e) =>
    isSmoothPair_pathOperatorAt hD.smooth hD.slope t (hA t) (isSmoothPair_toPair v)
  have hU : ∀ t, toPair (hu.fieldPath t) =
      (fun y => (rootDensity e (F t) y)⁻¹ • (toPair (hc.fieldPath t)).1 y,
        fun a y => rootDensity e (F t) y • (toPair (hc.fieldPath t)).2 a y) := fun t => by
    rw [hu.toPair_fieldPath, hc.toPair_fieldPath, huc]
  refine ⟨fun t ψ => ?_, fun t x => ?_⟩
  · have h1 := hasDerivAt_inner_frameRoot hF hop hc heq ψ.1 t (hsm t ψ.1)
    have he : ∀ s, ⟪hc.fieldPath s, scaleFields e (frameRoot e (F s)) ψ.1⟫ =
        ⟪scaleFunctions e (density hD s) (funProj (hu.fieldPath s)), ψ⟫ := fun s => by
      rw [Submodule.coe_inner, coe_scaleFunctions, inner_eq_integral_pairInner,
        inner_eq_integral_pairInner]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp [pairInner, toPair_scaleFields, toPair_funProj, hU, frameRoot_apply,
        mem_functionFields.1 ψ.2, real_inner_smul_left, real_inner_smul_right,
        ← frameRoot_mul_self hD]
      field_simp [hr s y]
    have h2 := (hasDerivAt_scaleFunctions_density hD hu t).inner ℝ (hasDerivAt_const t ψ)
    have h3 := (h1.congr_of_eventuallyEq (.of_forall fun s => (he s).symm)).unique h2
    have hz : ⟪g t, scaleFields e (frameRoot e (F t)) ψ.1⟫ = 0 := by
      rw [hgq, inner_eq_integral_pairInner]
      simp [pairInner, toPair_scaleFields, mem_formFields.1 (q t).2, mem_functionFields.1 ψ.2]
    have hI : ⟪hc.fieldPath t, frameFields e (F t) (ofPair (F t) _ (hsm t ψ.1))⟫ =
        ⟪formProj (hu.fieldPath t), frameGauge (F t) (hA t) ψ⟫ -
          ⟪scaleFunctions e (densityRate hD t) (funProj (hu.fieldPath t)), ψ⟫ := by
      rw [Submodule.coe_inner, Submodule.coe_inner, coe_scaleFunctions,
        inner_eq_integral_pairInner, inner_eq_integral_pairInner, inner_eq_integral_pairInner,
        ← integral_sub (hint _ _) (hint _ _)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have hop0 : pathOperatorAt e F G t (A t) ((toPair ψ.1).1, 0) =
          (fun y => (pathVelocity e F t y).trace • (toPair ψ.1).1 y,
            covDeriv (F t) (A t) (toPair ψ.1).1) := by
        simp only [pathOperatorAt, smul_zero, add_zero, deriv_const, extendedHessian_function_eq]
        refine Prod.ext (funext fun y => ?_) (funext fun i => funext fun y => ?_) <;>
          simp [matForm]
      have hψ : toPair ψ.1 = ((toPair ψ.1).1, 0) :=
        Prod.ext rfl (mem_functionFields.1 ψ.2)
      simp [pairInner, toPair_scaleFields, toPair_frameFields, toPair_funProj, toPair_formProj,
        toPair_frameGauge, mem_formFields.1 (frameGauge (F t) (hA t) ψ).2, hU,
        real_inner_smul_left, real_inner_smul_right, mem_functionFields.1 ψ.2,
        show densityRate hD t y = -((pathVelocity e F t y).trace * density hD t y) from rfl,
        ← frameRoot_mul_self hD]
      rw [hψ, hop0]
      simp [real_inner_smul_right]
      field_simp [hr t y]
      ring
    rw [inner_zero_right, zero_add, inner_add_left, hz, hI] at h3
    linarith
  · have h1 := hasDerivAt_inner_frameRoot hF hop hc heq x.1 t (hsm t x.1)
    have he : ∀ s, ⟪hc.fieldPath s, scaleFields e (frameRoot e (F s)) x.1⟫ =
        ⟪formProj (hu.fieldPath s), x⟫ := fun s => by
      rw [Submodule.coe_inner, inner_eq_integral_pairInner, inner_eq_integral_pairInner]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp [pairInner, toPair_scaleFields, toPair_formProj, hU, frameRoot_apply, mem_formFields.1 x.2,
        real_inner_smul_left, real_inner_smul_right]
    have h2 := (hasDerivAt_formProj_fieldPath hu t).inner ℝ (hasDerivAt_const t x)
    have h3 := (h1.congr_of_eventuallyEq (.of_forall fun s => (he s).symm)).unique h2
    have hz : ⟪g t, scaleFields e (frameRoot e (F t)) x.1⟫ = ⟪q t, x⟫ := by
      rw [hgq, Submodule.coe_inner, inner_eq_integral_pairInner, inner_eq_integral_pairInner]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp [pairInner, toPair_scaleFields, frameRoot_apply, frameRootInv_apply, mem_formFields.1 x.2,
        mem_formFields.1 (q t).2, real_inner_smul_left, real_inner_smul_right,
        mul_inv_cancel_left₀ (hr t y)]
    have hI : ⟪hc.fieldPath t, frameFields e (F t) (ofPair (F t) _ (hsm t x.1))⟫ =
        ⟪scaleForms e (density hD t) (frameGauge (F t) (hA t) (funProj (hu.fieldPath t))), x⟫ +
          ⟪formProj (hu.fieldPath t), movingHessian hD.smooth hD.slope t (hA t) x⟫ := by
      have hm : (toPair (movingHessian hD.smooth hD.slope t (hA t) x : PairFields e)).2 =
          (pathOperatorAt e F G t (A t) (toPair x.1)).2 := by
        simp only [movingHessian, LinearMap.comp_apply, Submodule.subtype_apply, toPair_formProj,
          toPair_liftPairMap]
      have h0 : ∀ y, (pathOperatorAt e F G t (A t) (toPair x.1)).1 y =
          (extendedHessian (F t) (A t) (toPair x.1)).1 y := fun y => by
        simp [pathOperatorAt, mem_formFields.1 x.2]
      rw [inner_density_frameGauge_eq hD, Submodule.coe_inner, inner_eq_integral_pairInner,
        inner_eq_integral_pairInner, ← integral_add ?_ (hint _ _)]
      · refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp [pairInner, toPair_frameFields, toPair_funProj, toPair_formProj, hU, hm, h0,
          mem_formFields.1 (movingHessian hD.smooth hD.slope t (hA t) x).2,
          real_inner_smul_left, real_inner_smul_right, ← frameRoot_mul_self hD]
        field_simp [hr t y]
      · have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
        exact ((density hD t).contMDiff.continuous.mul
          ((isSmoothPair_toPair _).1.continuous.inner (isSmoothPair_extendedHessian (e := F t)
            (hA t) (isSmoothPair_toPair x.1)).1.continuous)).integrable_of_hasCompactSupport
              (.of_compactSpace _)
    rw [inner_zero_right, zero_add, hz, hI] at h3
    rw [inner_add_left, inner_add_left]
    linarith

omit hc heq hu huc in
include hF hA hop hgq in
/-- **The path with the rows.**  Along frames that rest early and late a decaying section which
solves the adjoint equation gives a decaying path with the rows, whose fields are the function of
the section over the root and its form times it. -/
theorem exists_adjointRows_of_movingOperator [ConnectedSpace M] {a : ℝ}
    (hFl : ∀ t, t ≤ -a → F t = F (-a)) (hFr : ∀ t, a ≤ t → F t = F a)
    (hcs : (c : PairPath M) ∈ sections e)
    (heq : ∀ t φ, ⟪(isBddPairPath_of_mem_sections hcs).timeDeriv.fieldPath t, φ⟫ + ⟪g t, φ⟫ +
      ⟪(isBddPairPath_of_mem_sections hcs).fieldPath t, frameHessian e (F t) φ - K t φ⟫ = 0)
    {K₂ : ℝ} (hD : IsSliceData e F G K₂) :
    ∃ (u : PairPath M) (hu : IsBddPairPath e u),
      Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
      Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
      (∀ t, u t = (fun x => (rootDensity e (F t) x)⁻¹ • ((c : PairPath M) t).1 x,
        fun a x => rootDensity e (F t) x • ((c : PairPath M) t).2 a x)) ∧
      (∀ t, formProj (hu.fieldPath t) =
        scaleForms e (frameRoot e (F t)) (formProj (smoothField e c t))) ∧
      (∀ t ψ, ⟪formProj (hu.fieldPath t), frameGauge (F t) (hA t) ψ⟫ =
        -⟪scaleFunctions e (density hD t) (funProj (hu.timeDeriv.fieldPath t)), ψ⟫) ∧
      ∀ t x, ⟪formProj (hu.timeDeriv.fieldPath t) + scaleForms e (density hD t)
            (frameGauge (F t) (hA t) (funProj (hu.fieldPath t))) + q t, x⟫ +
        ⟪formProj (hu.fieldPath t), movingHessian hD.smooth hD.slope t (hA t) x⟫ = 0 := by
  obtain ⟨δ, hδ, hb⟩ := mem_sections_iff.1 hcs
  have hr := isSmoothFamily_rootDensity (e := e) F hF
  have hZ : IsSmoothFamily fun t x => pairMultiplier ((rootDensity e (F t) x)⁻¹,
      fun i j : Fin 3 => if i = j then rootDensity e (F t) x else 0) :=
    isSmoothFamily_pairMultiplier (hr.inv₀ fun p => (rootDensity_pos e (F p.1) p.2).ne')
      fun i j => by
        by_cases h : i = j
        · simp only [h, if_true]; exact hr
        · simp only [h, if_false]; exact contMDiff_const
  obtain ⟨B, hB⟩ := exists_isZeroOrderPath_mulField (e := e) isConnection_trivial hZ (R := a)
    (fun t ht => by rw [hFl t ht]) fun t ht => by rw [hFr t ht]
  have hp : IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial)
      fun t => Real.exp (weightExponent (-δ) δ t) • mulField _ (contMDiff_slice hZ t)
        (smoothField e c t) := by
    refine (congrArg (IsBddFieldPath _) (funext fun t => ?_)).mp
      (hB.isBddFieldPath isConnection_trivial (hb.isBddFieldPath_fieldPath isConnection_trivial))
    rw [show hb.fieldPath t = Real.exp (weightExponent (-δ) δ t) • smoothField e c t from
      toPair_injective (by rw [hb.toPair_fieldPath, map_smul, toPair_smoothField]), map_smul]
  obtain ⟨u, hu, hfp, hu0, hud⟩ := exists_decayingPairPath hδ hp
  have huc : ∀ t, u t = (fun x => (rootDensity e (F t) x)⁻¹ • ((c : PairPath M) t).1 x,
      fun a x => rootDensity e (F t) x • ((c : PairPath M) t).2 a x) := fun t => by
    rw [← hu.toPair_fieldPath t, hfp, ← toPair_smoothField (e := e) c t]
    refine Prod.ext (funext fun x => ?_) (funext fun i => funext fun x => ?_)
    · show (pairMultiplier _ (smoothField e c t x) : PairValue) 0 = _
      simp [coe_pairMultiplier]
      rfl
    · show (pairMultiplier _ (smoothField e c t x) : PairValue) i.succ = _
      simp [coe_pairMultiplier]
      rw [← toPair_smoothField (e := e) c t]
      rfl
  refine ⟨u, hu, hu0, hud, huc, fun t => formFields_ext ?_,
    adjointRows_of_movingOperator hF hA hop (isBddPairPath_of_mem_sections hcs) heq hu huc hgq hD⟩
  rw [toPair_formProj, coe_scaleForms, toPair_scaleFields, toPair_formProj, hu.toPair_fieldPath,
    huc, toPair_smoothField]
  rfl

end FarTopology.InstantonClosed

end
