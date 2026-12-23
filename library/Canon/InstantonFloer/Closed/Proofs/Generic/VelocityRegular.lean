/-
Where the derivative of the model map is onto the trajectory is regular.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.RegularOnto
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityTangent

/-!
# Zeros of the model with an onto derivative are regular

Let a point of the model read a trajectory and let the derivative of the map in the unknown be
onto there.  A tangent `(dx, dz)` moves the path by `δy = dx + J G dz`, and the forms of the row
of paths are the weighted derivative in time of the forms `Q` of `δy' - L δy`, while the row of
the early end says that `Q` starts at zero.  For a decaying solution `c` of the adjoint equation
take the rows `exp φ • (χ c)'` and zero: then `Q = χ c`, so `χ |c| ^ 2` is the derivative of
`⟪δy, c⟫`, which vanishes at both ends, and `c = 0`.

## Main results

* `FarTopology.InstantonClosed.isRegular_of_surjective`: the trajectory is regular.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- Functions with equal derivatives which tend to zero at the early end are equal. -/
theorem eq_of_deriv_eq_of_tendsto {f g f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hg : ∀ t, HasDerivAt g (f' t) t) (hf0 : Tendsto f atBot (𝓝 0))
    (hg0 : Tendsto g atBot (𝓝 0)) (t : ℝ) : f t = g t := by
  have hd : ∀ s, HasDerivAt (fun a => f a - g a) 0 s := fun s =>
    ((hf s).sub (hg s)).congr_deriv (sub_self _)
  have h := hf0.sub hg0
  rw [sub_zero] at h
  exact sub_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds.congr fun s =>
    is_const_of_deriv_eq_zero (fun a => (hd a).differentiableAt) (fun a => (hd a).deriv) t s) h)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {q : P.Element} {α α' β' : Form M} {hα : IsConnection α}
  {A : ℝ → Form M}

/-- A field two orders lower at `α`: it tests the order two. -/
def loweredField (hα : IsConnection α) (ψ : PairFields e) : PairFields e :=
  (solvableOperator_extendedHessianEnd hα).shiftEquiv.symm
    ((solvableOperator_extendedHessianEnd hα).shiftEquiv.symm ψ)

/-- The order two is tested by lowered fields. -/
theorem inner_embed_loweredField (u ψ : PairFields e) :
    ⟪(solvableOperator_extendedHessianEnd hα).embed 2 u,
      (loweredField hα ψ : Completion (PairFields e))⟫ = ⟪u, ψ⟫ := by
  rw [SolvableOperator.embed_apply, Completion.inner_coe, SolvableOperator.inner_shiftEquiv_pow,
    pow_two, LinearEquiv.mul_apply, loweredField, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- The extended Hessian commutes with lowering. -/
theorem extendedHessianEnd_loweredField (ψ : PairFields e) :
    extendedHessianEnd hα (loweredField hα ψ) = loweredField hα (extendedHessianEnd hα ψ) := by
  refine ((solvableOperator_extendedHessianEnd hα).shiftEquiv ^ 2).injective ?_
  rw [← SolvableOperator.apply_shiftEquiv_pow]
  simp [pow_two, loweredField]

/-- Lowering commutes with negation. -/
theorem loweredField_neg (ψ : PairFields e) : loweredField hα (-ψ) = -loweredField hα ψ := by
  simp [loweredField]

/-- The projection to the forms passes to lowered fields. -/
theorem inner_formMap_loweredField (X : Completion (PairFields e)) (ψ : PairFields e) :
    ⟪formMap hα X, (loweredField hα ψ : Completion (PairFields e))⟫ =
      ⟪X, (loweredField hα (formPart ψ) : Completion (PairFields e))⟫ := by
  induction X using ((solvableOperator_extendedHessianEnd hα).denseRange_embed 2).induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u =>
    rw [formMap_embed, inner_embed_loweredField, inner_embed_loweredField, isSymmetric_formPart]

variable {r : ℝ} (m : VelocityModel P hα r)

variable [ConnectedSpace M]

namespace VelocityModel

omit [ConnectedSpace M] in
/-- The brackets of the moving gauge fixing vanish on lowered forms. -/
theorem inner_gauge_loweredField (x y : Completion (PairFields e)) {ψ : PairFields e}
    (hψ : formPart ψ = ψ) :
    ⟪m.gauge x y, (loweredField hα ψ : Completion (PairFields e))⟫ = 0 := by
  rw [← hψ, ← inner_formMap_loweredField, m.formMap_gauge, inner_zero_left]

omit [ConnectedSpace M] in
/-- Tested by forms the derivative of the field in the point is the Hessian less `T`. -/
theorem inner_fderiv_field_form {b : Form M} (hb : IsConnection b) {c : Form M}
    (hc : IsConnection c) (hbc : α + b = c) (X : Completion (PairFields e)) {ψ : PairFields e}
    (hψ : formPart ψ = ψ) :
    ⟪fderiv ℝ m.field (q, (solvableOperator_extendedHessianEnd hα).embed 2 (formField e b hb))
        (0, X), (loweredField hα ψ : Completion (PairFields e))⟫ +
      ⟪X, (loweredField hα (extendedHessianEnd hα ψ) : Completion (PairFields e))⟫ =
      ⟪X, (loweredField hα (hessianEnd P q hc ψ) : Completion (PairFields e))⟫ := by
  subst hbc
  induction X using ((solvableOperator_extendedHessianEnd hα).denseRange_embed 2).induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih v =>
    have h := congrArg (fun Z => ⟪Z, (loweredField hα ψ : Completion (PairFields e))⟫)
      (m.fderiv_field_form q b hb v)
    simp only [inner_add_left, inner_embed_loweredField, inner_sub_left,
      m.inner_gauge_loweredField _ _ hψ, add_zero] at h
    rw [h, inner_embed_loweredField, inner_embed_loweredField,
      isSymmetric_extendedHessianEnd hα v ψ,
      (solvableOperator_hessianEnd P q (hα.add hb)).isSymmetric v ψ, sub_add_cancel]

omit [ConnectedSpace M] in
/-- The equation of the Green operator tested by a lowered field. -/
theorem hasDerivAt_inner_green (f : VelocityPaths e) (ψ : PairFields e) (s : ℝ) :
    HasDerivAt (fun a => ⟪m.green f a, (loweredField hα ψ : Completion (PairFields e))⟫)
      (⟪f s, (loweredField hα ψ : Completion (PairFields e))⟫ +
        ⟪m.green f s, (loweredField hα (extendedHessianEnd hα ψ) : Completion (PairFields e))⟫ +
        m.σ * ⟪m.green f s, (loweredField hα ψ : Completion (PairFields e))⟫) s := by
  refine (m.isEndOperator.isWeak f (loweredField hα ψ) s).congr_deriv ?_
  simp only [toCompletion_apply, LinearMap.neg_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq, zero_apply,
    inner_zero_left, sub_zero, extendedHessianEnd_loweredField, Completion.coe_add,
    Completion.coe_smul, inner_neg_right, inner_add_right, real_inner_smul_right]
  ring

omit [ConnectedSpace M] in
/-- The row of paths of the derivative in the unknown, tested by lowered forms. -/
theorem inner_fderiv_map_fst (q : P.Element) (x : Completion (PairFields e)) (z : VelocityPaths e)
    (dx : Completion (PairFields e)) (dz : VelocityPaths e) {ψ : PairFields e}
    (hψ : formPart ψ = ψ) (s : ℝ) :
    ⟪(fderiv ℝ m.map (q, (x, z)) ((0 : P.Element), (dx, dz))).1 s,
        (loweredField hα ψ : Completion (PairFields e))⟫ =
      ⟪dz s, (loweredField hα ψ : Completion (PairFields e))⟫ +
        (m.σ - r * Real.tanh s) *
          ⟪m.green dz s, (loweredField hα ψ : Completion (PairFields e))⟫ -
        ⟪fderiv ℝ (fderiv ℝ m.field) (q, x + m.primitive (m.green z) s)
            (0, dx + m.primitive (m.green dz) s) (0, m.green z s),
          (loweredField hα ψ : Completion (PairFields e))⟫ -
        ⟪fderiv ℝ m.field (q, x + m.primitive (m.green z) s) (0, m.green dz s),
          (loweredField hα ψ : Completion (PairFields e))⟫ := by
  rw [m.fderiv_map_fst]
  simp only [velocityShift_apply, inner_sub_left, inner_add_left, real_inner_smul_left,
    m.inner_gauge_loweredField _ _ hψ, inner_formMap_loweredField, hψ]
  ring

omit [ConnectedSpace M] in
/-- The row of the early end of the derivative in the unknown, tested by lowered forms. -/
theorem inner_fderiv_map_snd (q : P.Element) (x : Completion (PairFields e)) (z : VelocityPaths e)
    (dx : Completion (PairFields e)) (dz : VelocityPaths e) {ψ : PairFields e}
    (hψ : formPart ψ = ψ) :
    ⟪(fderiv ℝ m.map (q, (x, z)) ((0 : P.Element), (dx, dz))).2,
        ((solvableOperator_extendedHessianEnd hα).shiftEquiv (loweredField hα ψ) :
          Completion (PairFields e))⟫ =
      ⟪fderiv ℝ m.field (q, x) (0, dx), (loweredField hα ψ : Completion (PairFields e))⟫ +
        ⟪dx, (loweredField hα (extendedHessianEnd hα ψ) : Completion (PairFields e))⟫ := by
  rw [m.fderiv_map_snd, inner_add_left, inner_inclusion_shiftEquiv]
  simp only [inner_add_left, inner_sub_left,
    real_inner_smul_left, inner_formMap_loweredField, hψ, SolvableOperator.shiftEquiv_apply,
    extendedHessianEnd_loweredField, Completion.coe_sub, Completion.coe_smul, inner_sub_right,
    real_inner_smul_right]
  ring

omit [ConnectedSpace M] in
/-- The forms of `δy' - DN δy - T δy` move by the prescribed forms. -/
theorem hasDerivAt_inner_tangent (q : P.Element) (x : Completion (PairFields e))
    (z : VelocityPaths e) (dx : Completion (PairFields e)) (dz : VelocityPaths e)
    {f : VelocityPaths e}
    (hd : fderiv ℝ m.map (q, (x, z)) ((0 : P.Element), (dx, dz)) = (f, 0))
    {u' : ℝ → PairFields e}
    (hf : ∀ t, f t = Real.exp (weightLog r t) •
      (solvableOperator_extendedHessianEnd hα).embed 2 (u' t))
    {ψ : PairFields e} (hψ : formPart ψ = ψ) (s : ℝ) :
    HasDerivAt (fun a => Real.exp (-weightLog r a) *
        ⟪m.green dz a, (loweredField hα ψ : Completion (PairFields e))⟫ -
      (⟪fderiv ℝ m.field (q, x + m.primitive (m.green z) a)
          ((0 : P.Element), dx + m.primitive (m.green dz) a),
          (loweredField hα ψ : Completion (PairFields e))⟫ +
        ⟪dx + m.primitive (m.green dz) a,
          (loweredField hα (extendedHessianEnd hα ψ) : Completion (PairFields e))⟫))
      ⟪u' s, ψ⟫ s := by
  have hy := (m.hasDerivAt_primitive (m.green z) s).const_add x
  have hδ := (m.hasDerivAt_primitive (m.green dz) s).const_add dx
  refine (((hasDerivAt_weightLog r s).neg.exp.fun_mul (m.hasDerivAt_inner_green dz ψ s)).sub
    (((hasDerivAt_fderiv_apply m.contDiff_field q 0 hy hδ).inner ℝ
      (hasDerivAt_const s (loweredField hα ψ : Completion (PairFields e)))).add
        (hδ.inner ℝ (hasDerivAt_const s
          (loweredField hα (extendedHessianEnd hα ψ) : Completion (PairFields e)))))).congr_deriv ?_
  have hrow := ((m.inner_fderiv_map_fst q x z dx dz hψ s).symm.trans
    (congrArg (fun p : VelocityPaths e × Completion (PairFields e) =>
      ⟪p.1 s, (loweredField hα ψ : Completion (PairFields e))⟫) hd)).trans
    (show ⟪f s, (loweredField hα ψ : Completion (PairFields e))⟫ =
      Real.exp (weightLog r s) * ⟪u' s, ψ⟫ by
      rw [hf s, real_inner_smul_left, inner_embed_loweredField])
  have hsm : ∀ (a : ℝ) (X : Completion (PairFields e)),
      ((0 : P.Element), a • X) = a • ((0 : P.Element), X) := fun a X => by
    rw [Prod.smul_mk, smul_zero]
  have hexp : Real.exp (-weightLog r s) * Real.exp (weightLog r s) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  simp only [inner_zero_right, zero_add, inner_add_left, hsm, map_smul, real_inner_smul_left,
    Pi.neg_apply]
  linear_combination Real.exp (-weightLog r s) * hrow + ⟪u' s, ψ⟫ * hexp

omit [ConnectedSpace M] in
/-- **The forms of the derivative in time of a tangent.**  If the derivative of the map in the
unknown takes a tangent to the rows `exp φ • u'` and zero, `u` a path of forms which vanishes
early, then the forms of `δy' - DN δy - T δy` are `u`. -/
theorem inner_tangent_eq (hr : 0 < r) (q : P.Element) (x : Completion (PairFields e))
    (z : VelocityPaths e) (dx : Completion (PairFields e)) (dz : VelocityPaths e)
    {f : VelocityPaths e}
    (hd : fderiv ℝ m.map (q, (x, z)) ((0 : P.Element), (dx, dz)) = (f, 0))
    {u u' : ℝ → PairFields e} {t₀ : ℝ} (hu₀ : ∀ t ≤ t₀, u t = 0)
    (hu : ∀ (ψ : PairFields e) t, HasDerivAt (fun s => ⟪u s, ψ⟫) ⟪u' t, ψ⟫ t)
    (hf : ∀ t, f t = Real.exp (weightLog r t) •
      (solvableOperator_extendedHessianEnd hα).embed 2 (u' t))
    {ψ : PairFields e} (hψ : formPart ψ = ψ) (t : ℝ) :
    Real.exp (-weightLog r t) *
        ⟪m.green dz t, (loweredField hα ψ : Completion (PairFields e))⟫ -
      (⟪fderiv ℝ m.field (q, x + m.primitive (m.green z) t)
          ((0 : P.Element), dx + m.primitive (m.green dz) t),
          (loweredField hα ψ : Completion (PairFields e))⟫ +
        ⟪dx + m.primitive (m.green dz) t,
          (loweredField hα (extendedHessianEnd hα ψ) : Completion (PairFields e))⟫) =
      ⟪u t, ψ⟫ := by
  refine eq_of_deriv_eq_of_tendsto (fun s => m.hasDerivAt_inner_tangent q x z dx dz hd hf hψ s)
    (hu ψ) ?_ (tendsto_const_nhds.congr' ((eventually_le_atBot t₀).mono
      fun a ha => show (0 : ℝ) = ⟪u a, ψ⟫ by rw [hu₀ a ha, inner_zero_left])) t
  have hye : Tendsto (fun a => x + m.primitive (m.green z) a) atBot (𝓝 x) := by
    simpa using (m.tendsto_primitive_atBot (m.green z)).const_add x
  have hδe : Tendsto (fun a => dx + m.primitive (m.green dz) a) atBot (𝓝 dx) := by
    simpa using (m.tendsto_primitive_atBot (m.green dz)).const_add dx
  have h1 : Tendsto (fun a => Real.exp (-weightLog r a) *
      ⟪m.green dz a, (loweredField hα ψ : Completion (PairFields e))⟫) atBot (𝓝 0) :=
    (tendsto_exp_neg_weightLog_atBot hr).zero_mul_isBoundedUnder_le
      ⟨‖m.green dz‖ * ‖(loweredField hα ψ : Completion (PairFields e))‖,
        Filter.eventually_map.2 (.of_forall fun a => (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right ((m.green dz).norm_coe_le_norm a) (norm_nonneg _)))⟩
  have hc : Continuous fun p : Completion (PairFields e) × Completion (PairFields e) =>
      ⟪fderiv ℝ m.field (q, p.1) ((0 : P.Element), p.2),
          (loweredField hα ψ : Completion (PairFields e))⟫ +
        ⟪p.2, (loweredField hα (extendedHessianEnd hα ψ) : Completion (PairFields e))⟫ :=
    ((((m.contDiff_field.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).continuous.comp
      (continuous_const.prodMk continuous_fst)).clm_apply
        (continuous_const.prodMk continuous_snd)).inner continuous_const).add
          (continuous_snd.inner continuous_const)
  have h2 := (hc.tendsto (x, dx)).comp (hye.prodMk_nhds hδe)
  simp only [Function.comp_def] at h2
  have hend := ((m.inner_fderiv_map_snd q x z dx dz hψ).symm.trans
    (congrArg (fun p : VelocityPaths e × Completion (PairFields e) =>
      ⟪p.2, ((solvableOperator_extendedHessianEnd hα).shiftEquiv (loweredField hα ψ) :
        Completion (PairFields e))⟫) hd)).trans (inner_zero_left _)
  simpa only [hend, sub_zero] using h1.sub h2

variable {m}

omit [ConnectedSpace M] in
/-- Along a reading the forms of `δy' - L δy` are those of the prescribed path. -/
theorem Reads.inner_tangent_eq {w d : Completion (PairFields e) × VelocityPaths e}
    {hA : ∀ t, IsConnection (A t)} (hw : m.Reads A hA w) (hr : 0 < r)
    {f : VelocityPaths e}
    (hd : fderiv ℝ m.map (q, w) ((0 : P.Element), d) = (f, 0))
    {u u' : ℝ → PairFields e} {t₀ : ℝ} (hu₀ : ∀ t ≤ t₀, u t = 0)
    (hu : ∀ (ψ : PairFields e) t, HasDerivAt (fun s => ⟪u s, ψ⟫) ⟪u' t, ψ⟫ t)
    (hf : ∀ t, f t = Real.exp (weightLog r t) •
      (solvableOperator_extendedHessianEnd hα).embed 2 (u' t))
    {ψ : PairFields e} (hψ : formPart ψ = ψ) (t : ℝ) :
    Real.exp (-weightLog r t) *
        ⟪m.green d.2 t, (loweredField hα ψ : Completion (PairFields e))⟫ -
      ⟪d.1 + m.primitive (m.green d.2) t,
        (loweredField hα (hessianEnd P q (hA t) ψ) : Completion (PairFields e))⟫ = ⟪u t, ψ⟫ := by
  rw [← VelocityModel.inner_tangent_eq m hr q w.1 w.2 d.1 d.2 hd hu₀ hu hf hψ t, hw.point t,
    m.inner_fderiv_field_form ((hA t).sub hα) (hA t) (add_sub_cancel α (A t)) _ hψ]

end VelocityModel

omit [T2Space M] [ConnectedSpace M] in
/-- A continuous path with compact support is bounded. -/
theorem exists_velocityPaths_eq {F : ℝ → Completion (PairFields e)} (hF : Continuous F)
    {a b : ℝ} (h : ∀ t, t ∉ Icc a b → F t = 0) : ∃ f : VelocityPaths e, ∀ t, f t = F t := by
  obtain ⟨C, hC⟩ := (HasCompactSupport.intro isCompact_Icc h).exists_bound_of_continuous hF
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup F hF C hC, fun t => rfl⟩

omit [ConnectedSpace M] in
/-- A tangent paired with a solution of the adjoint equation moves by the forms of
`δy' - L δy`. -/
theorem hasDerivAt_primitive_pairing (x₀ : Completion (PairFields e)) (W : VelocityPaths e)
    {p p' : ℝ → PairFields e} {t : ℝ}
    (hp : HasDerivAt (fun s => (solvableOperator_extendedHessianEnd hα).embed 0 (p s))
      ((solvableOperator_extendedHessianEnd hα).embed 0 (p' t)) t) :
    HasDerivAt (fun s => ⟪x₀ + m.primitive W s,
        (loweredField hα (p s) : Completion (PairFields e))⟫)
      (Real.exp (-weightLog r t) * ⟪W t, (loweredField hα (p t) : Completion (PairFields e))⟫ +
        ⟪x₀ + m.primitive W t, (loweredField hα (p' t) : Completion (PairFields e))⟫) t := by
  have hlow : ∀ v, (loweredField hα v : Completion (PairFields e)) =
      (solvableOperator_extendedHessianEnd hα).inclusion
        ((solvableOperator_extendedHessianEnd hα).inclusion
          ((solvableOperator_extendedHessianEnd hα).embed 0 v)) := fun v => by
    rw [SolvableOperator.embed_zero, SolvableOperator.inclusion_coe,
      SolvableOperator.inclusion_coe, loweredField]
  simp only [hlow]
  refine (((m.hasDerivAt_primitive W t).const_add x₀).inner ℝ
    ((solvableOperator_extendedHessianEnd hα).inclusion.hasFDerivAt.comp_hasDerivAt t
      ((solvableOperator_extendedHessianEnd hα).inclusion.hasFDerivAt.comp_hasDerivAt t
        hp))).congr_deriv ?_
  simp only [Function.comp_apply, real_inner_smul_left]
  ring

omit [T2Space M] [ConnectedSpace M] in
/-- In the Coulomb gauge a solution of the adjoint equation moves by minus the Hessian. -/
theorem fieldPath_timeDeriv_eq {c : smoothPaths M} (hb : IsBddPairPath e (c : PairPath M))
    (hA : ∀ t, IsConnection (A t)) (hc1 : ∀ t, ((c : PairPath M) t).1 = 0)
    (hcd : ∀ t, covAdjoint e (A t) ((c : PairPath M) t).2 = 0)
    (hcv : ∀ t a x, formVelocity (fun s => ((c : PairPath M) s).2) t a x =
      -(starCovCurl e (A t) ((c : PairPath M) t).2 a x +
        P.gradientDeriv q (A t) ((c : PairPath M) t).2 a x)) (t : ℝ) :
    hb.timeDeriv.fieldPath t = -hessianEnd P q (hA t) (smoothField e c t) := by
  refine toPair_injective ?_
  rw [IsBddPairPath.toPair_fieldPath, map_neg, toPair_hessianEnd, toPair_smoothField]
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp [timeDeriv, hessian, extendedHessian, hc1, hcd]
  · have h0 : covDeriv e (A t) 0 a x = 0 := by
      simp [covDeriv, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
        Ring.lie_def]
      exact add_zero _
    show deriv (fun s => ((c : PairPath M) s).2 a x) t = _
    rw [show deriv (fun s => ((c : PairPath M) s).2 a x) t =
      formVelocity (fun s => ((c : PairPath M) s).2) t a x from rfl, hcv]
    simp [hessian, extendedHessian, hc1, h0]

omit [ConnectedSpace M] in
/-- The rows prescribed by a bump and a differentiable path of fields. -/
theorem exists_prescribedRow (r : ℝ) {t₀ : ℝ} (χ : ContDiffBump t₀) {p p' : ℝ → PairFields e}
    (hp : ∀ n t, HasDerivAt (fun s => (solvableOperator_extendedHessianEnd hα).embed n (p s))
      ((solvableOperator_extendedHessianEnd hα).embed n (p' t)) t)
    (hp' : ∀ n, Continuous fun s => (solvableOperator_extendedHessianEnd hα).embed n (p' s)) :
    ∃ (f : VelocityPaths e) (u' : ℝ → PairFields e),
      (∀ t, f t = Real.exp (weightLog r t) •
        (solvableOperator_extendedHessianEnd hα).embed 2 (u' t)) ∧
      ∀ (ψ : PairFields e) t, HasDerivAt (fun s => ⟪χ s • p s, ψ⟫) ⟪u' t, ψ⟫ t := by
  have hχ : ContDiff ℝ 1 χ := χ.contDiff
  have hsupp : ∀ t, t ∉ Icc (t₀ - χ.rOut) (t₀ + χ.rOut) → ∀ᶠ s in 𝓝 t, χ s = 0 := fun t ht => by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with s hs
    refine χ.zero_of_le_dist ?_
    rw [Real.dist_eq]
    by_contra hlt
    exact hs ⟨by linarith [(abs_lt.1 (not_le.1 hlt)).1], by linarith [(abs_lt.1 (not_le.1 hlt)).2]⟩
  obtain ⟨f, hf⟩ := exists_velocityPaths_eq
    (F := fun t => Real.exp (weightLog r t) • (deriv χ t •
      (solvableOperator_extendedHessianEnd hα).embed 2 (p t) +
        χ t • (solvableOperator_extendedHessianEnd hα).embed 2 (p' t)))
    (a := t₀ - χ.rOut) (b := t₀ + χ.rOut)
    ((continuous_iff_continuousAt.2 fun t => (hasDerivAt_weightLog r t).exp.continuousAt).smul
      (((hχ.continuous_deriv le_rfl).smul
        (continuous_iff_continuousAt.2 fun t => (hp 2 t).continuousAt)).add
          (χ.continuous.smul (hp' 2))))
    fun t ht => by
      have hdz : deriv χ t = 0 := by
        rw [Filter.EventuallyEq.deriv_eq (show χ =ᶠ[𝓝 t] fun _ => (0 : ℝ) from hsupp t ht),
          deriv_const]
      rw [(hsupp t ht).self_of_nhds, hdz, zero_smul, zero_smul, add_zero, smul_zero]
  refine ⟨f, fun t => deriv χ t • p t + χ t • p' t, fun t => ?_, fun ψ t => ?_⟩
  · rw [hf, map_add, map_smul, map_smul]
  · have h1 := ((hp 0 t).inner ℝ (hasDerivAt_const t (ψ : Completion (PairFields e))))
    simp only [SolvableOperator.embed_zero, Completion.inner_coe, inner_zero_right, zero_add] at h1
    refine ((((hχ.differentiable one_ne_zero) t).hasDerivAt.fun_mul h1).congr_deriv ?_
      |>.congr_of_eventuallyEq (.of_forall fun s => real_inner_smul_left _ _ _))
    simp only [inner_add_left, real_inner_smul_left]

omit [ConnectedSpace M] in
/-- Lowered decaying fields paired with a bounded path tend to zero. -/
theorem tendsto_inner_loweredField (x₀ : Completion (PairFields e)) (W : VelocityPaths e)
    {p : ℝ → PairFields e} {δ : ℝ} (hδ : 0 < δ) {l : Filter ℝ}
    (hp : ∃ C, ∀ᶠ t in l, ‖(p t : Completion (PairFields e))‖ ≤ C * Real.exp (-δ * |t|))
    (hl : Tendsto (fun t : ℝ => |t|) l atTop) :
    Tendsto (fun t => ⟪x₀ + W t, (loweredField hα (p t) : Completion (PairFields e))⟫) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := hp
  refine squeeze_zero_norm' (a := fun t => (‖x₀‖ + ‖W‖) *
    (‖(solvableOperator_extendedHessianEnd (e := e) hα).inclusion‖ *
      (‖(solvableOperator_extendedHessianEnd (e := e) hα).inclusion‖ *
        (C * Real.exp (-δ * |t|))))) ?_ ?_
  · filter_upwards [hC] with t ht
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ((norm_add_le _ _).trans
      (add_le_add le_rfl (BoundedContinuousFunction.norm_coe_le_norm _ t))) ?_ (norm_nonneg _)
        (by positivity))
    rw [loweredField, ← SolvableOperator.inclusion_coe, ← SolvableOperator.inclusion_coe]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _)))
        (norm_nonneg _))
  · simpa using ((((Real.tendsto_exp_atBot.comp
      (hl.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C).const_mul
        ‖(solvableOperator_extendedHessianEnd (e := e) hα).inclusion‖).const_mul
          ‖(solvableOperator_extendedHessianEnd (e := e) hα).inclusion‖).const_mul _

omit [ConnectedSpace M] in
/-- A decaying solution of the adjoint equation vanishes if the derivative is onto. -/
theorem eq_zero_of_surjective (h : IsFlowLine P q α' β' A) (hr : 0 < r)
    {w : Completion (PairFields e) × VelocityPaths e} (hw : m.Reads A h.1 w)
    (hD : Function.Surjective
      ((fderiv ℝ m.map (q, w)).comp (ContinuousLinearMap.inr ℝ _ _)))
    {c : smoothPaths M} (hc : (c : PairPath M) ∈ sections e)
    (hc1 : ∀ t, ((c : PairPath M) t).1 = 0)
    (hcd : ∀ t, covAdjoint e (A t) ((c : PairPath M) t).2 = 0)
    (hcv : ∀ t a x, formVelocity (fun s => ((c : PairPath M) s).2) t a x =
      -(starCovCurl e (A t) ((c : PairPath M) t).2 a x +
        P.gradientDeriv q (A t) ((c : PairPath M) t).2 a x)) (t₀ : ℝ) :
    smoothField e c t₀ = 0 := by
  obtain ⟨δ, hδ, hcw⟩ := mem_sections_iff.1 hc
  have hb : IsBddPairPath e (c : PairPath M) := by
    simpa [weightExponent] using isBddPairPath_exp_smul_of_le (a := -δ) (b := δ) (a' := 0)
      (b' := 0) (neg_nonpos.2 hδ.le) hδ.le hcw
  obtain ⟨-, ⟨Cm, hCm⟩, Cp, hCp⟩ :=
    mem_weightedBounded_weightExponent_iff.1 (coe_smoothField_mem_weightedBounded hα hcw)
  set p := smoothField e c
  have hp : hb.fieldPath = p := funext fun t =>
    toPair_injective (by rw [hb.toPair_fieldPath, toPair_smoothField])
  have hvel : hb.timeDeriv.fieldPath = fun t => -hessianEnd P q (h.1 t) (p t) :=
    funext (fieldPath_timeDeriv_eq hb h.1 hc1 hcd hcv)
  have hψ : ∀ t, formPart (p t) = p t := fun t => toPair_injective <| by
    rw [toPair_formPart, toPair_smoothField]
    exact Prod.ext (hc1 t).symm rfl
  have hpd := fun n t => hb.hasDerivAt_fieldPath hα n t
  have hpc := fun n => hb.timeDeriv.continuous_embed_fieldPath hα n
  simp only [hp, hvel] at hpd hpc
  let χ : ContDiffBump t₀ := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨f, u', hf, hu⟩ := exists_prescribedRow r χ hpd hpc
  obtain ⟨d, hd'⟩ := hD (f, 0)
  have hd : fderiv ℝ m.map (q, w) ((0 : P.Element), d) = (f, 0) := hd'
  have hkey := fun t => hw.inner_tangent_eq hr hd (u := fun s => χ s • p s) (u' := u')
    (t₀ := t₀ - 2) (fun s hs => by
      rw [χ.zero_of_le_dist (show χ.rOut ≤ dist s t₀ by
        rw [Real.dist_eq]; exact le_abs.2 (Or.inr (by linarith))), zero_smul]) hu hf (hψ t) t
  have hgd : ∀ t, HasDerivAt (fun s => ⟪d.1 + m.primitive (m.green d.2) s,
      (loweredField hα (p s) : Completion (PairFields e))⟫) (χ t * ⟪p t, p t⟫) t := fun t => by
    refine (hasDerivAt_primitive_pairing m d.1 (m.green d.2) (p := p)
      (p' := fun t => -hessianEnd P q (h.1 t) (p t)) (hpd 0 t)).congr_deriv ?_
    have h1 := hkey t
    rw [real_inner_smul_left] at h1
    rw [← h1, loweredField_neg, Completion.coe_neg, inner_neg_right, sub_eq_add_neg]
  have hbot := tendsto_inner_loweredField (hα := hα) d.1 (m.primitive (m.green d.2)) hδ
    (p := p) ⟨Cm, (eventually_le_atBot 0).mono fun t ht => by
      simpa [abs_of_nonpos ht] using hCm t ht⟩ tendsto_abs_atBot_atTop
  have htop := tendsto_inner_loweredField (hα := hα) d.1 (m.primitive (m.green d.2)) hδ
    (p := p) ⟨Cp, (eventually_ge_atTop 0).mono fun t ht => by
      simpa [abs_of_nonneg ht] using hCp t ht⟩ tendsto_abs_atTop_atTop
  have hmono := monotone_of_deriv_nonneg (fun t => (hgd t).differentiableAt) fun t => by
    rw [(hgd t).deriv]; exact mul_nonneg χ.nonneg real_inner_self_nonneg
  have hconst := funext fun t =>
    le_antisymm (hmono.ge_of_tendsto htop t) (hmono.le_of_tendsto hbot t)
  have h1 := hgd t₀
  rw [hconst, χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le), one_mul] at h1
  exact inner_self_eq_zero.1 (h1.unique (hasDerivAt_const t₀ 0))

/-- **Where the derivative in the unknown is onto the trajectory is regular.** -/
theorem isRegular_of_surjective (hα' : α' ∈ criticalSet P q) (hβ' : β' ∈ criticalSet P q)
    (hαn : IsNondegenerate P q α') (hβn : IsNondegenerate P q β')
    (h : IsFlowLine P q α' β' A) (hr : 0 < r)
    (hm : Function.Injective (shiftedHessianEnd P q hα'.1 (2 * r) 0))
    (hp : Function.Injective (shiftedHessianEnd P q hβ'.1 (-2 * r) 0))
    {w : Completion (PairFields e) × VelocityPaths e} (hw : m.Reads A h.1 w)
    (hD : Function.Surjective
      ((fderiv ℝ m.map (q, w)).comp (ContinuousLinearMap.inr ℝ _ _))) :
    IsRegular P q A := by
  obtain ⟨B, hB⟩ := exists_isZeroOrderPath_velocityTerm P q hα'.1 h.1
    (isBddPairPath_sub_of_isFlowLine h hα'.1 hβ'.1 hα'.1)
    (fun j => (isBddSmooth_tanh j).map (ContinuousLinearMap.mul ℝ ℝ (-2 * r)))
    (fun j => isBddSmooth_const (0 : ℝ) j)
  exact (isRegular_iff_forall_exists_isWeak h hα'.1 hβ'.1 hB (exists_rate_tanh r) hαn hβn
    (exists_damping_tanh hr.le) hm hp).2 fun f =>
      exists_isWeak_of_adjoint_eq_zero h hα'.1 hβ'.1 hB (exists_rate_tanh r) hαn hβn
        (exists_damping_tanh hr.le) hm hp
        (fun c hc hc1 hcd hcv _ => eq_zero_of_surjective m h hr hw hD hc hc1 hcd hcv) f

end FarTopology.InstantonClosed

end
