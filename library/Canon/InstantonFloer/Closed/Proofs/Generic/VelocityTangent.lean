/-
The derivative of the model map at a reading of a trajectory, on paths of fields.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityZero

/-!
# Tangents at a reading of a trajectory

A bounded path of pairs with weighted bounded velocity and an early limit gives a tangent vector
of the model at a reading of a trajectory.  There the row of paths of the derivative is the
weight times the time derivative of the forms of the linearised equation and the second order
equation of the functions, and the row of the early end is the shifted Hessian at the early end.

## Main results

* `FarTopology.InstantonClosed.VelocityModel.exists_tangent`: the tangent vector of a path.
* `FarTopology.InstantonClosed.VelocityModel.Reads.fderiv_map_fst_eq`: the row of paths.
* `FarTopology.InstantonClosed.VelocityModel.Reads.fderiv_map_snd_eq`: the row of the early end.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- The derivative of a smooth map along a path in its second entry varies by the second
derivative. -/
theorem hasDerivAt_fderiv_apply {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {N : E × H → H} (hN : ContDiff ℝ ∞ N) (q ρ : E)
    {y x : ℝ → H} {y' x' : H} {t : ℝ} (hy : HasDerivAt y y' t) (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s => fderiv ℝ N (q, y s) (ρ, x s))
      (fderiv ℝ (fderiv ℝ N) (q, y t) (ρ, x t) (0, y') + fderiv ℝ N (q, y t) (0, x')) t := by
  have hd : HasFDerivAt (fderiv ℝ N) (fderiv ℝ (fderiv ℝ N) (q, y t)) (q, y t) :=
    ((hN.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (q, y t)).hasFDerivAt
  have hc : HasDerivAt (fun s => (q, y s)) ((0 : E), y') t := (hasDerivAt_const t q).prodMk hy
  have hv : HasDerivAt (fun s => (ρ, x s)) ((0 : E), x') t := (hasDerivAt_const t ρ).prodMk hx
  have hd' : HasDerivAt (fun s => fderiv ℝ N (q, y s))
      (fderiv ℝ (fderiv ℝ N) (q, y t) (0, y')) t := HasFDerivAt.comp_hasDerivAt_of_eq t hd hc rfl
  have hs : IsSymmSndFDerivAt ℝ N (q, y t) := hN.contDiffAt.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))
  refine (hd'.clm_apply hv).congr_deriv ?_
  rw [hs.eq (ρ, x t) (0, y')]

/-- The weighted velocity of a tangent vector and the gauge fixing, collected. -/
theorem eq_smul_of_rowTerms {S X : Type*} [AddCommGroup S] [Module ℝ S] [AddCommGroup X]
    [Module ℝ X]
    (E : S →ₗ[ℝ] X) (F T : S →ₗ[ℝ] S) (C : X) (c ρ σ : ℝ) {v v' k b H : S}
    {row z Z N₂ N₁ L₁ L₂ : X} (hrow : row = z + Z - (N₂ + N₁) - (L₁ + L₂))
    (hz : z = c • E (ρ • v + v') - E (T (c • v) + σ • c • v))
    (hZ : Z = σ • c • E v + ρ • (c • E v - (2 : ℝ) • c • E (F v)))
    (hN : N₂ + N₁ = c • (E (F (v' - T v)) - C))
    (hL : L₁ + L₂ = c • E (k - F k) + c • E (b - F b))
    (hH : H - F H = T v + b - F (T v + b)) :
    row = c • (C + E ((v' + (2 * ρ) • v - H - k) - F (v' + (2 * ρ) • v - H - k))) := by
  rw [hrow, hz, hZ, hN, hL]
  have h : E H - E (F H) = E (T v) + E b - E (F (T v)) - E (F b) := by
    rw [← map_sub, hH]
    simp only [map_sub, map_add]
    abel
  simp only [map_add, map_sub, map_smul]
  have h' : E H = E (T v) + E b - E (F (T v)) - E (F b) + E (F H) := by
    rw [← h, sub_add_cancel]
  rw [h']
  module

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {q : P.Element} {α α' β' : Form M} {hα : IsConnection α}
  {A : ℝ → Form M}

omit [ConnectedSpace M] [T2Space M] in
/-- The functions of the Hessian are those of the extended Hessian at another connection and the
brackets with the difference. -/
theorem functionEnd_hessianEnd (hα : IsConnection α) {B : Form M} (hB : IsConnection B)
    (v : PairFields e) :
    functionEnd (hessianEnd P q hB v) = functionEnd (extendedHessianEnd hα v +
      bracketMap (formField e (B - α) (hB.sub hα)) v) := by
  have h0 : functionEnd (gradientDerivEnd P q hB v) = 0 := toPair_injective (by
    rw [toPair_functionEnd, gradientDerivEnd, toPair_liftPairMap, map_zero]
    rfl)
  rw [hessianEnd, LinearMap.add_apply, map_add, h0, add_zero,
    ← extendedHessianEnd_add hα (hB.sub hα)]
  exact congrArg _ (hessianEnd_apply_congr P q (hα.add (hB.sub hα)) hB
    (add_sub_cancel α B).symm v).1

namespace VelocityModel

variable {r : ℝ} (m : VelocityModel P hα r) {w : Completion (PairFields e) × VelocityPaths e}

omit [ConnectedSpace M] in
/-- **The derivative of the field at a reading** consists of the forms of the Hessian less the
extended one and of the gradient. -/
theorem Reads.fderiv_field_eq {hA : ∀ t, IsConnection (A t)} {m : VelocityModel P hα r}
    (hw : m.Reads A hA w) (ρ : P.Element) (t : ℝ) (v : PairFields e) :
    fderiv ℝ m.field (q, w.1 + m.primitive (m.green w.2) t)
        (ρ, (solvableOperator_extendedHessianEnd hα).embed 2 v) =
      (solvableOperator_extendedHessianEnd hα).embed 2
        (formPart (hessianEnd P q (hA t) v - extendedHessianEnd hα v) +
          gradientField P (hA t) ρ) := by
  set hT := solvableOperator_extendedHessianEnd (e := e) hα
  have h1 := congrArg (formMap hα) (m.fderiv_field_form q (A t - α) ((hA t).sub hα) v)
  rw [map_add, m.formMap_fderiv_field, m.formMap_gauge, add_zero, formMap_embed,
    show hessianEnd P q (hα.add ((hA t).sub hα)) v = hessianEnd P q (hA t) v from
      toPair_injective (by rw [toPair_hessianEnd, toPair_hessianEnd, add_sub_cancel])] at h1
  rw [hw.point, show (ρ, hT.embed 2 v) = (ρ, 0) + ((0 : P.Element), hT.embed 2 v) by simp,
    map_add, m.fderiv_field_param, h1, add_comm, map_add]
  refine congrArg _ (congrArg _ (toPair_injective ?_))
  simp [gradientField, toPair_formField]

omit [ConnectedSpace M] in
/-- The second coordinate of a tangent vector from the derivative of its weighted velocity. -/
theorem apply_eq_of_hasDerivAt_green {dz : VelocityPaths e} {g : PairFields e} {t : ℝ}
    {d : Completion (PairFields e)} (hd : HasDerivAt (m.green dz) d t)
    (hg : m.green dz t = (solvableOperator_extendedHessianEnd hα).embed 2 g) :
    dz t = d - (solvableOperator_extendedHessianEnd hα).embed 2
      (extendedHessianEnd hα g + m.σ • g) := by
  refine sub_eq_zero.1 (Completion.denseRange_coe.eq_zero_of_inner_left ℝ fun ψ => ?_)
  have h1 := (m.isEndOperator.isWeak dz ψ t).unique
    (hd.inner ℝ (hasDerivAt_const t (toCompletion ψ)))
  simp only [hg, toCompletion_apply, LinearMap.neg_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
    inner_neg_right, zero_apply, inner_zero_left, inner_zero_right, Completion.coe_add,
    Completion.coe_smul, inner_add_right, real_inner_smul_right,
    inner_embed_extendedHessianEnd] at h1
  simp only [map_add, map_smul, inner_sub_left, inner_add_left, real_inner_smul_left]
  linarith

omit [ConnectedSpace M] in
/-- **The tangent vector of a path.**  A bounded path of pairs with weighted bounded velocity and
an early limit is the path of fields of a tangent vector. -/
theorem exists_tangent {u : PairPath M} (hu : IsBddPairPath e u) {g : ℝ → PairFields e}
    (hg : IsBddFieldPath (solvableOperator_extendedHessianEnd hα) g)
    (hgv : ∀ t, g t = Real.exp (weightLog r t) • hu.timeDeriv.fieldPath t) {pm : PairFields e}
    (hlim : Tendsto (fun t => (solvableOperator_extendedHessianEnd hα).embed 2 (hu.fieldPath t))
      atBot (𝓝 ((solvableOperator_extendedHessianEnd hα).embed 2 pm))) :
    ∃ dz : VelocityPaths e, (∀ t, m.green dz t = Real.exp (weightLog r t) •
        (solvableOperator_extendedHessianEnd hα).embed 2 (hu.timeDeriv.fieldPath t)) ∧
      ∀ t, (solvableOperator_extendedHessianEnd hα).embed 2 pm + m.primitive (m.green dz) t =
        (solvableOperator_extendedHessianEnd hα).embed 2 (hu.fieldPath t) := by
  set hT := solvableOperator_extendedHessianEnd (e := e) hα
  obtain ⟨z, hz⟩ := exists_green_eq m (hg 2 1) (hg 3 0)
  simp only [hgv, map_smul] at hz
  refine ⟨z, hz, fun t => ?_⟩
  set D := fun s => hT.embed 2 pm + m.primitive (m.green z) s - hT.embed 2 (hu.fieldPath s)
  have hD : ∀ s, HasDerivAt D 0 s := fun s => by
    refine (((m.hasDerivAt_primitive (m.green z) s).const_add _).sub
      (hu.hasDerivAt_fieldPath hα 2 s)).congr_deriv ?_
    rw [hz, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, sub_self]
  have h0 : Tendsto D atBot (𝓝 0) := by
    simpa [D] using ((m.tendsto_primitive_atBot (m.green z)).const_add (hT.embed 2 pm)).sub hlim
  have hc := fun s => is_const_of_deriv_eq_zero (fun s => (hD s).differentiableAt)
    (fun s => (hD s).deriv) s t
  exact sub_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds (x := D t) (f := atBot))
    (h0.congr hc))

omit [ConnectedSpace M] in
/-- The forms of a velocity less the extended Hessian vary by those of the acceleration. -/
theorem hasDerivAt_embed_formPart_sub {u : PairPath M} (hu : IsBddPairPath e u) (t : ℝ) :
    HasDerivAt (fun s => (solvableOperator_extendedHessianEnd hα).embed 2
        (formPart (hu.timeDeriv.fieldPath s - extendedHessianEnd hα (hu.fieldPath s))))
      ((solvableOperator_extendedHessianEnd hα).embed 2 (formPart
        (hu.timeDeriv.timeDeriv.fieldPath t -
          extendedHessianEnd hα (hu.timeDeriv.fieldPath t)))) t := by
  set hT := solvableOperator_extendedHessianEnd (e := e) hα
  have hTp := HasFDerivAt.comp_hasDerivAt t
    (SolvableOperator.scaleMap (hT.isScaleBounded_self 2)).hasFDerivAt
    (hu.hasDerivAt_fieldPath hα 3 t)
  simp only [Function.comp_def, SolvableOperator.scaleMap_embed] at hTp
  have h := HasFDerivAt.comp_hasDerivAt t (formMap hα).hasFDerivAt
    ((hu.timeDeriv.hasDerivAt_fieldPath hα 2 t).fun_sub hTp)
  simp only [Function.comp_def, ← map_sub (hT.embed 2), formMap_embed] at h
  exact h

variable {m}

omit [ConnectedSpace M] in
/-- The second derivative of the field at a reading along a path of fields. -/
theorem Reads.fderiv_fderiv_field_eq {hA : ∀ t, IsConnection (A t)} (hw : m.Reads A hA w)
    {u : PairPath M} (hu : IsBddPairPath e u) (ρ : P.Element) {t : ℝ}
    {C : Completion (PairFields e)}
    (hC : HasDerivAt (fun s => (solvableOperator_extendedHessianEnd hα).embed 2
      (formPart (hu.timeDeriv.fieldPath s - hessianEnd P q (hA s) (hu.fieldPath s)) -
        gradientField P (hA s) ρ)) C t) :
    fderiv ℝ (fderiv ℝ m.field) (q, w.1 + m.primitive (m.green w.2) t)
        (ρ, (solvableOperator_extendedHessianEnd hα).embed 2 (hu.fieldPath t))
        (0, m.green w.2 t) +
      fderiv ℝ m.field (q, w.1 + m.primitive (m.green w.2) t)
        (0, Real.exp (weightLog r t) •
          (solvableOperator_extendedHessianEnd hα).embed 2 (hu.timeDeriv.fieldPath t)) =
      Real.exp (weightLog r t) •
        ((solvableOperator_extendedHessianEnd hα).embed 2 (formPart
          (hu.timeDeriv.timeDeriv.fieldPath t -
            extendedHessianEnd hα (hu.timeDeriv.fieldPath t))) - C) := by
  have h₁ := hasDerivAt_fderiv_apply m.contDiff_field q ρ
    ((m.hasDerivAt_primitive (m.green w.2) t).const_add w.1) (hu.hasDerivAt_fieldPath hα 2 t)
  have h₂ : HasDerivAt (fun s => fderiv ℝ m.field (q, w.1 + m.primitive (m.green w.2) s)
        (ρ, (solvableOperator_extendedHessianEnd hα).embed 2 (hu.fieldPath s)))
      ((solvableOperator_extendedHessianEnd hα).embed 2 (formPart
        (hu.timeDeriv.timeDeriv.fieldPath t -
          extendedHessianEnd hα (hu.timeDeriv.fieldPath t))) - C) t := by
    refine ((hasDerivAt_embed_formPart_sub hu t).fun_sub hC).congr_of_eventuallyEq
      (Eventually.of_forall fun s => (hw.fderiv_field_eq ρ s _).trans ?_)
    simp only [map_add, map_sub]
    abel
  have key : ∀ (B : P.Element × Completion (PairFields e) →L[ℝ] Completion (PairFields e))
      (B' : P.Element × Completion (PairFields e) →L[ℝ] Completion (PairFields e))
      (c d : ℝ) (x y : Completion (PairFields e)), c * d = 1 →
      c • (B (0, d • x) + B' (0, y)) = B (0, x) + B' (0, c • y) := fun B B' c d x y hcd => by
    rw [show ((0 : P.Element), d • x) = d • ((0 : P.Element), x) by rw [Prod.smul_mk, smul_zero],
      show ((0 : P.Element), c • y) = c • ((0 : P.Element), y) by rw [Prod.smul_mk, smul_zero],
      map_smul, map_smul, smul_add, smul_smul, hcd, one_smul]
  refine Eq.trans ?_ (congrArg (Real.exp (weightLog r t) • ·) (h₁.unique h₂))
  exact (key _ _ _ _ _ _ (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])).symm

omit [ConnectedSpace M] in
/-- The second coordinate of the tangent vector of a path. -/
theorem apply_eq_of_green_eq {u : PairPath M} (hu : IsBddPairPath e u) {dz : VelocityPaths e}
    (hz : ∀ t, m.green dz t = Real.exp (weightLog r t) •
      (solvableOperator_extendedHessianEnd hα).embed 2 (hu.timeDeriv.fieldPath t)) (t : ℝ) :
    dz t = Real.exp (weightLog r t) • (solvableOperator_extendedHessianEnd hα).embed 2
        ((r * Real.tanh t) • hu.timeDeriv.fieldPath t + hu.timeDeriv.timeDeriv.fieldPath t) -
      (solvableOperator_extendedHessianEnd hα).embed 2
        (extendedHessianEnd hα (Real.exp (weightLog r t) • hu.timeDeriv.fieldPath t) +
          m.σ • Real.exp (weightLog r t) • hu.timeDeriv.fieldPath t) := by
  refine m.apply_eq_of_hasDerivAt_green ?_ (by rw [hz, map_smul])
  rw [show ⇑(m.green dz) = fun s => Real.exp (weightLog r s) •
    (solvableOperator_extendedHessianEnd hα).embed 2 (hu.timeDeriv.fieldPath s) from funext hz]
  refine (((hasDerivAt_weightLog r t).exp).fun_smul
    (hu.timeDeriv.hasDerivAt_fieldPath hα 2 t)).congr_deriv ?_
  simp only [map_add, map_smul]
  module

omit [ConnectedSpace M] in
/-- The brackets of the moving gauge fixing at a reading of a trajectory, on fields. -/
theorem Reads.gauge_add_eq (h : IsFlowLine P q α' β' A) (hα' : IsConnection α')
    (hβ' : IsConnection β') (hw : m.Reads A h.1 w) (p v : PairFields e) (c t : ℝ) :
    m.gauge ((solvableOperator_extendedHessianEnd hα).embed 2 p) (m.green w.2 t) +
        m.gauge (w.1 + m.primitive (m.green w.2) t)
          (c • (solvableOperator_extendedHessianEnd hα).embed 2 v) =
      Real.exp (weightLog r t) • (solvableOperator_extendedHessianEnd hα).embed 2
          (bracketMap p (formField e (vectorField P q (A t))
              (isConnection_vectorField P q (h.1 t))) -
            formPart (bracketMap p (formField e (vectorField P q (A t))
              (isConnection_vectorField P q (h.1 t))))) +
        c • (solvableOperator_extendedHessianEnd hα).embed 2
          (bracketMap (formField e (A t - α) ((h.1 t).sub hα)) v -
            formPart (bracketMap (formField e (A t - α) ((h.1 t).sub hα)) v)) := by
  rw [hw.green_eq h hα' hβ', hw.point, map_smul, map_smul, m.gauge_embed, m.gauge_embed]

omit [ConnectedSpace M] in
/-- The shift on a multiple of a field. -/
theorem velocityShift_smul_embed (σ c t : ℝ) (v : PairFields e) :
    velocityShift hα r σ t (c • (solvableOperator_extendedHessianEnd hα).embed 2 v) =
      σ • c • (solvableOperator_extendedHessianEnd hα).embed 2 v +
        (r * Real.tanh t) • (c • (solvableOperator_extendedHessianEnd hα).embed 2 v -
          (2 : ℝ) • c • (solvableOperator_extendedHessianEnd hα).embed 2 (formPart v)) := by
  rw [velocityShift_apply, map_smul (formMap hα), formMap_embed]

omit [ConnectedSpace M] in
/-- The row of paths of the derivative with the values of the tangent vector at the time. -/
theorem fderiv_map_fst_of_eq (q ρ : P.Element) (w : Completion (PairFields e) × VelocityPaths e)
    {dx : Completion (PairFields e)} {dz : VelocityPaths e} {t : ℝ}
    {a b : Completion (PairFields e)} (ha : dx + m.primitive (m.green dz) t = a)
    (hb : m.green dz t = b) :
    (fderiv ℝ m.map (q, w) (ρ, (dx, dz))).1 t = dz t + velocityShift hα r m.σ t b -
      (fderiv ℝ (fderiv ℝ m.field) (q, w.1 + m.primitive (m.green w.2) t) (ρ, a)
          (0, m.green w.2 t) +
        fderiv ℝ m.field (q, w.1 + m.primitive (m.green w.2) t) (0, b)) -
      (m.gauge a (m.green w.2 t) + m.gauge (w.1 + m.primitive (m.green w.2) t) b) := by
  subst ha hb
  exact m.fderiv_map_fst q w.1 w.2 ρ dx dz t

omit [ConnectedSpace M] in
/-- **The row of paths of the derivative at a reading of a trajectory**: the weight times the
derivative of the forms of the linearised equation less the gradient, and the second order
equation of the functions. -/
theorem Reads.fderiv_map_fst_eq (h : IsFlowLine P q α' β' A) (hα' : IsConnection α')
    (hβ' : IsConnection β') (hw : m.Reads A h.1 w) {u : PairPath M} (hu : IsBddPairPath e u)
    (ρ : P.Element) {dx : Completion (PairFields e)} {dz : VelocityPaths e}
    (hz : ∀ t, m.green dz t = Real.exp (weightLog r t) •
      (solvableOperator_extendedHessianEnd hα).embed 2 (hu.timeDeriv.fieldPath t))
    (hp : ∀ t, dx + m.primitive (m.green dz) t =
      (solvableOperator_extendedHessianEnd hα).embed 2 (hu.fieldPath t))
    {C : Completion (PairFields e)} {t : ℝ}
    (hC : HasDerivAt (fun s => (solvableOperator_extendedHessianEnd hα).embed 2
      (formPart (hu.timeDeriv.fieldPath s - hessianEnd P q (h.1 s) (hu.fieldPath s)) -
        gradientField P (h.1 s) ρ)) C t) :
    (fderiv ℝ m.map (q, w) (ρ, (dx, dz))).1 t = Real.exp (weightLog r t) •
      (C + (solvableOperator_extendedHessianEnd hα).embed 2 (functionEnd
        (hu.timeDeriv.timeDeriv.fieldPath t + (2 * (r * Real.tanh t)) • hu.timeDeriv.fieldPath t -
          hessianEnd P q (h.1 t) (hu.timeDeriv.fieldPath t) -
          bracketMap (hu.fieldPath t)
            (formField e (vectorField P q (A t)) (isConnection_vectorField P q (h.1 t)))))) :=
  eq_smul_of_rowTerms ((solvableOperator_extendedHessianEnd hα).embed 2) formPart
    (extendedHessianEnd hα) C (Real.exp (weightLog r t)) (r * Real.tanh t) m.σ
    (fderiv_map_fst_of_eq q ρ w (hp t) (hz t))
    (apply_eq_of_green_eq hu hz t) (velocityShift_smul_embed m.σ _ t _)
    (hw.fderiv_fderiv_field_eq hu ρ hC) (hw.gauge_add_eq h hα' hβ' _ _ _ t)
    (functionEnd_hessianEnd hα (h.1 t) _)

omit [ConnectedSpace M] in
/-- **The row of the early end of the derivative at a reading of a trajectory from the base.** -/
theorem Reads.fderiv_map_snd_eq (h : IsFlowLine P q α β' A) (hβ' : IsConnection β')
    (hw : m.Reads A h.1 w) (ρ : P.Element) (v : PairFields e) (dz : VelocityPaths e) :
    (fderiv ℝ m.map (q, w) (ρ, ((solvableOperator_extendedHessianEnd hα).embed 2 v, dz))).2 =
      (solvableOperator_extendedHessianEnd hα).embed 1
        (shiftedHessianEnd P q hα (2 * r) 0 v + gradientField P hα ρ) := by
  have hx := hw.fst_eq h hα hβ'
  obtain ⟨x, z⟩ := w
  subst hx
  set hT := solvableOperator_extendedHessianEnd (e := e) hα
  set u := formField e (α - α) (hα.sub hα)
  have h0 : hT.embed 2 u = 0 := by
    rw [show u = 0 from toPair_injective (by simp [u, toPair_formField]), map_zero]
  have h1 := m.fderiv_field_form q (α - α) (hα.sub hα) v
  rw [h0, map_zero (m.gauge), zero_apply, add_zero,
    show hessianEnd P q (hα.add (hα.sub hα)) v = hessianEnd P q hα v from
      toPair_injective (by rw [toPair_hessianEnd, toPair_hessianEnd, add_sub_cancel])] at h1
  have h2 := m.fderiv_field_param q ρ u
  rw [h0] at h2
  have hg : formField e (P.gradient ρ (α + (toPair u).2))
      (P.isConnection_gradient ρ (isConnection_add_snd_toPair hα u)) = gradientField P hα ρ :=
    toPair_injective (by simp [u, gradientField, toPair_formField])
  have h3 : fderiv ℝ m.field (q, (0 : Completion (PairFields e))) (ρ, hT.embed 2 v) =
      hT.embed 2 (gradientField P hα ρ + (hessianEnd P q hα v - extendedHessianEnd hα v)) := by
    rw [show (ρ, hT.embed 2 v) = (ρ, 0) + ((0 : P.Element), hT.embed 2 v) by simp, map_add, h2, h1,
      hg, map_add]
  rw [m.fderiv_map_snd, h0, h3, formMap_embed, ← map_smul, ← map_smul, ← map_sub, ← map_add,
    hT.inclusion_embed 1, hT.embed_succ_eq 1, ← map_smul, ← map_sub, ← map_add]
  refine congrArg _ ?_
  simp only [shiftedHessianEnd, LinearMap.add_apply, LinearMap.smul_apply, functionEnd,
    LinearMap.sub_apply, End.one_apply]
  module

end VelocityModel

end FarTopology.InstantonClosed

end
