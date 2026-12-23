/-
Points of the moving model which read a path with ends.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingVelocityMap
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityNear
import Canon.InstantonFloer.Closed.Proofs.Gluing.EndPathPiece

/-!
# Readings of paths in the moving model

A point of the model reads a path `C` of connections with ends if its path of the third order is
that of the fields of `C`.  Then its weighted velocity is that of `C` and its principal part has
the second velocity less the moving Hessian of the first as value.  A path whose velocity decays
faster than the weight grows is read by some point, which starts at the fields of its early end.
For a path in a moving frame `C` is the path of its components times the root of the density.

## Main definitions

* `FarTopology.InstantonClosed.densityComponents`: the path of the components times the root.
* `FarTopology.InstantonClosed.MovingVelocityModel.Reads`: the relation.

## Main results

* `FarTopology.InstantonClosed.IsEndPath.densityComponents`: that path has the same ends.
* `FarTopology.InstantonClosed.MovingVelocityModel.Reads.rhs_eq`: the value of the principal part.
* `FarTopology.InstantonClosed.MovingVelocityModel.exists_reads`: the reading point.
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
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

variable (e) in
/-- The components in the moving frame times the root of the ratio of the volumes. -/
def densityComponents (F : ℝ → OrientedFrame o) (A : ℝ → Form M) (t : ℝ) : Form M :=
  fun a x => rootDensity e (F t) x • A t a x

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- Where the frame is `e` they are the components. -/
theorem densityComponents_of_eq {F : ℝ → OrientedFrame o} (A : ℝ → Form M) {t : ℝ}
    (h : F t = e) : densityComponents e F A t = A t := by
  funext a x
  simp [densityComponents, h, rootDensity_self]

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- **A path with ends in moving frames gives one with the same ends** in the first frame, where
the frames are the first one outside an interval. -/
theorem IsEndPath.densityComponents {F : ℝ → OrientedFrame o}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {R : ℝ}
    (hFe : ∀ t, R ≤ |t| → F t = e) {α β : Form M} {A : ℝ → Form M} (h : IsEndPath e α β A)
    (hα : IsConnection α) (hβ : IsConnection β) :
    IsEndPath e α β (InstantonClosed.densityComponents e F A) := by
  have h' := h.rootDensity_smul_ends (e' := e) hF (r₀ := -|R|) (r₁ := |R|)
    (fun t ht => hFe t (by linarith [le_abs_self R, neg_le_abs t]))
    (fun t ht => hFe t (by linarith [le_abs_self R, le_abs_self t])) hα hβ
  simp only [rootDensity_self, one_smul] at h'
  exact h'

section EndPaths

variable {α' β' : Form M} {C : ℝ → Form M}

/-- **In every order each velocity of a path with ends has the next as derivative.** -/
theorem hasDerivAt_embed_formVelocity (h : IsEndPath e α' β' C) (hα' : IsConnection α')
    (hβ' : IsConnection β') (j n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => (trivialScale e).embed n (formField e (formVelocity^[j] C s)
        (isConnection_formVelocity_iterate h.2.1 h.1 j s)))
      ((trivialScale e).embed n (formField e (formVelocity^[j + 1] C t)
        (isConnection_formVelocity_iterate h.2.1 h.1 (j + 1) t))) t := by
  have hu := isBddPairPath_sub_of_ends h.1 h.2.1 h.2.2.1 h.2.2.2 hα' hβ'
    (c := (0 : Form M)) (isConnection_trivial (M := M))
  have hi : ∀ j, IsBddPairPath e (timeDeriv^[j] fun t => ((0 : M → ℍ[ℝ]), C t - 0)) := fun j => by
    induction j with
    | zero => exact hu
    | succ j ih => rw [Function.iterate_succ_apply']; exact ih.timeDeriv
  have heq : ∀ j s, (timeDeriv^[j] fun t => ((0 : M → ℍ[ℝ]), C t - 0)) s =
      (0, formVelocity^[j] C s) := fun j s => by
    cases j with
    | zero => simp
    | succ j => rw [timeDeriv_iterate_sub]
  refine (((hi j).hasDerivAt_fieldPath (isConnection_trivial (M := M)) n t).congr_of_eventuallyEq
    (.of_forall fun s => congrArg _ (toPair_injective ?_))).congr_deriv
      (congrArg _ (toPair_injective ?_))
  · rw [toPair_formField, IsBddPairPath.toPair_fieldPath, heq]
  · rw [toPair_formField, IsBddPairPath.toPair_fieldPath]
    exact (congrFun (Function.iterate_succ_apply' timeDeriv j _).symm t).trans (heq (j + 1) t)

/-- The fields of a path with ends start at those of the early end in every order. -/
theorem tendsto_embed_formField_atBot (h : IsEndPath e α' β' C) (hα' : IsConnection α')
    (hβ' : IsConnection β') (n : ℕ) :
    Tendsto (fun s => (trivialScale e).embed n (formField e (C s) (h.1 s))) atBot
      (𝓝 ((trivialScale e).embed n (formField e α' hα'))) := by
  obtain ⟨δ, hδ, hp⟩ := exists_isDecayingPiece_of_ends h.1 h.2.1 h.2.2.1 h.2.2.2 hα' hβ' (β := 0)
    isConnection_trivial (by simpa using hα') (by simpa using hβ')
  obtain ⟨K, d, -, hm⟩ := hp n
  simp only [sub_zero] at hm
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero_norm' (a := fun s => K * Real.exp (δ * s)) ?_ ?_)
  · filter_upwards [eventually_le_atBot 0] with s hs
    rw [norm_norm]
    simpa using hm.norm_sub_le (-s) (neg_nonneg.2 hs)
  · simpa using ((Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_pos hδ).2 tendsto_id)).const_mul K)

/-- The weighted fields of a path of fields are bounded smooth where it is bounded with a larger
piecewise linear weight. -/
theorem isBddSmooth_weightedFields {p : ℝ → PairFields e} {u : PairPath M}
    (hp : ∀ t, toPair (p t) = u t) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s)
    (hv : IsBddPairPath e fun t => Real.exp (weightExponent (-s) s t) • u t) (n j : ℕ) :
    IsBddSmooth j fun t => Real.exp (weightLog r t) • (trivialScale e).embed n (p t) := by
  have hd : ∀ j, IsBddSmooth j fun t => r * Real.tanh t - deriv (weightExponent (-s) s) t :=
    fun j => ((isBddSmooth_tanh j).map (ContinuousLinearMap.mul ℝ ℝ r)).sub
      (isBddSmooth_deriv_weightExponent (-s) s j)
  obtain ⟨K, hK⟩ := exists_weightLog_sub_le hr hrs
  have he := isBddSmooth_exp (ψ := fun t => weightLog r t - weightExponent (-s) s t)
    (fun t => (hasDerivAt_weightLog r t).fun_sub
      ((contDiff_weightExponent (-s) s).differentiable (by simp) t).hasDerivAt) hd hK
  convert (he j).bilinear (hv.isBddFieldPath_fieldPath isConnection_trivial n j)
    (ContinuousLinearMap.lsmul ℝ ℝ) using 1
  funext t
  rw [ContinuousLinearMap.lsmul_apply, show hv.fieldPath t =
    Real.exp (weightExponent (-s) s t) • p t from toPair_injective (by
      rw [IsBddPairPath.toPair_fieldPath, map_smul, hp]), map_smul, smul_smul, ← Real.exp_add,
    sub_add_cancel]

/-- A path whose primitive with the weight gives the fields of a path with ends one order lower
is its weighted velocity. -/
theorem eq_smul_velocity_of_primitive (h : IsEndPath e α' β' C) (hα' : IsConnection α')
    (hβ' : IsConnection β') {r t : ℝ} {x : Completion (PairFields e)}
    {J v : ℝ → Completion (PairFields e)}
    (hJ : HasDerivAt J (Real.exp (-weightLog r t) • v t) t)
    (hx : ∀ s, x + J s = (trivialScale e).embed 2 (formField e (C s) (h.1 s))) :
    v t = Real.exp (weightLog r t) • (trivialScale e).embed 2
      (formField e (formVelocity C t) (isConnection_formVelocity_iterate h.2.1 h.1 1 t)) := by
  have hd := (hJ.const_add x).congr_of_eventuallyEq (.of_forall fun s => (hx s).symm)
  refine Eq.trans ?_ (congrArg (fun v => Real.exp (weightLog r t) • v)
    (hd.unique (hasDerivAt_embed_formVelocity h hα' hβ' 0 2 t)))
  rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

/-- The value of the moving principal part at the weighted velocity of a path with ends. -/
theorem eq_rhs_of_weightedVelocity {F : ℝ → OrientedFrame o} (h : IsEndPath e α' β' C)
    (hα' : IsConnection α') (hβ' : IsConnection β') {r : ℝ}
    {f v : ℝ → Completion (PairFields e)}
    (hf : IsWeakPath toCompletion (movingOrderHessian e F 2)
      ⇑(0 : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) f v)
    (hv : ∀ t, v t = Real.exp (weightLog r t) • (trivialScale e).embed 2
      (formField e (formVelocity C t) (isConnection_formVelocity_iterate h.2.1 h.1 1 t))) (t : ℝ) :
    f t = Real.exp (weightLog r t) • (trivialScale e).embed 2
      ((r * Real.tanh t) • formField e (formVelocity C t)
          (isConnection_formVelocity_iterate h.2.1 h.1 1 t) +
        formField e (formVelocity^[2] C t) (isConnection_formVelocity_iterate h.2.1 h.1 2 t) -
        frameHessian e (F t) (formField e (formVelocity C t)
          (isConnection_formVelocity_iterate h.2.1 h.1 1 t))) := by
  refine sub_eq_zero.1 (Completion.denseRange_coe.eq_zero_of_inner_left ℝ fun ψ => ?_)
  have h1 := hf ψ t
  rw [show (fun s => ⟪v s, toCompletion ψ⟫) = fun s =>
      ⟪Real.exp (weightLog r s) • (trivialScale e).embed 2 (formField e (formVelocity^[1] C s)
        (isConnection_formVelocity_iterate h.2.1 h.1 1 s)), toCompletion ψ⟫ from
    funext fun s => by rw [hv s]; rfl] at h1
  have h2 := h1.unique ((((hasDerivAt_weightLog r t).exp).smul
    (hasDerivAt_embed_formVelocity h hα' hβ' 1 2 t)).inner ℝ
      (hasDerivAt_const t (toCompletion ψ)))
  have hhess : ∀ u : PairFields e, ⟪(trivialScale e).embed 2 u, movingOrderHessian e F 2 t ψ⟫ =
      -⟪(trivialScale e).embed 2 (frameHessian e (F t) u), (ψ : Completion (PairFields e))⟫ :=
    fun u => by
    simp only [movingOrderHessian, orderOperator_apply, SolvableOperator.embed_apply,
      Completion.inner_coe, SolvableOperator.inner_shiftEquiv_pow,
      LinearEquiv.apply_symm_apply, LinearMap.neg_apply, inner_neg_right, inner_frameHessian]
  simp only [hv, toCompletion_apply, BoundedContinuousFunction.coe_zero,
    Pi.zero_apply, zero_apply, inner_zero_left, sub_zero, real_inner_smul_left, hhess,
    Function.iterate_one, inner_zero_right, zero_add, inner_add_left] at h2
  rw [inner_sub_left]
  simp only [map_sub, map_add, map_smul, smul_sub, smul_add, inner_sub_left, inner_add_left,
    real_inner_smul_left]
  linarith

/-- Bounded smooth weighted fields solve the moving principal part with a bounded value. -/
theorem exists_weakPath_of_weightedFields {F : ℝ → OrientedFrame o}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {R : ℝ}
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr' : ∀ t, R ≤ t → F t = F R) {r : ℝ}
    {p : ℝ → PairFields e}
    (h2 : IsBddSmooth 1 fun t => Real.exp (weightLog r t) • (trivialScale e).embed 2 (p t))
    (h3 : IsBddSmooth 0 fun t => Real.exp (weightLog r t) • (trivialScale e).embed 3 (p t)) :
    ∃ z v : FieldPaths e, IsWeakPath toCompletion (movingOrderHessian e F 2)
        ⇑(0 : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) z v ∧
      ∀ t, v t = Real.exp (weightLog r t) • (trivialScale e).embed 2 (p t) := by
  obtain ⟨Kv, hKv⟩ := h2.exists_bound
  obtain ⟨-, d, hd, hd0⟩ := id h2
  have hz := hd0.sub ((isBddSmooth_orderHessian F hF hl hr' 2 0).bilinear h3
    (ContinuousLinearMap.id ℝ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))))
  obtain ⟨Kz, hKz⟩ := hz.exists_bound
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hz.continuous Kz hKz,
    BoundedContinuousFunction.ofNormedAddCommGroup _ h2.continuous Kv hKv, fun ψ t => ?_,
    fun t => rfl⟩
  refine ((hd t).inner ℝ (hasDerivAt_const t (toCompletion ψ))).congr_deriv ?_
  simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, toCompletion_apply,
    BoundedContinuousFunction.coe_zero, Pi.zero_apply, zero_apply, inner_zero_left,
    inner_zero_right, zero_add, ContinuousLinearMap.id_apply, map_smul,
    orderHessian_embed, inner_sub_left, real_inner_smul_left]
  simp only [movingOrderHessian, orderOperator_apply, SolvableOperator.embed_apply,
    Completion.inner_coe, SolvableOperator.inner_shiftEquiv_pow,
    LinearEquiv.apply_symm_apply, LinearMap.neg_apply, inner_neg_right, inner_frameHessian]
  ring

/-- In every order the fields of a path with ends less those of the early end are a bounded
path. -/
theorem exists_fields_sub_of_endPath (h : IsEndPath e α' β' C) (hα' : IsConnection α')
    (hβ' : IsConnection β') (n : ℕ) : ∃ η : FieldPaths e, ∀ t,
      η t = (trivialScale e).embed n (formField e (C t) (h.1 t)) -
        (trivialScale e).embed n (formField e α' hα') := by
  have hu := isBddPairPath_sub_of_ends h.1 h.2.1 h.2.2.1 h.2.2.2 hα' hβ'
    (c := (0 : Form M)) (isConnection_trivial (M := M))
  have hη := (hu.isBddFieldPath_fieldPath isConnection_trivial n 0).sub
    (isBddSmooth_const ((trivialScale e).embed n (formField e α' hα')) 0)
  obtain ⟨K, hK⟩ := hη.exists_bound
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hη.continuous K hK, fun t => ?_⟩
  rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup,
    show hu.fieldPath t = formField e (C t) (h.1 t) from toPair_injective (by
      rw [IsBddPairPath.toPair_fieldPath, toPair_formField, sub_zero])]

/-- The fields less those of the early end are the primitive of the weighted velocity. -/
theorem inclusion_fields_sub_eq (h : IsEndPath e α' β' C) (hα' : IsConnection α')
    (hβ' : IsConnection β') {r : ℝ} {J v η : ℝ → Completion (PairFields e)}
    (hη : ∀ t, η t = (trivialScale e).embed 3 (formField e (C t) (h.1 t)) -
      (trivialScale e).embed 3 (formField e α' hα'))
    (hv : ∀ t, v t = Real.exp (weightLog r t) • (trivialScale e).embed 2
      (formField e (formVelocity C t) (isConnection_formVelocity_iterate h.2.1 h.1 1 t)))
    (hJd : ∀ t, HasDerivAt J (Real.exp (-weightLog r t) • v t) t)
    (hJb : Tendsto J atBot (𝓝 0)) (t : ℝ) : (trivialScale e).inclusion (η t) = J t := by
  have hi : ∀ u, (trivialScale e).inclusion (η u) =
      (trivialScale e).embed 2 (formField e (C u) (h.1 u)) -
        (trivialScale e).embed 2 (formField e α' hα') := fun u => by
    rw [hη, map_sub, (trivialScale e).inclusion_embed 2, (trivialScale e).inclusion_embed 2]
  have hD : ∀ u, HasDerivAt (fun u => (trivialScale e).inclusion (η u) - J u) 0 u := fun u => by
    refine (HasDerivAt.sub ?_ (hJd u)).congr_deriv (sub_self _)
    refine (((hasDerivAt_embed_formVelocity h hα' hβ' 0 2 u).sub_const
      ((trivialScale e).embed 2 (formField e α' hα'))).congr_of_eventuallyEq
        (.of_forall hi)).congr_deriv ?_
    rw [hv, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    rfl
  have h0 : Tendsto (fun u => (trivialScale e).inclusion (η u) - J u) atBot (𝓝 0) := by
    simpa [hi] using ((tendsto_embed_formField_atBot h hα' hβ' 2).sub_const
      ((trivialScale e).embed 2 (formField e α' hα'))).sub hJb
  have hc := fun u => is_const_of_deriv_eq_zero (fun u => (hD u).differentiableAt)
    (fun u => (hD u).deriv) u t
  exact sub_eq_zero.1 (tendsto_nhds_unique
    (tendsto_const_nhds (x := (trivialScale e).inclusion (η t) - J t) (f := atBot))
    (h0.congr hc))

/-- Bounded paths solving the principal part with a primitive form an unknown. -/
theorem exists_velocityPairs_of_paths {F : ℝ → OrientedFrame o}
    {J : FieldPaths e →L[ℝ] FieldPaths e} {x : Completion (PairFields e)}
    {c : ℝ → Completion (PairFields e)}
    (h : ∃ z v η : FieldPaths e, IsWeakPath toCompletion (movingOrderHessian e F 2)
        ⇑(0 : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) z v ∧
      (∀ t, (trivialScale e).inclusion (η t) = J v t) ∧ ∀ t, x + η t = c t) :
    ∃ p : velocityPairs e F J, ∀ t, x + pairPrimitive e F J p t = c t :=
  h.elim fun z h => h.elim fun v h => h.elim fun η h =>
    ⟨⟨((z, v), η), ⟨h.1, trivial⟩,
      LinearMap.mem_ker.2 (sub_eq_zero.2 (BoundedContinuousFunction.ext h.2.1))⟩, h.2.2⟩

/-- Weighted fields of a velocity bounded with a larger piecewise linear weight. -/
theorem isBddSmooth_weightedVelocity (h : IsEndPath e α' β' C) {r s : ℝ} (hr : 0 ≤ r)
    (hrs : r ≤ s) (hv : IsBddPairPath e fun t =>
      Real.exp (weightExponent (-s) s t) • ((0 : M → ℍ[ℝ]), formVelocity C t)) (n j : ℕ) :
    IsBddSmooth j fun t => Real.exp (weightLog r t) • (trivialScale e).embed n
      (formField e (formVelocity C t) (isConnection_formVelocity_iterate h.2.1 h.1 1 t)) :=
  isBddSmooth_weightedFields (u := fun t => (0, formVelocity C t))
    (fun _ => toPair_formField _) hr hrs hv n j

/-- The paths of an unknown of a path with ends and decaying velocity. -/
theorem exists_paths_of_endPath (h : IsEndPath e α' β' C) (hα' : IsConnection α')
    (hβ' : IsConnection β') {F : ℝ → OrientedFrame o}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {R : ℝ}
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr' : ∀ t, R ≤ t → F t = F R) {r s : ℝ} (hr : 0 ≤ r)
    (hrs : r ≤ s)
    (hv : IsBddPairPath e fun t =>
      Real.exp (weightExponent (-s) s t) • ((0 : M → ℍ[ℝ]), formVelocity C t))
    {J : FieldPaths e → ℝ → Completion (PairFields e)}
    (hJd : ∀ f t, HasDerivAt (J f) (Real.exp (-weightLog r t) • f t) t)
    (hJb : ∀ f, Tendsto (J f) atBot (𝓝 0)) :
    ∃ z v η : FieldPaths e, IsWeakPath toCompletion (movingOrderHessian e F 2)
        ⇑(0 : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) z v ∧
      (∀ t, (trivialScale e).inclusion (η t) = J v t) ∧
      ∀ t, (trivialScale e).embed 3 (formField e α' hα') + η t =
        (trivialScale e).embed 3 (formField e (C t) (h.1 t)) := by
  obtain ⟨z, v, hweak, hv'⟩ := exists_weakPath_of_weightedFields hF hl hr'
    (isBddSmooth_weightedVelocity h hr hrs hv 2 1) (isBddSmooth_weightedVelocity h hr hrs hv 3 0)
  obtain ⟨η, hη⟩ := exists_fields_sub_of_endPath h hα' hβ' 3
  exact ⟨z, v, η, hweak, inclusion_fields_sub_eq h hα' hβ' hη hv' (hJd v) (hJb v),
    fun t => by rw [hη, add_sub_cancel]⟩

/-- **A path with ends and decaying velocity gives an unknown**, with the fields less those of the
early end as primitive. -/
theorem exists_velocityPairs_of_endPath (h : IsEndPath e α' β' C) (hα' : IsConnection α')
    (hβ' : IsConnection β') {F : ℝ → OrientedFrame o}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {R : ℝ}
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr' : ∀ t, R ≤ t → F t = F R) {r s : ℝ} (hr : 0 ≤ r)
    (hrs : r ≤ s)
    (hv : IsBddPairPath e fun t =>
      Real.exp (weightExponent (-s) s t) • ((0 : M → ℍ[ℝ]), formVelocity C t))
    {J : FieldPaths e →L[ℝ] FieldPaths e}
    (hJd : ∀ f t, HasDerivAt (J f) (Real.exp (-weightLog r t) • f t) t)
    (hJb : ∀ f, Tendsto (J f) atBot (𝓝 0)) :
    ∃ p : velocityPairs e F J, ∀ t,
      (trivialScale e).embed 3 (formField e α' hα') + pairPrimitive e F J p t =
        (trivialScale e).embed 3 (formField e (C t) (h.1 t)) :=
  exists_velocityPairs_of_paths
    (exists_paths_of_endPath h hα' hβ' hF hl hr' hr hrs hv (J := fun f => ⇑(J f)) hJd hJb)

end EndPaths

variable [ConnectedSpace M] {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {F : ℝ → OrientedFrame o} {hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b}
  {G : X → ℝ → Form M → Form M} {hG : ∀ q t b, IsConnection b → IsConnection (G q t b)}
  {α : Form M} {hα : IsConnection α} {r R : ℝ}

namespace MovingVelocityModel

/-- **The point reads the path**: its path of the third order is that of the fields. -/
def Reads (m : MovingVelocityModel e F hF G hG hα r R) (C : ℝ → Form M)
    (hC : ∀ t, IsConnection (C t))
    (w : Completion (PairFields e) × velocityPairs e F m.primitive) : Prop :=
  ∀ t, w.1 + pairPrimitive e F m.primitive w.2 t =
    (trivialScale e).embed 3 (formField e (C t) (hC t))

namespace Reads

variable {m : MovingVelocityModel e F hF G hG hα r R} {α' β' : Form M} {C : ℝ → Form M}
  {w : Completion (PairFields e) × velocityPairs e F m.primitive}

omit [ConnectedSpace M] in
/-- One order lower the point is the start plus the primitive of the velocity. -/
theorem inclusion_eq {hC : ∀ t, IsConnection (C t)} (hw : m.Reads C hC w) (t : ℝ) :
    (trivialScale e).inclusion w.1 + m.primitive (pairVelocity e F m.primitive w.2) t =
      (trivialScale e).embed 2 (formField e (C t) (hC t)) := by
  rw [← inclusion_pairPrimitive w.2 t, ← map_add, hw t, (trivialScale e).inclusion_embed 2]

omit [ConnectedSpace M] in
/-- **The weighted velocity** is that of the path. -/
theorem velocity_eq (h : IsEndPath e α' β' C) (hα' : IsConnection α') (hβ' : IsConnection β')
    (hw : m.Reads C h.1 w) (t : ℝ) :
    pairVelocity e F m.primitive w.2 t = Real.exp (weightLog r t) • (trivialScale e).embed 2
      (formField e (formVelocity C t) (isConnection_formVelocity_iterate h.2.1 h.1 1 t)) :=
  eq_smul_velocity_of_primitive h hα' hβ'
    (m.hasDerivAt_primitive (pairVelocity e F m.primitive w.2) t) hw.inclusion_eq

omit [ConnectedSpace M] in
/-- **The value of the principal part** is the weighted derivative of the velocity less its moving
Hessian. -/
theorem rhs_eq (h : IsEndPath e α' β' C) (hα' : IsConnection α') (hβ' : IsConnection β')
    (hw : m.Reads C h.1 w) (t : ℝ) :
    pairRhs e F m.primitive w.2 t = Real.exp (weightLog r t) • (trivialScale e).embed 2
      ((r * Real.tanh t) • formField e (formVelocity C t)
          (isConnection_formVelocity_iterate h.2.1 h.1 1 t) +
        formField e (formVelocity^[2] C t) (isConnection_formVelocity_iterate h.2.1 h.1 2 t) -
        frameHessian e (F t) (formField e (formVelocity C t)
          (isConnection_formVelocity_iterate h.2.1 h.1 1 t))) :=
  eq_rhs_of_weightedVelocity h hα' hβ' (isWeakPath_pair w.2) (hw.velocity_eq h hα' hβ') t

omit [ConnectedSpace M] in
/-- **The early end** is the start. -/
theorem fst_eq (h : IsEndPath e α' β' C) (hα' : IsConnection α') (hβ' : IsConnection β')
    (hw : m.Reads C h.1 w) : w.1 = (trivialScale e).embed 3 (formField e α' hα') := by
  refine ((trivialScale e).injective_inclusion_pow 1) ?_
  rw [pow_one, (trivialScale e).inclusion_embed 2]
  refine tendsto_nhds_unique (f := fun s => (trivialScale e).embed 2 (formField e (C s) (h.1 s)))
    (l := atBot) ?_ (tendsto_embed_formField_atBot h hα' hβ' 2)
  simp only [← hw.inclusion_eq]
  simpa using (m.tendsto_primitive_atBot (pairVelocity e F m.primitive w.2)).const_add
    ((trivialScale e).inclusion w.1)

end Reads

omit [ConnectedSpace M] in
/-- **A path whose velocity decays faster than the weight grows is read by some point.** -/
theorem exists_reads (m : MovingVelocityModel e F hF G hG hα r R) {α' β' : Form M}
    {C : ℝ → Form M} (h : IsEndPath e α' β' C) (hα' : IsConnection α') (hβ' : IsConnection β')
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr' : ∀ t, R ≤ t → F t = F R) {s : ℝ} (hr : 0 ≤ r)
    (hrs : r ≤ s)
    (hv : IsBddPairPath e fun t =>
      Real.exp (weightExponent (-s) s t) • ((0 : M → ℍ[ℝ]), formVelocity C t)) :
    ∃ w, m.Reads C h.1 w := by
  obtain ⟨p, hp⟩ := exists_velocityPairs_of_endPath h hα' hβ' hF hl hr' hr hrs hv
    m.hasDerivAt_primitive m.tendsto_primitive_atBot
  exact ⟨((trivialScale e).embed 3 (formField e α' hα'), p), hp⟩

end MovingVelocityModel

end FarTopology.InstantonClosed

end
