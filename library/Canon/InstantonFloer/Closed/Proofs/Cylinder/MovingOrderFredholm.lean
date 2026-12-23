/-
The Fredholm property of a moving equation in an order with terms through the primitive.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameParametrix
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingOrderFinite
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingScale
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.OrderPrimitive

/-!
# Moving equations with terms through the primitive

Along a path of frames constant outside a bounded interval the primitive, with a positive
integrable weight, of a bounded solution of the moving Hessian in an order lies one order higher.
With a term of order zero that is Fredholm in order zero, and any bounded term from that higher
order applied to the primitive, the equation on the pairs of a right hand side and a solution is
Fredholm.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_orderPrimitive_moving`: the gain.
* `FarTopology.InstantonClosed.Cylinder.isFredholm_moving_add_primitive`: the Fredholm property.
-/

open Set Module Filter Topology UniformSpace MeasureTheory InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

/-- The part in the right hand sides with a term of order zero has kernel and cokernel of finite
dimension if the equation with that term has. -/
theorem isFredholm_graph_add {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H}
    [CompleteSpace (weakGraph i A 0)] (N : ℝ →ᵇ (H →L[ℝ] H))
    [FiniteDimensional ℝ (pathSolutions i A N)]
    [FiniteDimensional ℝ ((ℝ →ᵇ H) ⧸ pathRightHandSides i A N)] :
    (graphMap i A 0 + mulOp N ∘L (ContinuousLinearMap.snd ℝ (ℝ →ᵇ H) (ℝ →ᵇ H) ∘L
      (weakGraph i A 0).subtypeL)).IsFredholm := by
  set T := graphMap i A 0 + mulOp N ∘L (ContinuousLinearMap.snd ℝ (ℝ →ᵇ H) (ℝ →ᵇ H) ∘L
    (weakGraph i A 0).subtypeL)
  have hiff : ∀ f v : ℝ →ᵇ H, IsWeakPath i A 0 f v ↔ IsWeakPath i A N ⇑(f + mulOp N v) v :=
    fun f v => by
      refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      · refine fun φ t => (h φ t).congr_deriv ?_
        simp [inner_add_left]
        ring
  refine isFredholm_of_finite_ker_coker ?_ ?_
  · refine Module.Finite.of_injective
      ({ toFun := fun p => ⟨p.1.1.2, mem_pathSolutions.2 (by
            have h0 : p.1.1.1 + mulOp N p.1.1.2 = 0 := p.2
            have h := (hiff _ _).1 p.1.2
            rwa [h0] at h)⟩
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : T.ker →ₗ[ℝ] pathSolutions i A N) fun p q h => ?_
    have h2 : p.1.1.2 = q.1.1.2 := congrArg Subtype.val h
    have hp : p.1.1.1 + mulOp N p.1.1.2 = 0 := p.2
    have hq : q.1.1.1 + mulOp N q.1.1.2 = 0 := q.2
    rw [h2] at hp
    exact Subtype.ext (Subtype.ext (Prod.ext (add_right_cancel (hp.trans hq.symm)) h2))
  · rw [show T.range = pathRightHandSides i A N from Submodule.ext fun f =>
      ⟨fun ⟨p, hp⟩ => mem_pathRightHandSides.2 ⟨p.1.2, hp ▸ (hiff _ _).1 p.2⟩, fun hf => ?_⟩]
    · infer_instance
    · obtain ⟨v, hv⟩ := mem_pathRightHandSides.1 hf
      exact ⟨⟨(f - mulOp N v, v), (hiff _ _).2 (by rwa [sub_add_cancel])⟩, sub_add_cancel _ _⟩

section Primitive

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H}
  {R : H →L[ℝ] H} {w μ : ℝ →ᵇ ℝ}
  {J : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)} (hwi : Integrable w)
  (hJ : ∀ f t, J f t = ∫ s in Iic t, w s • f s) (hμ : ∀ t, HasDerivAt w (w t * μ t) t)
  (hw0 : Tendsto w (cocompact ℝ) (𝓝 0))
  (hdata : ∃ Am M₁ D P P₁ U U₁ : ℝ →ᵇ (H →L[ℝ] H), (∀ t, HasDerivAt Am (w t • M₁ t) t) ∧
    (∀ t x, M₁ t (R x) = R (D t x)) ∧
    (∀ t x, R (P t x) = P₁ t (R x)) ∧ (∀ t x, R (U t x) = U₁ t (R x)) ∧
    (∀ t x, P₁ t (Am t x) + U₁ t (R x) = x) ∧
    ∀ (p : weakGraph i A 0) t,
      HasDerivAt (fun s => R (p.1.2 s)) (R (p.1.1 t) - Am t (p.1.2 t)) t)

include hwi hJ hμ hw0 hdata in
/-- The gain of one order of the primitive on the pairs of an equation. -/
theorem exists_orderPrimitive_weakGraph :
    ∃ η : weakGraph i A 0 →L[ℝ] (ℝ →ᵇ H), ∀ p t, R (η p t) = J p.1.2 t := by
  obtain ⟨Am, M₁, D, P, P₁, U, U₁, hAm, hM, hP, hU, hPA, hd⟩ := hdata
  obtain ⟨η, -, -, -, hη, -⟩ := exists_orderPrimitive (X := weakGraph i A 0) hwi hJ hμ
    (hw0.mono_left atBot_le_cocompact) hAm hM hP hU hPA
    (V := ContinuousLinearMap.snd ℝ _ _ ∘L Submodule.subtypeL _) (Z := graphMap i A 0) hd
  exact ⟨η, hη⟩

include hwi hJ hμ hw0 hdata in
/-- The Fredholm property on the pairs of an equation. -/
theorem isFredholm_weakGraph_add_primitive [CompleteSpace (weakGraph i A 0)]
    (hR : Function.Injective R) (hV : ∀ g : ℝ →ᵇ (H →L[ℝ] H),
      (∀ c > 0, ∃ b, ∀ t, b ≤ |t| → ‖g t‖ ≤ c) → IsCompactOperator (mulOp g ∘L
        (ContinuousLinearMap.snd ℝ _ _ ∘L (weakGraph i A 0).subtypeL)))
    (N k : ℝ →ᵇ (H →L[ℝ] H)) (hN : FiniteDimensional ℝ (pathSolutions i A N) ∧
      FiniteDimensional ℝ ((ℝ →ᵇ H) ⧸ pathRightHandSides i A N))
    {η : weakGraph i A 0 →L[ℝ] (ℝ →ᵇ H)} (hη : ∀ p t, R (η p t) = J p.1.2 t) :
    (graphMap i A 0 + mulOp N ∘L (ContinuousLinearMap.snd ℝ _ _ ∘L
      (weakGraph i A 0).subtypeL) + mulOp k ∘L η).IsFredholm := by
  obtain ⟨Am, M₁, D, P, P₁, U, U₁, hAm, hM, hP, hU, hPA, hd⟩ := hdata
  have := hN.1
  have := hN.2
  refine isFredholm_add_orderPrimitive hwi hJ hμ (hw0.mono_left atBot_le_cocompact) hAm hM hP hU
    hPA hd hR hV (fun c hc => ?_) N k (isFredholm_graph_add N) hη
  obtain ⟨b', hb'⟩ := eventually_atBot.1 ((hw0.mono_left atBot_le_cocompact).eventually
    (Metric.closedBall_mem_nhds 0 hc))
  obtain ⟨d, hd'⟩ := eventually_atTop.1 ((hw0.mono_left atTop_le_cocompact).eventually
    (Metric.closedBall_mem_nhds 0 hc))
  refine ⟨max |b'| |d|, fun t ht => ?_⟩
  rcases le_total t 0 with h | h
  · rw [abs_of_nonpos h] at ht
    simpa using hb' t (by linarith [le_max_left |b'| |d|, neg_abs_le b'])
  · rw [abs_of_nonneg h] at ht
    simpa using hd' t (by linarith [le_max_right |b'| |d|, le_abs_self d])

end Primitive

section Scale

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  (hT : SolvableOperator T) {D : ℝ → End ℝ S} {As As' : ℝ → Completion S →L[ℝ] Completion S}
  {k n : ℕ} {A' : ℝ → S →ₗ[ℝ] Completion S}

/-- Operators between orders which agree on fields commute with the inclusion. -/
theorem inclusion_orderPath_comm (h : ∀ t u, As t (hT.embed (k + 1) u) = hT.embed k (D t u))
    (h' : ∀ t u, As' t (hT.embed (k + 1 + 1) u) = hT.embed (k + 1) (D t u)) (t : ℝ)
    (x : Completion S) : hT.inclusion (As' t x) = As t (hT.inclusion x) := by
  refine (hT.denseRange_embed (k + 1 + 1)).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
  rw [h', SolvableOperator.inclusion_embed, SolvableOperator.inclusion_embed, h]

/-- The derivatives of two such paths commute with the inclusion as well. -/
theorem inclusion_orderPath_deriv (h : ∀ t x, hT.inclusion (As' t x) = As t (hT.inclusion x))
    {c : ℝ} (hc : c ≠ 0) {L L' : Completion S →L[ℝ] Completion S} {t : ℝ}
    (hd : HasDerivAt As (c • L) t) (hd' : HasDerivAt As' (c • L') t) (x : Completion S) :
    L (hT.inclusion x) = hT.inclusion (L' x) := by
  refine smul_right_injective _ hc ?_
  have h1 := (ContinuousLinearMap.apply ℝ (Completion S)
    (hT.inclusion x)).hasFDerivAt.comp_hasDerivAt t hd
  have h2 := hT.inclusion.hasFDerivAt.comp_hasDerivAt t
    ((ContinuousLinearMap.apply ℝ (Completion S) x).hasFDerivAt.comp_hasDerivAt t hd')
  simpa using h1.unique (h2.congr_of_eventuallyEq (.of_eq (funext fun s => (h s x).symm)))

/-- The image in order zero of a pair of the equation in an order. -/
theorem isWeakPath_of_mem_weakGraph_order {A : ℝ → S →ₗ[ℝ] Completion S}
    (hA : ∀ t, A t = toCompletion ∘ₗ D t) (hA' : ∀ t, A' t = orderOperator hT n (D t))
    (p : weakGraph toCompletion A' 0) :
    IsWeakPath toCompletion A 0 (fun t => (hT.inclusion ^ n) (p.1.1 t))
      fun t => (hT.inclusion ^ n) (p.1.2 t) := by
  obtain rfl : A' = fun t => orderOperator hT n (D t) := funext hA'
  have hq := (isWeakPath_orderOperator_iff hT (n := n) (D := D) (B := 0) (B' := 0)
    fun _ _ => by simp).1 p.2
  rwa [show A = fun t => toCompletion ∘ₗ D t from funext hA]

/-- The equation of such a pair one order lower. -/
theorem hasDerivAt_inclusion_of_mem_weakGraph_order {A : ℝ → S →ₗ[ℝ] Completion S}
    (hA : ∀ t, A t = toCompletion ∘ₗ D t) (hc : Continuous As)
    (hw : ∀ t x φ, ⟪(hT.inclusion ^ k) (As t x), toCompletion φ⟫ =
      ⟪(hT.inclusion ^ (k + 1)) x, A t φ⟫)
    (hA' : ∀ t, A' t = orderOperator hT (k + 1) (D t)) (p : weakGraph toCompletion A' 0) (t : ℝ) :
    HasDerivAt (fun s => hT.inclusion (p.1.2 s))
      (hT.inclusion (p.1.1 t) - As t (p.1.2 t)) t := by
  have h := hasDerivAt_apply_of_isWeakPath (A := A) (B := 0) (B' := 0)
    Completion.denseRange_coe (hT.injective_inclusion_pow k) hc hw
    (fun _ _ => by simp) (f := p.1.1) (v := p.1.2) p.1.2.continuous
    (by simpa using p.1.1.continuous) (isWeakPath_of_mem_weakGraph_order hT hA hA' p) t
  simpa using h

/-- The data of the primitive in the order `m + 1` from paths of operators between the orders,
their derivatives divided by the weight and left inverses. -/
theorem exists_scaleData {A : ℝ → S →ₗ[ℝ] Completion S} {w : ℝ → ℝ} (hw : ∀ t, w t ≠ 0) (m : ℕ)
    (hA : ∀ t, A t = toCompletion ∘ₗ D t) (hA' : ∀ t, A' t = orderOperator hT (m + 1) (D t))
    {As : ℕ → ℝ → Completion S →L[ℝ] Completion S}
    (hemb : ∀ k t u, As k t (hT.embed (k + 1) u) = hT.embed k (D t u))
    (hord : IsOrderPath toCompletion A hT.inclusion m (As m)) (hbdd : IsBddSmooth 0 (As m))
    (hpar : ∃ P U : ℕ → ℝ → Completion S →L[ℝ] Completion S,
      (∀ k, IsBddSmooth 0 (P k) ∧ IsBddSmooth 0 (U k)) ∧
      (∀ k t x, hT.inclusion (P (k + 1) t x) = P k t (hT.inclusion x) ∧
        hT.inclusion (U (k + 1) t x) = U k t (hT.inclusion x)) ∧
      ∀ k t x, P k t (As k t x) + U k t (hT.inclusion x) = x)
    (hM₁ : ∃ M₁ : ℝ →ᵇ (Completion S →L[ℝ] Completion S),
      ∀ t, HasDerivAt (As m) (w t • M₁ t) t)
    (hE : ∃ E : ℝ →ᵇ (Completion S →L[ℝ] Completion S),
      ∀ t, HasDerivAt (As (m + 1)) (w t • E t) t) :
    ∃ Am M₁ E P P₁ U U₁ : ℝ →ᵇ (Completion S →L[ℝ] Completion S),
      (∀ t, HasDerivAt Am (w t • M₁ t) t) ∧
      (∀ t x, M₁ t (hT.inclusion x) = hT.inclusion (E t x)) ∧
      (∀ t x, hT.inclusion (P t x) = P₁ t (hT.inclusion x)) ∧
      (∀ t x, hT.inclusion (U t x) = U₁ t (hT.inclusion x)) ∧
      (∀ t x, P₁ t (Am t x) + U₁ t (hT.inclusion x) = x) ∧
      ∀ (p : weakGraph toCompletion A' 0) t, HasDerivAt (fun s => hT.inclusion (p.1.2 s))
        (hT.inclusion (p.1.1 t) - Am t (p.1.2 t)) t := by
  obtain ⟨P, U, hbd, hincl, hleft⟩ := hpar
  obtain ⟨M₁, hM₁⟩ := hM₁
  obtain ⟨E, hE⟩ := hE
  obtain ⟨CA, hCA⟩ := hbdd.exists_bound
  choose C hC using fun k => (hbd k).1.exists_bound
  choose C' hC' using fun k => (hbd k).2.exists_bound
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup (As m) hord.1 CA hCA, M₁, E,
    BoundedContinuousFunction.ofNormedAddCommGroup (P (m + 1)) (hbd _).1.continuous _ (hC _),
    BoundedContinuousFunction.ofNormedAddCommGroup (P m) (hbd _).1.continuous _ (hC _),
    BoundedContinuousFunction.ofNormedAddCommGroup (U (m + 1)) (hbd _).2.continuous _ (hC' _),
    BoundedContinuousFunction.ofNormedAddCommGroup (U m) (hbd _).2.continuous _ (hC' _),
    hM₁, fun t x => inclusion_orderPath_deriv hT
      (inclusion_orderPath_comm hT (hemb m) (hemb (m + 1))) (hw t) (hM₁ t) (hE t) x,
    fun t x => (hincl m t x).1, fun t x => (hincl m t x).2, fun t x => hleft m t x,
    hasDerivAt_inclusion_of_mem_weakGraph_order hT hA hord.1 hord.2 hA'⟩

end Scale

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (F : ℝ → OrientedFrame o)
  (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) {a : ℝ} (ha : 0 ≤ a)
  (hFc : ∀ t, F t = F (max (-a) (min a t)))

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
include ha hFc in
/-- The frames are constant beyond the interval. -/
theorem frame_eq_ends : (∀ t, a ≤ t → F t = F a) ∧ ∀ t, t ≤ -a → F t = F (-a) :=
  ⟨fun t ht => by rw [hFc t, min_eq_left ht, max_eq_right (by linarith)],
    fun t ht => by rw [hFc t, min_eq_right (by linarith), max_eq_left ht]⟩

/-- The operators between the orders on fields. -/
theorem negOrder_embed (k : ℕ) (t : ℝ) (u : PairFields e) :
    (-orderHessian e (F t) k) ((trivialScale e).embed (k + 1) u) =
      (trivialScale e).embed k (-frameHessian e (F t) u) := by
  rw [_root_.neg_apply, orderHessian_embed, map_neg]

include hF in
/-- They are operators between the orders of the moving Hessian. -/
theorem isOrderPath_negOrder (k : ℕ) : IsOrderPath toCompletion (movingHessian e F)
    (trivialScale e).inclusion k fun t => -orderHessian e (F t) k :=
  ⟨(contDiff_orderHessian F hF k).continuous.neg, fun t x φ => by
    simp only [movingHessian, _root_.neg_apply, map_neg, LinearMap.neg_apply,
      LinearMap.comp_apply, inner_neg_left, inner_neg_right, inner_inclusion_orderHessian]⟩

include hF ha hFc in
/-- They are bounded. -/
theorem isBddSmooth_negOrder (k : ℕ) :
    IsBddSmooth 0 fun t => -orderHessian e (F t) k := by
  obtain ⟨hp, hm⟩ := frame_eq_ends F ha hFc
  simpa using (isBddSmooth_orderHessian F hF hm hp k 0).map (-ContinuousLinearMap.id ℝ _)

variable {w μ : ℝ →ᵇ ℝ} (hwt : ∀ t, 0 < w t)

include hF ha hFc hwt in
/-- The derivative between two orders, divided by the weight. -/
theorem exists_orderDerivPath (k : ℕ) : ∃ D : ℝ →ᵇ
      (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
    ∀ t, HasDerivAt (fun s => -orderHessian e (F s) k) (w t • D t) t := by
  obtain ⟨hp, hm⟩ := frame_eq_ends F ha hFc
  have hs := (contDiff_orderHessian F hF k).neg
  set g := fun t => (w t)⁻¹ • deriv (fun s => -orderHessian e (F s) k) t
  have hgc : Continuous g :=
    (w.continuous.inv₀ fun t => (hwt t).ne').smul (contDiff_infty_iff_deriv.1 hs).2.continuous
  have hflat : ∀ {U : Set ℝ} {c : ℝ} t, U ∈ 𝓝 t → (∀ s ∈ U, F s = F c) → g t = 0 := by
    intro U c t hU h
    simp only [g]
    rw [(eventuallyEq_of_mem hU (g := fun _ => -orderHessian e (F c) k)
      fun s hs => by simp only [h s hs]).deriv_eq, deriv_const, smul_zero]
  obtain ⟨C, hC⟩ := exists_bound_of_constant_ends (p := 0) (q := 0) hgc
    (fun t ht => hflat t (Iio_mem_nhds ht) fun s hs => hm s hs.le)
    fun t ht => hflat t (Ioi_mem_nhds ht) fun s hs => hp s hs.le
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup g hgc C hC, fun t => ?_⟩
  refine ((hs.differentiable (by simp)) t).hasDerivAt.congr_deriv ?_
  simp only [g, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  rw [smul_inv_smul₀ (hwt t).ne']

variable (hwi : Integrable w) (hμ : ∀ t, HasDerivAt w (w t * μ t) t)
  (hw0 : Tendsto w (cocompact ℝ) (𝓝 0))
  {J : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
  (hJ : ∀ f t, J f t = ∫ s in Iic t, w s • f s) (m : ℕ)

include hF ha hFc hwt in
/-- The data of the primitive in the order `m + 1`. -/
theorem exists_orderPrimitiveData :
    ∃ Am M₁ D P P₁ U U₁ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ t, HasDerivAt Am (w t • M₁ t) t) ∧
      (∀ t x, M₁ t ((trivialScale e).inclusion x) = (trivialScale e).inclusion (D t x)) ∧
      (∀ t x, (trivialScale e).inclusion (P t x) = P₁ t ((trivialScale e).inclusion x)) ∧
      (∀ t x, (trivialScale e).inclusion (U t x) = U₁ t ((trivialScale e).inclusion x)) ∧
      (∀ t x, P₁ t (Am t x) + U₁ t ((trivialScale e).inclusion x) = x) ∧
      ∀ (p : weakGraph toCompletion (movingOrderHessian e F (m + 1)) 0) t,
        HasDerivAt (fun s => (trivialScale e).inclusion (p.1.2 s))
          ((trivialScale e).inclusion (p.1.1 t) - Am t (p.1.2 t)) t :=
  exists_scaleData (trivialScale e) (D := fun t => -(frameHessian e (F t)))
    (A := movingHessian e F) (w := w) (fun t => (hwt t).ne') m
    (fun t => by rw [movingHessian, LinearMap.comp_neg]) (fun t => by rw [movingOrderHessian])
    (As := fun k t => -orderHessian e (F t) k) (negOrder_embed F)
    (isOrderPath_negOrder F hF m) (isBddSmooth_negOrder F hF ha hFc m)
    (exists_frameParametrix F hF hFc (negOrder_embed F)
      fun k => (contDiff_orderHessian F hF k).continuous.neg)
    (exists_orderDerivPath F hF ha hFc hwt m) (exists_orderDerivPath F hF ha hFc hwt (m + 1))

include hF ha hFc hwt hwi hμ hw0 hJ in
/-- **The gain of one order** of the primitive. -/
theorem exists_orderPrimitive_moving :
    ∃ η : weakGraph toCompletion (movingOrderHessian e F (m + 1)) 0 →L[ℝ]
      (ℝ →ᵇ Completion (PairFields e)),
      ∀ p t, (trivialScale e).inclusion (η p t) = J p.1.2 t :=
  exists_orderPrimitive_weakGraph (i := toCompletion)
    (A := movingOrderHessian e F (m + 1)) hwi hJ hμ hw0
    (exists_orderPrimitiveData F hF ha hFc hwt m)

include hF ha hFc in
/-- A coefficient vanishing at both ends makes the solution a compact term. -/
theorem isCompactOperator_mulOp_movingSolution
    (g : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
    (hg : ∀ c > 0, ∃ b, ∀ t, b ≤ |t| → ‖g t‖ ≤ c) :
    IsCompactOperator (mulOp g ∘L ContinuousLinearMap.snd ℝ _ _ ∘L
      (weakGraph toCompletion (movingOrderHessian e F (m + 1)) 0).subtypeL) := by
  have hFp := (frame_eq_ends F ha hFc).1
  have hFm := (frame_eq_ends F ha hFc).2
  have hAsp := isOrderPath_negOrder F hF
  refine isCompactOperator_mulOp_solution (i := toCompletion) (A := movingHessian e F) (a := a)
    (p := m + 1) (R₀ := (trivialScale e).inclusion) Completion.denseRange_coe
    (inner_movingHessian F) (hAsp 0).1 (fun t x φ => by simpa using (hAsp 0).2 t x φ)
    (fun t ht => by simp only [movingHessian, hFp t ht])
    (fun t ht => by simp only [movingHessian, hFm t ht])
    (exists_eigenScale_movingHessian F)
    (.inr ⟨⟨_, by simpa using hAsp m⟩, _, hAsp (m + 1)⟩)
    ((trivialScale e).injective_inclusion_pow _)
    (f := graphMap toCompletion (movingOrderHessian e F (m + 1)) 0) (fun p => ?_) g hg
  exact isWeakPath_of_mem_weakGraph_order (trivialScale e)
    (D := fun t => -(frameHessian e (F t))) (A := movingHessian e F)
    (fun t => by rw [movingHessian, LinearMap.comp_neg]) (fun t => by rw [movingOrderHessian]) p

include hF ha hFc hwt hwi hμ hw0 hJ in
/-- **The Fredholm property.**  With a term of order zero which is Fredholm in order zero and any
bounded term applied to the primitive one order higher, the moving equation in an order is
Fredholm on the pairs. -/
theorem isFredholm_moving_add_primitive
    [CompleteSpace (weakGraph toCompletion (movingOrderHessian e F (m + 1)) 0)]
    {B N : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : ∀ t x, ((trivialScale e).inclusion ^ (m + 1)) (N t x) =
      B t (((trivialScale e).inclusion ^ (m + 1)) x))
    [FiniteDimensional ℝ (pathSolutions toCompletion (movingHessian e F) B)]
    [FiniteDimensional ℝ ((ℝ →ᵇ Completion (PairFields e)) ⧸
      pathRightHandSides toCompletion (movingHessian e F) B)]
    (k : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
    {η : weakGraph toCompletion (movingOrderHessian e F (m + 1)) 0 →L[ℝ]
      (ℝ →ᵇ Completion (PairFields e))}
    (hη : ∀ p t, (trivialScale e).inclusion (η p t) = J p.1.2 t) :
    (graphMap toCompletion (movingOrderHessian e F (m + 1)) 0 +
      mulOp N ∘L (ContinuousLinearMap.snd ℝ _ _ ∘L Submodule.subtypeL _) +
      mulOp k ∘L η).IsFredholm :=
  isFredholm_weakGraph_add_primitive (i := toCompletion)
    (A := movingOrderHessian e F (m + 1)) hwi hJ hμ hw0
    (exists_orderPrimitiveData F hF ha hFc hwt m)
    (by simpa using (trivialScale e).injective_inclusion_pow 1)
    (fun g hg => isCompactOperator_mulOp_movingSolution F hF ha hFc m g hg) N k
    (finiteDimensional_movingOrderHessian F hF ha hFc (n := m + 1) (B := B) (B' := N) hB) hη

end FarTopology.InstantonClosed.Cylinder

end
