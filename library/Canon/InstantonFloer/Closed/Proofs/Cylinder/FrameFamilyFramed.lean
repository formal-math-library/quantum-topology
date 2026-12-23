/-
Framings stay framings along families of moving operators whose frames vary with the parameter.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameFamilyLifts
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameFamilyOrders
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingReadingOnto
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingComplexOperator
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.BorderedNear

/-!
# Framings along families of frames

Let moving operators depend on a parameter through frames, smooth in parameters, that rest at two
fixed frames outside one interval, and through terms whose lifts to the orders are continuous, with
the same gaps at the ends.  The moving Hessians are continuous from one order to the one below, and
bounded solutions gain an order with one constant, so near a framed member the bordered solutions
are near its own.  As the index is that of the ends, every framing stays one nearby, with solutions
continuous in the parameter.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_borderedBound_frames`: the solutions nearby.
* `FarTopology.InstantonClosed.Cylinder.eventually_isFraming_frames`: framings stay framings.
* `FarTopology.InstantonClosed.Cylinder.exists_mem_nhds_isContinuousFraming_frames`: with
  continuous solutions.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

/-- A bound by the difference of two data bounds by their sum. -/
theorem le_mul_add_of_sub_le {C c a d f v p : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (hf : 0 ≤ f)
    (hv : 0 ≤ v) (hp : 0 ≤ p) (hd : d ≤ f + c * p) (ha : a ≤ C * (d + v)) :
    a ≤ C * (1 + c) * (f + v + p) := by
  rw [mul_assoc]
  refine ha.trans (mul_le_mul_of_nonneg_left ?_ hC)
  nlinarith [mul_nonneg hc hf, mul_nonneg hc hv]

/-- A point within every multiple of a bound of another is that point. -/
theorem eq_of_forall_norm_sub_le {E : Type*} [NormedAddCommGroup E] {x y : E} {s : ℝ}
    (h : ∀ ε > 0, ‖x - y‖ ≤ ε * s) : x = y := by
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun δ hδ => ?_))
  have hs := h (δ / (|s| + 1)) (by positivity)
  refine hs.trans ?_
  rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [le_abs_self s]

/-- Solutions near one operator of continuous data, relative to a continuous size, are
continuous. -/
theorem continuousWithinAt_of_forall_norm_sub_le {Z E F : Type*} [TopologicalSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : F →L[ℝ] E) {w : Z → E} {d : Z → F} {c : Z → ℝ} {V : Set Z} {z₁ : Z} (hz₁ : z₁ ∈ V)
    (hd : ContinuousAt d z₁) (hc : ContinuousAt c z₁)
    (h : ∀ ε > 0, ∀ᶠ z in 𝓝 z₁, z ∈ V → ‖w z - G (d z)‖ ≤ ε * c z) :
    ContinuousWithinAt w V z₁ := by
  have heq : w z₁ = G (d z₁) :=
    eq_of_forall_norm_sub_le fun ε hε => (h ε hε).self_of_nhds hz₁
  show Tendsto w _ (𝓝 (w z₁))
  rw [heq]
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  have hd' := Metric.tendsto_nhds.1 (G.continuous.continuousAt.comp hd) (δ / 2) (half_pos hδ)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (h (δ / (2 * (|c z₁| + 1))) (by positivity)),
    eventually_nhdsWithin_of_eventually_nhds hd',
    eventually_nhdsWithin_of_eventually_nhds (hc.eventually (Iic_mem_nhds
      ((le_abs_self (c z₁)).trans_lt (lt_add_one _)))), self_mem_nhdsWithin] with z h1 h2 h3 hz
  rw [dist_eq_norm] at h2 ⊢
  have h4 : ‖w z - G (d z)‖ ≤ δ / 2 := by
    refine (h1 hz).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg (c z₁)]
  simp only [Function.comp_apply] at h2
  linarith [norm_sub_le_norm_sub_add_norm_sub (w z) (G (d z)) (G (d z₁))]

/-- The equation in an order with the term moved to the right hand side. -/
theorem isWeakPath_inclusion_sub {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : End ℝ S} (hT : SolvableOperator T) {n : ℕ} {D : ℝ → End ℝ S}
    {B B' : ℝ → Completion S →L[ℝ] Completion S}
    (hB : ∀ t x, (hT.inclusion ^ n) (B' t x) = B t ((hT.inclusion ^ n) x))
    {f : ℝ → Completion S} {v : ℝ → Completion S}
    (h : IsWeakPath toCompletion (fun t => orderOperator hT n (D t)) B' f v) :
    IsWeakPath toCompletion (fun t => toCompletion ∘ₗ D t) 0
      (fun t => (hT.inclusion ^ n) (f t - B' t (v t))) fun t => (hT.inclusion ^ n) (v t) := by
  have h' := ((isWeakPath_orderOperator_iff hT hB).1 h).change 0
  convert h' using 1
  funext t
  rw [map_sub, hB]
  simp [sub_eq_add_neg]

/-- Lifts less a function of the time, in two orders, carried one to the other. -/
theorem exists_lifts_sub_rate_succ {H Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [TopologicalSpace Z] {ι : H →L[ℝ] H} {n : ℕ} (hι : Function.Injective (ι ^ n : H →L[ℝ] H))
    {B Bn BN : Z → ℝ →ᵇ (H →L[ℝ] H)} (hBn : Continuous Bn) (hBN : Continuous BN)
    (hl : ∀ z t x, (ι ^ n) (Bn z t x) = B z t ((ι ^ n) x))
    (hl' : ∀ z t x, (ι ^ (n + 1)) (BN z t x) = B z t ((ι ^ (n + 1)) x)) {c : ℝ → ℝ}
    (hc : Continuous c) {C : ℝ} (hC : ∀ t, |c t| ≤ C) :
    ∃ B' BN' Bw : Z → ℝ →ᵇ (H →L[ℝ] H), Continuous B' ∧ Continuous BN' ∧
      (∀ z t, Bw z t = B z t - c t • ContinuousLinearMap.id ℝ H) ∧
      (∀ z t x, (ι ^ n) (B' z t x) =
        (B z t - c t • ContinuousLinearMap.id ℝ H) ((ι ^ n) x)) ∧
      ∀ z t x, ι (BN' z t x) = B' z t (ι x) := by
  obtain ⟨B', Bw, hB'c, hBw, hB'⟩ := exists_lifts_sub_rate hBn hl hc hC
  obtain ⟨BN', -, hBN'c, -, hBN'⟩ := exists_lifts_sub_rate hBN hl' hc hC
  refine ⟨B', BN', Bw, hB'c, hBN'c, hBw, hB', fun z t x => hι ?_⟩
  rw [hB', ← mul_apply_eq_comp, ← mul_apply_eq_comp (ι ^ n), ← pow_succ]
  exact hBN' z t x

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {F : P → ℝ → OrientedFrame o}
  (hF : ∀ i j, ContMDiff (𝓘(ℝ, P × ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
    fun q : (P × ℝ) × M => e.transition (F q.1.1 q.1.2) q.2 i j)
  {ep em : OrientedFrame o} {a : ℝ} (hFp : ∀ q t, a ≤ t → F q t = ep)
  (hFm : ∀ q t, t ≤ -a → F q t = em) {γ : ℝ} (hγ : 0 < γ)

include hF hFp hFm in
omit [ConnectedSpace M] [FiniteDimensional ℝ P] in
/-- **The gain of one order** near a parameter, with one constant, in the equation of an order. -/
theorem exists_gain_movingOrderHessian (n : ℕ) (q₀ : P) (β : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ q in 𝓝 q₀,
      ∀ Bw Bn BN : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ t x, ((trivialScale e).inclusion ^ n) (Bn t x) =
        Bw t (((trivialScale e).inclusion ^ n) x)) →
      (∀ t x, (trivialScale e).inclusion (BN t x) = Bn t ((trivialScale e).inclusion x)) →
      ‖Bn‖ ≤ β → ‖BN‖ ≤ β → ∀ f v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (movingOrderHessian e (F q) n) Bn
        ⇑(mulOp (BoundedContinuousFunction.const ℝ (trivialScale e).inclusion) f) v →
      ∃ v' : ℝ →ᵇ Completion (PairFields e),
        (∀ t, (trivialScale e).inclusion (v' t) = v t) ∧ ‖v'‖ ≤ C * (‖f‖ + ‖v‖) := by
  obtain ⟨W, hW, hall⟩ := exists_lift_movingHessian_bound (e := e) F hF (a := a)
    (fun q t ht => (hFp q t ht).trans (hFp q a le_rfl).symm)
    (fun q t ht => (hFm q t ht).trans (hFm q (-a) le_rfl).symm) q₀ n 1
  obtain ⟨C, hC⟩ := hall β
  refine ⟨max C 0, le_max_right _ _,
    Filter.mem_of_superset hW fun q hq Bw Bn BN hn hN hbn hbN f v hv => ?_⟩
  have h0 := isWeakPath_inclusion_sub (trivialScale e) hn hv
  rw [show (fun t => toCompletion ∘ₗ (-(frameHessian e (F q t)))) = movingHessian e (F q) from
    funext fun t => by rw [movingHessian, LinearMap.comp_neg]] at h0
  obtain ⟨v', hv', hb⟩ := hC q hq Bn BN hbn hbN
    (fun t x => by rw [pow_one]; exact hN t x) f v
    (by simpa only [pow_one, mulOp_apply, BoundedContinuousFunction.const_apply] using h0)
  exact ⟨v', fun t => by simpa only [pow_one] using hv' t,
    hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩

omit [FiniteDimensional ℝ P] [ConnectedSpace M] in
/-- The moving Hessian as a map from one order to the one below is that of the order, weakly. -/
theorem inner_orderHessian_movingOrderHessian (G : ℝ → OrientedFrame o) (n : ℕ) (t : ℝ)
    (y : Completion (PairFields e)) (φ : PairFields e) :
    ⟪-orderHessian e (G t) n y, toCompletion φ⟫ =
      ⟪(trivialScale e).inclusion y, movingOrderHessian e G n t φ⟫ := by
  rw [movingOrderHessian, orderOperator_eq_inclusion]
  have h := inner_inclusion_orderHessian e (G t) n y (((trivialScale e).shiftEquiv ^ n) φ)
  rw [pow_succ, mul_apply_eq_comp, inner_inclusion_pow, inner_inclusion_pow,
    show ((trivialScale e).inclusion ^ n) (toCompletion (((trivialScale e).shiftEquiv ^ n) φ)) =
      toCompletion φ from inclusion_pow_embed_self _ n φ] at h
  simp only [LinearMap.neg_apply, map_neg, inner_neg_left, inner_neg_right, neg_inj]
  exact h

include hF in
omit [ConnectedSpace M] [FiniteDimensional ℝ P] in
/-- The moving Hessians of the family are relatively continuous. -/
theorem eventually_norm_movingHessian_family_le (z : P × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 z, ∀ φ, ‖movingHessian e (F y.1) y.2 φ - movingHessian e (F z.1) z.2 φ‖ ≤
      ε * (‖movingHessian e (F z.1) z.2 φ‖ + ‖toCompletion φ‖) := by
  filter_upwards [eventually_norm_frameHessian_sub_le (fun z : P × ℝ => F z.1 z.2) hF z hε]
    with y hy φ
  simp only [movingHessian, LinearMap.neg_apply, LinearMap.comp_apply, neg_sub_neg, norm_neg,
    toCompletion_apply, ← Completion.coe_sub, Completion.norm_coe]
  rw [norm_sub_rev]
  exact hy φ

include hF hFp hFm in
omit [ConnectedSpace M] in
/-- **The index is that of the ends**: two members of the family with terms of the same limits
have one index. -/
theorem pathIndex_eq_of_members (q₀ q : P) (ha : 0 ≤ a)
    {B B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    {Gp Gm : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    (hGp : IsEndOperator toCompletion (movingHessian e (F q₀) a) Bp Gp)
    (hGm : IsEndOperator toCompletion (movingHessian e (F q₀) (-a)) Bm Gm)
    (hBp : Tendsto B atTop (𝓝 Bp)) (hBm : Tendsto B atBot (𝓝 Bm))
    (hBp₀ : Tendsto B₀ atTop (𝓝 Bp)) (hBm₀ : Tendsto B₀ atBot (𝓝 Bm)) :
    pathIndex toCompletion (movingHessian e (F q)) B =
      pathIndex toCompletion (movingHessian e (F q₀)) B₀ := by
  have : ProperSpace P := FiniteDimensional.proper_real P
  have hAp : ∀ σ t, a ≤ t → movingHessian e (F σ) t = movingHessian e (F q₀) a := fun σ t ht => by
    rw [movingHessian, movingHessian, hFp σ t ht, hFp q₀ a le_rfl]
  have hAm : ∀ σ t, t ≤ -a → movingHessian e (F σ) t = movingHessian e (F q₀) (-a) :=
    fun σ t ht => by
    rw [movingHessian, movingHessian, hFm σ t ht, hFm q₀ (-a) le_rfl]
  exact pathIndex_eq_of_family (A := fun z : P × ℝ => movingHessian e (F z.1) z.2)
    (fun z => inner_movingHessian (F z.1) z.2)
    (fun z ε hε => eventually_norm_movingHessian_family_le hF z hε)
    (fun z => exists_eigenBasis_movingHessian (F z.1) z.2) ha hAp hAm hGp hGm hBp hBm hBp₀ hBm₀
    q q₀

/-- The gain of an order for bordered equations. -/
theorem eventually_gain_bordered {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {i : S →ₗ[ℝ] H} {ι : H →L[ℝ] H} {n : ℕ} {l : Filter X} {A : X → ℝ → S →ₗ[ℝ] H}
    {Bw Bn BN : X → ℝ →ᵇ (H →L[ℝ] H)} {Ψ Ψ' : X → Y →L[ℝ] ℝ →ᵇ H} {C c : ℝ} (hC : 0 ≤ C)
    (hc : 0 ≤ c) (hgain : ∀ᶠ x in l, ∀ Bw' Bn' BN' : ℝ →ᵇ (H →L[ℝ] H),
      (∀ t y, (ι ^ n) (Bn' t y) = Bw' t ((ι ^ n) y)) →
      (∀ t y, ι (BN' t y) = Bn' t (ι y)) → ‖Bn'‖ ≤ c → ‖BN'‖ ≤ c → ∀ f v : ℝ →ᵇ H,
      IsWeakPath i (A x) Bn' ⇑(mulOp (BoundedContinuousFunction.const ℝ ι) f) v →
      ∃ v' : ℝ →ᵇ H, (∀ t, ι (v' t) = v t) ∧ ‖v'‖ ≤ C * (‖f‖ + ‖v‖))
    (hbound : ∀ᶠ x in l, ‖Bn x‖ ≤ c ∧ ‖BN x‖ ≤ c ∧ ‖Ψ' x‖ ≤ c)
    (hn : ∀ x t y, (ι ^ n) (Bn x t y) = Bw x t ((ι ^ n) y))
    (hN : ∀ x t y, ι (BN x t y) = Bn x t (ι y))
    (hΨ : ∀ x p, Ψ x p = mulOp (BoundedContinuousFunction.const ℝ ι) (Ψ' x p)) :
    ∀ᶠ x in l, ∀ (f' v : ℝ →ᵇ H) p,
      IsWeakPath i (A x) (Bn x) ⇑(mulOp (BoundedContinuousFunction.const ℝ ι) f' - Ψ x p) v →
      ∃ v' : ℝ →ᵇ H, (∀ t, ι (v' t) = v t) ∧
        ‖v'‖ ≤ C * (1 + c) * (‖f'‖ + ‖v‖ + ‖p‖) := by
  filter_upwards [hgain, hbound] with x hx hcx f' v p hv
  rw [hΨ, ← map_sub] at hv
  obtain ⟨v', hv', hb⟩ := hx (Bw x) (Bn x) (BN x) (hn x) (hN x) hcx.1 hcx.2.1 _ v hv
  exact ⟨v', hv', le_mul_add_of_sub_le hC hc (norm_nonneg f') (norm_nonneg v) (norm_nonneg p)
    ((norm_sub_le _ _).trans (add_le_add le_rfl (((Ψ' x).le_opNorm p).trans
      (mul_le_mul_of_nonneg_right hcx.2.2 (norm_nonneg p))))) hb⟩

omit [FiniteDimensional ℝ P] [ConnectedSpace M] [T2Space M] in
/-- A gap of an end is that of every member there. -/
theorem isEndGap_movingHessian_member {G : ℝ → OrientedFrame o} {f : OrientedFrame o} {t : ℝ}
    (h : G t = f) {X : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {μ : ℝ}
    (hgap : IsEndGap toCompletion (movingHessian e (fun _ => f) 0) X μ) :
    IsEndGap toCompletion (movingHessian e G t) X μ := by
  rw [movingHessian, h]
  exact hgap

variable {Z : Type*} [TopologicalSpace Z] {r : Z → P} (hr : Continuous r)
  {K : Z → ℝ → End ℝ (PairFields e)}
  {B : Z → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {D : Z → PairPath M → PairPath M} (hD : ∀ z, IsMovingOperator e (F (r z)) (K z) (D z))
  (hK : ∀ z, IsZeroOrderPath isConnection_trivial (K z) (B z))
  (hlift : ∀ n, 2 ≤ n →
    ∃ Bn : Z → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      Continuous Bn ∧ ∀ z t x, ((solvableOperator_extendedHessianEnd (e := e)
          isConnection_trivial).inclusion ^ n) (Bn z t x) =
        B z t (((solvableOperator_extendedHessianEnd (e := e)
          isConnection_trivial).inclusion ^ n) x))
  {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {μ : ℝ}
  (hlim : ∀ z, ∃ κ > 0, ∃ C, (∀ t, 0 ≤ t → ‖B z t - Bp‖ ≤ C * Real.exp (-κ * t)) ∧
    ∀ t, t ≤ 0 → ‖B z t - Bm‖ ≤ C * Real.exp (κ * t))
  (hp : IsEndGap toCompletion (movingHessian e (fun _ => ep) 0) Bp μ)
  (hm : IsEndGap toCompletion (movingHessian e (fun _ => em) 0)
    (Bm - γ • ContinuousLinearMap.id ℝ (Completion (PairFields e))) γ)

include hF hFp hFm hr hD hK hlift hlim hp hm

-- the operators between two orders of the completion unfold slowly
set_option maxHeartbeats 400000 in
/-- **The solutions nearby.**  In an order in which the evaluations are bounded the bordered
solutions of the members near a framed one are near one operator of the data, relative to the data
in the next order. -/
theorem exists_borderedBound_frames (ha : 0 ≤ a) {n : ℕ} (hn : 2 ≤ n)
    (heval : ∀ f ∈ evalForms M, ∃ (t : ℝ) (ℓ : Completion (PairFields e) →L[ℝ] ℝ),
      ∀ u : smoothPaths M, f u = ℓ ((solvableOperator_extendedHessianEnd (e := e)
        isConnection_trivial).embed n (smoothField e u t)))
    {z₀ : Z} {g : Border (PairPath M) (PairPath M)}
    (hg : g.IsFraming (D z₀) (orientationSubmodule e) (orientationSubmodule e) (evalForms M)) :
    ∃ G : (ℝ →ᵇ Completion (PairFields e)) × (Fin g.n → ℝ) →L[ℝ]
        (ℝ →ᵇ Completion (PairFields e)) × (Fin g.m → ℝ),
      ∀ ε > 0, ∀ᶠ z in 𝓝 z₀, ∀ (f u : orientationSubmodule e) p y,
        Border.extend (D z) g.ψ g.Q g.M ((u : PairPath M), p) = ((f : PairPath M), y) →
        ‖(familyReading F hF hFp hFm hγ (r z) n u, p) -
            G (familyReading F hF hFp hFm hγ (r z) n f, y)‖ ≤
          ε * (‖familyReading F hF hFp hFm hγ (r z) (n + 1) f‖ + ‖y‖) := by
  have hs : ∀ q i j, IsSmoothFamily fun t x => e.transition (F q t) x i j := fun q i j =>
    isSmoothFamily_member (F := fun q t x => e.transition (F q t) x i j) (hF i j) q
  have hl : ∀ q t, t ≤ -a → F q t = F q (-a) := fun q t ht =>
    (hFm q t ht).trans (hFm q (-a) le_rfl).symm
  have hh : ∀ q t, a ≤ t → F q t = F q a := fun q t ht => (hFp q t ht).trans (hFp q a le_rfl).symm
  have hpq := fun q => isEndGap_movingHessian_member (hFp q a le_rfl) hp
  have hmq := fun q => isEndGap_movingHessian_member (hFm q (-a) le_rfl) hm
  obtain ⟨Bn, hBn, hBnl⟩ := hlift n hn
  obtain ⟨BN, hBN, hBNl⟩ := hlift (n + 1) (by omega)
  obtain ⟨Cd, hCd⟩ := (isBddSmooth_deriv_weightExponent γ 0 0).exists_bound
  obtain ⟨B', BN', Bw, hB'c, hBN'c, hBw, hB', hnext⟩ := exists_lifts_sub_rate_succ
    ((trivialScale e).injective_inclusion_pow n) hBn hBN hBnl hBNl
    (isBddSmooth_deriv_weightExponent γ 0 0).continuous fun t => hCd t
  obtain ⟨Ψ, Ψ', Q, hΨc, hΨ'c, hQc, hΨ, hΨ', hQ⟩ :=
    exists_borderReading_family F hF hFp hFm hγ hn heval hg.1 hg.2.1
  obtain ⟨κ, hκ, C₀, hKp, hKm⟩ := hlim z₀
  obtain ⟨G, hG⟩ := (hD z₀).exists_borderedSolution (hs _) (hl _) (hh _) hγ (hB' z₀) hκ hKp hKm
    (hpq _) (hmq _) (hBw z₀) (hK z₀) ha hg (hQ (r z₀)) (hΨ (r z₀))
  obtain ⟨c, hc0, hc⟩ : ∃ c, 0 ≤ c ∧ ∀ᶠ z in 𝓝 z₀,
      ‖B' z‖ ≤ c ∧ ‖BN' z‖ ≤ c ∧ ‖Ψ' (r z)‖ ≤ c := by
    refine ⟨‖B' z₀‖ + ‖BN' z₀‖ + ‖Ψ' (r z₀)‖ + 1, by positivity, ?_⟩
    have h : Tendsto (fun z => ‖B' z‖ + ‖BN' z‖ + ‖Ψ' (r z)‖) (𝓝 z₀)
        (𝓝 (‖B' z₀‖ + ‖BN' z₀‖ + ‖Ψ' (r z₀)‖)) :=
      ((hB'c.norm.add hBN'c.norm).add (hΨ'c.comp hr).norm).tendsto z₀
    refine (h.eventually (Iic_mem_nhds (lt_add_one _))).mono fun z (hz : _ ≤ _) => ?_
    have h1 := norm_nonneg (B' z)
    have h2 := norm_nonneg (BN' z)
    have h3 := norm_nonneg (Ψ' (r z))
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨C, hC, hgain⟩ := exists_gain_movingOrderHessian hF hFp hFm n (r z₀) c
  refine ⟨G, fun ε hε => ?_⟩
  filter_upwards [eventually_norm_bordered_sub_le
    (R := (trivialScale e).inclusion) (l := 𝓝 z₀)
    (A := fun z => movingOrderHessian e (F (r z)) n) (B := B') (Ψ := fun z => Ψ (r z))
    (Q := fun z => Q (r z)) (M := LinearMap.toContinuousLinearMap g.M.mulVecLin)
    (contDiff_orderHessian (F (r z₀)) (hs _) n).continuous.neg
    (inner_orderHessian_movingOrderHessian (F (r z₀)) n)
    (fun z => (contDiff_orderHessian (F (r z)) (hs _) n).continuous.neg)
    (fun z => inner_orderHessian_movingOrderHessian (F (r z)) n)
    (fun δ hδ => ((hr.tendsto z₀).eventually
      (eventually_norm_orderHessian_sub_le (e := e) F hF (a := a) hh hl n (r z₀) hδ)).mono
      fun z hz t => by simpa only [Pi.neg_apply, neg_sub_neg, norm_sub_rev] using hz t)
    (hB'c.tendsto z₀) ((hΨc.comp hr).tendsto z₀) ((hQc.comp hr).tendsto z₀) hG
    (mul_nonneg hC (add_nonneg zero_le_one hc0))
    (eventually_gain_bordered hC hc0 (hr.tendsto z₀ |>.eventually hgain) (hc.mono fun z hz => hz)
      (fun z t x => (hB' z t x).trans (by rw [hBw])) hnext
      (fun z p => by rw [hΨ, hΨ', mulOp_inclusion_familyReading])) hε] with z hz f u p y he
  rw [← mulOp_inclusion_familyReading F hF hFp hFm hγ (r z) n f]
  obtain ⟨κ, hκ, C₁, hKp, hKm⟩ := hlim z
  rw [Border.extend, Prod.mk.injEq] at he
  have hDu : D z u =
      ((f - ∑ j, p j • (⟨g.ψ j, hg.1 j⟩ : orientationSubmodule e) : orientationSubmodule e) :
        PairPath M) := by
    rw [Submodule.coe_sub, Submodule.coe_sum, eq_sub_iff_add_eq]
    exact he.1
  have hw := ((hD z).movingReading_eq_iff (hs _) (hl _) (hh _) hγ (hB' z) (hK z) hκ hKp hKm
    (hpq _) (hmq _) u _).1 hDu
  refine hz _ _ p y ?_ ((congrArg (· + _) (hQ (r z) u).symm).trans he.2)
  rw [mulOp_inclusion_familyReading, hΨ, ← map_sub]
  exact hw

/-- **Framings stay framings** along the family. -/
theorem eventually_isFraming_frames (ha : 0 ≤ a) {z₀ : Z} {g : Border (PairPath M) (PairPath M)}
    (hg : g.IsFraming (D z₀) (orientationSubmodule e) (orientationSubmodule e) (evalForms M)) :
    ∀ᶠ z in 𝓝 z₀,
      g.IsFraming (D z) (orientationSubmodule e) (orientationSubmodule e) (evalForms M) := by
  have hs : ∀ q i j, IsSmoothFamily fun t x => e.transition (F q t) x i j := fun q i j =>
    isSmoothFamily_member (F := fun q t x => e.transition (F q t) x i j) (hF i j) q
  have hl : ∀ q t, t ≤ -a → F q t = F q (-a) := fun q t ht =>
    (hFm q t ht).trans (hFm q (-a) le_rfl).symm
  have hh : ∀ q t, a ≤ t → F q t = F q a := fun q t ht => (hFp q t ht).trans (hFp q a le_rfl).symm
  have hpq := fun q => isEndGap_movingHessian_member (hFp q a le_rfl) hp
  have hmq := fun q => isEndGap_movingHessian_member (hFm q (-a) le_rfl) hm
  have hγ : 0 < γ := hm.pos
  have hlin : ∀ z, IsLinearMap ℝ fun u : orientationSubmodule e => D z u := fun z =>
    (hD z).isLinearMap orientationSubmodule_le_smoothPaths
  have hmaps : ∀ z, ∀ u ∈ orientationSubmodule e, D z u ∈ orientationSubmodule e := fun z u hu =>
    (exists_movingOrders (hs (r z)) (hl _) (hh _)).elim fun As h =>
      (hD z).maps_orientation (hs _) (hl _) (hh _) h.1 h.2 (hK z) u hu
  obtain ⟨Cd, hCd⟩ := (isBddSmooth_deriv_weightExponent γ 0 0).exists_bound
  have hw : ∀ z, ∃ Bw : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      ∀ t, Bw t = B z t -
        deriv (weightExponent γ 0) t • ContinuousLinearMap.id ℝ (Completion (PairFields e)) :=
    fun z => ⟨B z - scalePath _ (isBddSmooth_deriv_weightExponent γ 0 0).continuous
      (fun t => hCd t) (BoundedContinuousFunction.const ℝ
        (ContinuousLinearMap.id ℝ (Completion (PairFields e)))), fun t => by simp⟩
  choose Bw hBw using hw
  have hindex : ∀ z, (restrictMap (hlin z) (hmaps z)).index =
      pathIndex toCompletion (movingHessian e (F (r z))) (Bw z) := fun z => by
    obtain ⟨κ, hκ, C, hKp, hKm⟩ := hlim z
    exact (hD z).index_orientation (hs _) (hl _) (hh _) hγ hκ hKp hKm (hpq _) (hmq _) (hBw z)
      (hK z) ha (hlin z) (hmaps z)
  obtain ⟨Gp, hGp⟩ := (hpq (r z₀)).exists_end 0 (by simpa using hp.pos)
  obtain ⟨Gm, hGm⟩ := (hmq (r z₀)).exists_end 0 (by simpa using hγ)
  rw [zero_smul, add_zero] at hGp hGm
  have hten : ∀ z, Tendsto (Bw z) atTop (𝓝 Bp) ∧ Tendsto (Bw z) atBot
      (𝓝 (Bm - γ • ContinuousLinearMap.id ℝ (Completion (PairFields e)))) := fun z => by
    obtain ⟨κ, hκ, C, hKp, hKm⟩ := hlim z
    exact tendsto_weightedTerm hκ hKp hKm (hBw z)
  have hconst : ∀ z, (restrictMap (hlin z) (hmaps z)).index = (g.n : ℤ) - g.m := fun z => by
    rw [← (index_eq_of_isFraming (hlin z₀) (hmaps z₀) hg).2.2, hindex, hindex]
    exact pathIndex_eq_of_members hF hFp hFm (r z₀) (r z) ha hGp hGm (hten z).1 (hten z).2
      (hten z₀).1 (hten z₀).2
  obtain ⟨n, hn, heval⟩ := exists_evalForms_embed (e := e) (isConnection_trivial (M := M))
  obtain ⟨G, hG⟩ := exists_borderedBound_frames hF hFp hFm hγ hr hD hK hlift hlim hp hm ha hn
    heval hg
  filter_upwards [hG 1 one_pos] with z hz
  obtain ⟨κ, hκ, C, hKp, hKm⟩ := hlim z
  obtain ⟨b, hb⟩ := (hD z).exists_isFraming_orientation (hs _) (hl _) (hh _) (hpq _) (hmq _)
    (hK z) hκ hKp hKm (hlin z)
  obtain ⟨hfk, hfc, -⟩ := index_eq_of_isFraming (hlin z) (hmaps z) hb
  refine isFraming_of_injective (hlin z) (hmaps z) hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 (hconst z)
    fun u hu p he => ?_
  have h := hz 0 ⟨u, hu⟩ p 0 (he.trans rfl)
  simp only [map_zero, norm_zero, add_zero, mul_zero] at h
  rw [Prod.mk_zero_zero, map_zero, sub_zero, norm_le_zero_iff, Prod.mk_eq_zero] at h
  refine ⟨congrArg Subtype.val (injective_familyReading F hF hFp hFm hγ (r z) n ?_ :
    (⟨u, hu⟩ : orientationSubmodule e) = 0), h.2⟩
  rw [map_zero]
  exact h.1

/-- **Every framing stays one nearby, with continuous solutions.** -/
theorem exists_mem_nhds_isContinuousFraming_frames
    (ha : 0 ≤ a) {z₀ : Z}
    {g : Border (PairPath M) (PairPath M)}
    (hg : g.IsFraming (D z₀) (orientationSubmodule e) (orientationSubmodule e) (evalForms M)) :
    ∃ V ∈ 𝓝 z₀, IsContinuousFraming D (orientationSubmodule e : Set (PairPath M))
      (orientationSubmodule e) (evalForms M) V g := by
  refine ⟨{z | g.IsFraming (D z) (orientationSubmodule e) (orientationSubmodule e) (evalForms M)},
    eventually_isFraming_frames hF hFp hFm hr hD hK hlift hlim hp hm ha hg,
    fun z hz => hz, fun f hf y => ?_⟩
  have hγ : 0 < γ := hm.pos
  obtain ⟨n, hn, heval⟩ := exists_evalForms_embed (e := e) (isConnection_trivial (M := M))
  choose ev ℓ hev using fun q : evalForms M => heval q.1 q.2
  choose Λ hΛc hΛ using fun q : evalForms M =>
    exists_evalForm_familyReading F hF hFp hFm hγ hn (hev q)
  let S := fun z => Border.solve (D z) (orientationSubmodule e : Set (PairPath M)) g.ψ g.Q g.M
    (f, y)
  have hspec : ∀ z, g.IsFraming (D z) (orientationSubmodule e) (orientationSubmodule e)
      (evalForms M) → ∃ u : orientationSubmodule e, (u : PairPath M) = (S z).1 ∧
        Border.extend (D z) g.ψ g.Q g.M ((u : PairPath M), (S z).2) = (f, y) := fun z hz =>
    ⟨⟨(S z).1, (Border.solve_spec (hz.2.2.2.2 f hf y).exists).1⟩, rfl,
      (Border.solve_spec (hz.2.2.2.2 f hf y).exists).2⟩
  choose! v hv hve using hspec
  have key : ∀ z₁, g.IsFraming (D z₁) (orientationSubmodule e) (orientationSubmodule e)
      (evalForms M) →
      ContinuousWithinAt (fun z => (familyReading F hF hFp hFm hγ (r z) n (v z), (S z).2))
        {z | g.IsFraming (D z) (orientationSubmodule e) (orientationSubmodule e) (evalForms M)}
          z₁ := fun z₁ hz₁ => by
    obtain ⟨G, hG⟩ := exists_borderedBound_frames hF hFp hFm hγ hr hD hK hlift hlim hp hm ha hn
      heval hz₁
    obtain ⟨T, hT, hTe⟩ := exists_readingChange F hF hFp hFm hγ hn (r z₁)
    obtain ⟨T', hT', hTe'⟩ :=
      exists_readingChange F hF hFp hFm hγ (n := n + 1) (by omega) (r z₁)
    refine continuousWithinAt_of_forall_norm_sub_le G
      (d := fun z => (T (r z) (familyReading F hF hFp hFm hγ (r z₁) n ⟨f, hf⟩), y))
      (c := fun z => ‖T' (r z) (familyReading F hF hFp hFm hγ (r z₁) (n + 1) ⟨f, hf⟩)‖ + ‖y‖)
      hz₁ (((hT.comp hr).clm_apply continuous_const).prodMk continuous_const).continuousAt
      (((hT'.comp hr).clm_apply continuous_const).norm.add continuous_const).continuousAt
      fun ε hε => (hG ε hε).mono fun z hz hzV => ?_
    rw [← hTe, ← hTe']
    exact hz ⟨f, hf⟩ (v z) (S z).2 y (hve z hzV)
  refine ⟨fun z hz => ((key z hz).snd :
      ContinuousWithinAt (fun z => (S z).2) _ z),
    fun q hq z hz => ?_⟩
  have h1 : ∀ z', g.IsFraming (D z') (orientationSubmodule e) (orientationSubmodule e)
      (evalForms M) →
      q (S z').1 = Λ ⟨q, hq⟩ (r z') (familyReading F hF hFp hFm hγ (r z') n (v z')) := fun z' hz' =>
    (congrArg q (hv z' hz').symm).trans (hΛ ⟨q, hq⟩ (r z') (v z'))
  exact ((((hΛc ⟨q, hq⟩).comp hr).continuousAt.continuousWithinAt).clm_apply
    (key z hz).fst).congr h1 (h1 z hz)

end FarTopology.InstantonClosed.Cylinder

end
