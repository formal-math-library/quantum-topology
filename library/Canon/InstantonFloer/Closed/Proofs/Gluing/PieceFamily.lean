/-
Framings of moving operators stay framings along a family of frames, as pieces with one bound.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.FamilyFieldMap
import Canon.InstantonFloer.Closed.Proofs.Gluing.FrameOrderInverse
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluingPieceFraming
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingSwitchUniform
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BorderedOrders

/-!
# Pieces along a family of frames

Let a family of paths of frames be fixed outside an interval and operators along it be read by
terms which tend to those of one operator.  The moving Hessians of nearby members are far apart
between two orders, but their pairs in order zero differ by small corrections.  So a border which
frames the operator frames those nearby, as pieces for gluing whose bounds, and windows for each
bound on the vectors, are the same for all of them.

## Main results

* `FarTopology.InstantonClosed.eventually_norm_frameChange_le`: changes of frames are near one.
* `FarTopology.InstantonClosed.Cylinder.IsReadOperator.apply_inclusion`: readings in two orders.
* `FarTopology.InstantonClosed.exists_gluingPieces_family`: the pieces.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open SingularInstanton (Border)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {n : ℕ} {d : ℝ}

/-- **A reading in an order is the lift of that in order zero.** -/
theorem Cylinder.IsReadOperator.apply_inclusion {F : ℝ → OrientedFrame o}
    {D : PairPath M → PairPath M}
    {B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (h : IsReadOperator e F 0 d D B) (h' : IsReadOperator e F n d D B') (t : ℝ)
    (x : Completion (PairFields e)) :
    ((trivialScale e).inclusion ^ n) (B' t x) = B t (((trivialScale e).inclusion ^ n) x) := by
  obtain ⟨a, K, B₀, -, hB₀, hD, -, hrel⟩ := h
  obtain ⟨a', K', B₀', -, hB₀', hD', -, hrel'⟩ := h'
  have heq : B₀ = B₀' := BoundedContinuousFunction.ext fun s =>
    SolvableOperator.ext_embed (hT := trivialScale e) (m := 0) fun u => by
      simp only [SolvableOperator.embed_zero, hB₀.apply_coe, hB₀'.apply_coe, hD.term_ext hD']
  rw [hrel', ← heq]
  have h0 := hrel t (((trivialScale e).inclusion ^ n) x)
  simp only [pow_zero, one_apply_eq_self] at h0
  exact h0.symm

variable [ConnectedSpace M]

/-- Changes between two families of frames which agree at a parameter tend to one there. -/
theorem eventually_norm_frameChange_le {F G : ℝ → ℝ → OrientedFrame o}
    (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
    (hG : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (G p.1.1 p.1.2) p.2 a b) {R : ℝ}
    (hFl : ∀ s t, t ≤ -R → F s t = F s (-R)) (hFr : ∀ s t, R ≤ t → F s t = F s R)
    (hGl : ∀ s t, t ≤ -R → G s t = G s (-R)) (hGr : ∀ s t, R ≤ t → G s t = G s R)
    (hn : 2 ≤ n) {s₀ : ℝ} (h₀ : F s₀ = G s₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 s₀, ∀ t (Θ : Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ u : smoothPaths M, Θ ((trivialScale e).embed n (pathPairFields e (F s) u t)) =
        (trivialScale e).embed n (pathPairFields e (G s) u t)) →
      ‖Θ - ContinuousLinearMap.id ℝ _‖ ≤ ε := by
  set Z : ℝ → ℝ → M → imaginaryValues →L[ℝ] imaginaryValues := fun s t x =>
    ((rootDensity e (F s t) x)⁻¹ * rootDensity e (G s t) x) •
      ContinuousLinearMap.id ℝ imaginaryValues
  have hZ : ∀ s, IsSmoothFamily (Z s) := fun s =>
    (((isSmoothFamily_rootDensity (e := e) (F s) (isSmoothFamily_transition_family F hF s)).inv₀
      fun p => (rootDensity_pos e (F s p.1) p.2).ne').mul
        (isSmoothFamily_rootDensity (e := e) (G s) (isSmoothFamily_transition_family G hG s))).smul
      contMDiff_const
  have hZ' : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
      fun p : (ℝ × ℝ) × M => Z p.1.1 p.1.2 p.2 :=
    (((contMDiff_rootDensity_family (fun z : ℝ × ℝ => F z.1 z.2) hF).inv₀
      fun p => (rootDensity_pos e (F p.1.1 p.1.2) p.2).ne').mul
        (contMDiff_rootDensity_family (fun z : ℝ × ℝ => G z.1 z.2) hG)).smul contMDiff_const
  obtain ⟨L, C, -, -, -, hnear, hL⟩ := exists_familyLift (e := e)
    (isConnection_trivial (M := M)) hZ hZ' (R := R)
    (fun s t ht => by simp only [Z, hFl s t ht, hGl s t ht])
    (fun s t ht => by simp only [Z, hFr s t ht, hGr s t ht]) hn s₀
  have hid : ∀ t, L s₀ t = ContinuousLinearMap.id ℝ _ := fun t =>
    SolvableOperator.ext_embed (hT := trivialScale e) (m := n) fun v => by
      rw [hL]
      exact congrArg _ (FrameFields.ext' (funext fun x => by
        simp [Z, h₀, inv_mul_cancel₀ (rootDensity_pos e (G s₀ t) x).ne']))
  filter_upwards [hnear ε hε] with s hs t Θ hΘ
  have hΘL : Θ = L s t := SolvableOperator.ext_embed (hT := trivialScale e) (m := n) fun v => by
    obtain ⟨w, rfl⟩ := (frameFields e (F s t)).surjective v
    let u : smoothPaths M := ⟨_, const_mem_smoothPaths (isSmoothPair_toPair w)⟩
    have hu : pathPairFields e (F s) u t = frameFields e (F s t) w :=
      congrArg (frameFields e (F s t)) (toPair_injective (toPair_smoothField u t))
    rw [← hu, hΘ, hL]
    exact congrArg _ (FrameFields.ext' (funext fun x => by
      simp [Z, pathPairFields_apply, smul_smul,
        mul_inv_cancel_left₀ (rootDensity_pos e (F s t) x).ne']))
  rw [hΘL, ← hid t]
  exact hs t

omit [ConnectedSpace M] in
/-- **Another path of frames, with the functions changed back.** -/
theorem Cylinder.IsBorderReading.change {F₁ F₂ : ℝ → OrientedFrame o}
    {β : Border (PairPath M) (PairPath M)}
    {Ψ : (Fin β.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin β.n → ℝ)}
    (h : IsBorderReading e F₁ n d β Ψ Q)
    {Θ Θ' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hΘ : ∀ (u : smoothPaths M) t, Θ t ((trivialScale e).embed n (pathPairFields e F₁ u t)) =
      (trivialScale e).embed n (pathPairFields e F₂ u t))
    (hΘ' : ∀ (u : smoothPaths M) t, Θ' t ((trivialScale e).embed n (pathPairFields e F₂ u t)) =
      (trivialScale e).embed n (pathPairFields e F₁ u t)) :
    IsBorderReading e F₂ n d β ((mulOp Θ).comp Ψ) (Q.comp (mulOp Θ')) := by
  refine ⟨h.vec_mem, h.vec_weighted, h.forms, fun p u hp t => ?_, fun p => ?_, fun i => ?_⟩
  · simp [h.vec p u hp t, hΘ u t]
  · refine squeeze_zero_norm (fun t => ?_) (by simpa using (h.tail p).norm.const_mul ‖Θ‖)
    exact ((Θ t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (Θ.norm_coe_le_norm t) (norm_nonneg _))
  obtain ⟨t, ℓ, hQ, hu⟩ := h.eval i
  refine ⟨t, ℓ.comp (Θ' t), fun v => by simp [hQ, mulOp_apply], fun u => ?_⟩
  rw [hu, ContinuousLinearMap.comp_apply, map_smul (Θ' t), hΘ']

omit [ConnectedSpace M] in
-- the two orders of the completion unfold slowly
set_option maxHeartbeats 600000 in
/-- The bordered equation in order zero of a bordered equation in an order. -/
theorem exists_auxiliaryOperator {G : ℝ → OrientedFrame o}
    (hG : ∀ a b, IsSmoothFamily fun t x => e.transition (G t) x a b) {D₀ : PairPath M → PairPath M}
    {B₀ B₀' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (h₀ : IsReadOperator e G 0 d D₀ B₀) (h₀' : IsReadOperator e G n d D₀ B₀')
    {Jp : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    (hJp : ∀ f t, Jp f t = ((trivialScale e).inclusion ^ n) (f t))
    {P Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [CompleteSpace Y]
    {Ψ₀ : P →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    {Q₀ : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] Y} {M₀ : P →L[ℝ] Y}
    {S₀ : (ℝ →ᵇ Completion (PairFields e)) × Y →L[ℝ] (ℝ →ᵇ Completion (PairFields e)) × P}
    (hS₀ : IsSolutionOperator toCompletion (movingOrderHessian e G n) B₀' Ψ₀ Q₀ M₀ S₀) :
    ∃ (Qa : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] Y) (Ma : P →L[ℝ] Y)
      (R : (ℝ →ᵇ Completion (PairFields e)) × Y →L[ℝ] (ℝ →ᵇ Completion (PairFields e)) × P),
      IsSolutionOperator toCompletion (movingHessian e G) B₀ (Jp ∘L Ψ₀) Qa Ma R ∧
        ∀ z, Qa (Jp (S₀ (0, z)).1) + Ma (S₀ (0, z)).2 = z := by
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  have hcoe : ∀ f : ℝ →ᵇ Completion (PairFields e),
      ⇑(Jp f) = fun t => (hT.inclusion ^ n) (f t) := fun f => funext (hJp f)
  have hlift₀ := h₀.apply_inclusion h₀'
  obtain ⟨a, K, Bk, hrest, hK, -, ⟨Bp, Bm, κ, C, hκ, hKp, hKm, hgp, hgm⟩, hrel⟩ := id h₀
  obtain ⟨Gp, hGp⟩ := hgp.exists_end 0 (by simpa using hgp.pos)
  obtain ⟨Gm, hGm⟩ := hgm.exists_end 0 (by simpa using hgm.pos)
  rw [zero_smul, add_zero] at hGp hGm
  have hBk : ∀ t, B₀ t = Bk t - d • ContinuousLinearMap.id ℝ _ := fun t =>
    ContinuousLinearMap.ext fun y => by simpa using hrel t y
  have hd : DenseRange (hT.inclusion ^ n : Completion (PairFields e) →L[ℝ] _) :=
    Dense.mono (by rintro _ ⟨u, rfl⟩; exact ⟨_, inclusion_pow_embed_self hT n u⟩)
      Completion.denseRange_coe
  exact exists_auxiliarySolutionOperator (J := hT.inclusion ^ n)
    (Jp := Jp) (A₀ := movingHessian e G) (B₀ := B₀) (c := a) hJp
    hd (hT.injective_inclusion_pow n)
    (fun f v => by rw [hcoe f, hcoe v]; exact isWeakPath_movingOrderHessian_iff hlift₀)
    (fun f v hv => (exists_lift_of_constant_ends G hG (abs_nonneg a) hrest.eq_clamp
      hlift₀ (by rwa [hcoe f] at hv)).imp fun v' h =>
        BoundedContinuousFunction.ext fun t => (hJp v' t).trans (h t))
    hGp hGm (fun t ht => by rw [movingHessian, movingHessian, hrest.right t ht])
    (fun t ht => by rw [movingHessian, movingHessian, hrest.left t ht])
    (fun t _ => exists_window_movingHessian G hG t)
    (fun η hη => (exists_le_of_tendsto_atTop (tendsto_atTop_of_norm_sub_le hκ hKp) η hη).imp
      fun b hb t ht => by rw [hBk, sub_sub_sub_cancel_right]; exact hb t ht)
    (fun η hη => (exists_le_of_tendsto_atBot (tendsto_atBot_of_norm_sub_le hκ hKm) η hη).imp
      fun b hb t ht => by rw [hBk, sub_sub_sub_cancel_right]; exact hb t ht)
    (fun φ => by simpa [movingOrderHessian_zero] using
      continuous_movingOrderHessian e G hG 0 φ) hS₀

section Family

variable (F : ℝ → ℝ → OrientedFrame o)
  (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
  {s₀ R : ℝ} (hFp : ∀ s t, R ≤ t → F s t = F s₀ R) (hFm : ∀ s t, t ≤ -R → F s t = F s₀ (-R))
  {ι : Type*} {l : Filter ι} {r : ι → ℝ} (hr : Tendsto r l (𝓝 s₀))

include hFp hFm in
omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- A family fixed outside an interval rests there. -/
theorem eq_ends_of_fixed (s : ℝ) :
    (∀ t, t ≤ -R → F s t = F s (-R)) ∧ ∀ t, R ≤ t → F s t = F s R :=
  ⟨fun t ht => (hFm s t ht).trans (hFm s (-R) le_rfl).symm,
    fun t ht => (hFp s t ht).trans (hFp s R le_rfl).symm⟩

include hF hFp hFm hr

/-- The readings of a border along the members tend to that along the member at the parameter. -/
theorem exists_borderReadings_family (hn : 2 ≤ n) {β : Border (PairPath M) (PairPath M)}
    {Ψ : (Fin β.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin β.n → ℝ)}
    (hβ : IsBorderReading e (F s₀) n d β Ψ Q) :
    ∃ (Ψx : ι → (Fin β.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e)))
      (Qx : ι → (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin β.n → ℝ)),
      (∀ x, IsBorderReading e (F (r x)) n d β (Ψx x) (Qx x)) ∧
      Tendsto Ψx l (𝓝 Ψ) ∧ Tendsto Qx l (𝓝 Q) ∧
      ∀ η > 0, ∃ T, 0 ≤ T ∧ ∀ᶠ x in l, (∀ q t, t ∉ Icc (-T) T → ‖Ψx x q t‖ ≤ η * ‖q‖) ∧
        ∀ v w : ℝ →ᵇ Completion (PairFields e), (∀ t ∈ Icc (-T) T, v t = w t) →
          Qx x v = Qx x w := by
  have hs := fun s a b => isSmoothFamily_transition_family F hF s a b
  have hm := fun s => (eq_ends_of_fixed F hFp hFm s).1
  have hp := fun s => (eq_ends_of_fixed F hFp hFm s).2
  have hrest : ∀ s, IsRestingPath e (F s) R := fun s => ⟨hs s, hm s, hp s⟩
  choose Θ hΘ hΘi hΘb using fun x => exists_frameChange (n := n) (hrest s₀) (hrest (r x)) hn
  choose Θ' hΘ' hΘ'i hΘ'b using fun x => exists_frameChange (n := n) (hrest (r x)) (hrest s₀) hn
  have hconst : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F s₀ p.1.2) p.2 a b := fun a b => by
    have h : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        fun p : (ℝ × ℝ) × M => (p.1.2, p.2) :=
      (contDiff_snd.comp_contMDiff contMDiff_fst).prodMk contMDiff_snd
    have hc := (hs s₀ a b).comp h
    simp only [Function.comp_def] at hc
    exact hc
  have hΘn : ∀ ε > 0, ∀ᶠ x in l, ‖Θ x - BoundedContinuousFunction.const ℝ
        (ContinuousLinearMap.id ℝ _)‖ ≤ ε ∧
      ‖Θ' x - BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ _)‖ ≤ ε := fun ε hε => by
    filter_upwards [hr.eventually (eventually_norm_frameChange_le (F := fun _ => F s₀) (G := F)
        hconst hF (fun _ => hm s₀) (fun _ => hp s₀) hm hp hn rfl hε),
      hr.eventually (eventually_norm_frameChange_le (F := F) (G := fun _ => F s₀)
        hF hconst hm hp (fun _ => hm s₀) (fun _ => hp s₀) hn rfl hε)] with x h1 h2
    exact ⟨(BoundedContinuousFunction.norm_le hε.le).2 fun t => h1 t (Θ x t) fun u => hΘ x u t,
      (BoundedContinuousFunction.norm_le hε.le).2 fun t => h2 t (Θ' x t) fun u => hΘ' x u t⟩
  have hsub : ∀ m : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      ‖mulOp m - ContinuousLinearMap.id ℝ _‖ ≤
        ‖m - BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ _)‖ := fun m => by
    rw [show mulOp m - ContinuousLinearMap.id ℝ _ =
        mulOp (m - BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ _)) from
      ContinuousLinearMap.ext fun v => BoundedContinuousFunction.ext fun t => by simp]
    exact norm_mulOp_le _
  have hlim : ∀ (k : ℝ), 0 ≤ k → ∀ ε > 0, ∀ᶠ x in l,
      ‖mulOp (Θ x) - ContinuousLinearMap.id ℝ _‖ * k ≤ ε ∧
      k * ‖mulOp (Θ' x) - ContinuousLinearMap.id ℝ _‖ ≤ ε := fun k hk ε hε => by
    filter_upwards [hΘn (ε / (k + 1)) (by positivity)] with x hx
    have hb : ε / (k + 1) * k ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    exact ⟨(mul_le_mul_of_nonneg_right ((hsub _).trans hx.1) hk).trans hb,
      (mul_comm _ _).trans_le ((mul_le_mul_of_nonneg_right ((hsub _).trans hx.2) hk).trans hb)⟩
  refine ⟨fun x => (mulOp (Θ x)).comp Ψ, fun x => Q.comp (mulOp (Θ' x)),
    fun x => hβ.change (hΘ x) (hΘ' x), ?_, ?_, fun η hη => ?_⟩
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (Metric.tendsto_nhds.2 fun ε hε => ?_)
    filter_upwards [hlim ‖Ψ‖ (norm_nonneg _) (ε / 2) (half_pos hε)] with x hx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    rw [show (mulOp (Θ x)).comp Ψ - Ψ = (mulOp (Θ x) - ContinuousLinearMap.id ℝ _).comp Ψ by
      simp]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans hx.1
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (Metric.tendsto_nhds.2 fun ε hε => ?_)
    filter_upwards [hlim ‖Q‖ (norm_nonneg _) (ε / 2) (half_pos hε)] with x hx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    rw [show Q.comp (mulOp (Θ' x)) - Q = Q.comp (mulOp (Θ' x) - ContinuousLinearMap.id ℝ _) by
      simp]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans hx.2
  obtain ⟨T₀, hT₀⟩ := hβ.tail_le (half_pos hη)
  obtain ⟨T₁, hT₁⟩ := hβ.exists_local
  refine ⟨max (max T₀ T₁) 0, le_max_right _ _, ?_⟩
  filter_upwards [hΘn 1 one_pos] with x hx
  refine ⟨fun q t ht => ?_, fun v w hvw => hT₁ _ _ fun t ht => congrArg (Θ' x t) (hvw t ?_)⟩
  · have hT0 : T₀ ≤ |t| := by
      by_contra hlt
      push Not at hlt
      exact ht (abs_le.1 (hlt.le.trans ((le_max_left _ _).trans (le_max_left _ _))))
    have h2 : ‖Θ x t‖ ≤ 2 := by
      have h := (norm_le_norm_add_norm_sub' (Θ x t) (ContinuousLinearMap.id ℝ _)).trans
        (add_le_add ContinuousLinearMap.norm_id_le
          (((Θ x - BoundedContinuousFunction.const ℝ _).norm_coe_le_norm t).trans hx.1))
      linarith
    exact ((Θ x t).le_of_opNorm_le_of_le h2 (hT₀ q t hT0)).trans_eq (by ring)
  · exact abs_le.1 (ht.trans ((le_max_right _ _).trans (le_max_left _ _)))

omit [ConnectedSpace M] in
/-- The changes of the moving Hessians between two orders tend to zero in the sup norm. -/
theorem exists_hessianChanges (n : ℕ) :
    ∃ Lx : ι → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ᶠ x in l, ∀ t, Lx x t = orderHessian e (F s₀ t) n - orderHessian e (F (r x) t) n) ∧
      Tendsto Lx l (𝓝 0) := by
  have hm := fun s => (eq_ends_of_fixed F hFp hFm s).1
  have hp := fun s => (eq_ends_of_fixed F hFp hFm s).2
  have hc : ∀ s, Continuous fun t => orderHessian e (F s t) n := fun s => by
    have h := (continuous_orderHessian (fun z : ℝ × ℝ => F z.1 z.2) hF n).comp
      (Continuous.prodMk (f := fun _ : ℝ => s) continuous_const continuous_id)
    simp only [Function.comp_def, id_eq] at h
    exact h
  have hev := fun ε (hε : 0 < ε) =>
    hr.eventually (eventually_norm_orderHessian_sub_le F hF hp hm n s₀ hε)
  classical
  refine ⟨fun x => if h : ∃ b, ∀ t, ‖orderHessian e (F s₀ t) n -
      orderHessian e (F (r x) t) n‖ ≤ b then
        BoundedContinuousFunction.ofNormedAddCommGroup _ ((hc s₀).sub (hc (r x))) h.choose
          h.choose_spec else 0, ?_, ?_⟩
  · filter_upwards [hev 1 one_pos] with x hx t
    rw [dif_pos ⟨1, fun t => (norm_sub_rev _ _).trans_le (hx t)⟩]
    rfl
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hev (ε / 2) (half_pos hε)] with x hx
    rw [dist_zero_right, dif_pos ⟨ε / 2, fun t => (norm_sub_rev _ _).trans_le (hx t)⟩]
    exact lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).2
      fun t => (norm_sub_rev _ _).trans_le (hx t)) (half_lt_self hε)

omit [ConnectedSpace M] in
/-- A solution at the parameter in the order after `n` solves nearby equations up to small data. -/
theorem exists_movedData
    {B₀ B₀' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hlift₀ : ∀ t x, ((trivialScale e).inclusion ^ n) (B₀' t x) =
      B₀ t (((trivialScale e).inclusion ^ n) x))
    {B B' : ι → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hlift : ∀ᶠ x in l, ∀ t y, ((trivialScale e).inclusion ^ n) (B' x t y) =
      B x t (((trivialScale e).inclusion ^ n) y))
    (hB' : Tendsto B' l (𝓝 B₀')) {f v v'' : ℝ →ᵇ Completion (PairFields e)}
    (hv : IsWeakPath toCompletion (movingOrderHessian e (F s₀) n) B₀' f v)
    (hv'' : ∀ t, ((trivialScale e).inclusion ^ (n + 1)) (v'' t) =
      ((trivialScale e).inclusion ^ n) (v t)) :
    ∃ g : ι → ℝ →ᵇ Completion (PairFields e), Tendsto g l (𝓝 f) ∧
      ∀ᶠ x in l, IsWeakPath toCompletion (movingOrderHessian e (F (r x)) n) (B' x) (g x) v := by
  obtain ⟨Lx, hLx, hLn⟩ := exists_hessianChanges F hF hFp hFm hr n
  refine ⟨fun x => f + (mulOp (Lx x) v'' + mulOp (B' x - B₀') v), ?_, ?_⟩
  · have h1 : Tendsto (fun x => mulOp (Lx x) v'') l (𝓝 0) := by
      refine squeeze_zero_norm (fun x => ((mulOp (Lx x)).le_opNorm v'').trans
        (mul_le_mul_of_nonneg_right (norm_mulOp_le _) (norm_nonneg _))) ?_
      simpa using hLn.norm.mul_const ‖v''‖
    have h2 : Tendsto (fun x => mulOp (B' x - B₀') v) l (𝓝 0) := by
      refine squeeze_zero_norm (fun x => ((mulOp (B' x - B₀')).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (norm_mulOp_le _) (norm_nonneg _))) ?_
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hB').mul_const ‖v‖
    simpa using (h1.add h2).const_add f
  filter_upwards [hlift, hLx] with x hx hL
  refine (isWeakPath_movingOrderHessian_iff hx).2 fun φ t => ?_
  refine ((isWeakPath_movingOrderHessian_iff hlift₀).1 hv φ t).congr_deriv ?_
  have key : ∀ s, ⟪((trivialScale e).inclusion ^ n) (orderHessian e (F s t) n (v'' t)),
      toCompletion φ⟫ = -⟪((trivialScale e).inclusion ^ n) (v t), movingHessian e (F s) t φ⟫ :=
    fun s => by
    have h := (isOrderFamily_orderHessian (e := e) F hF n).2 s t (v'' t) φ
    rw [neg_apply, map_neg, inner_neg_left, hv'' t] at h
    linarith
  simp only [mulOp_apply, BoundedContinuousFunction.coe_add, BoundedContinuousFunction.coe_sub,
    Pi.add_apply, Pi.sub_apply, map_add, map_sub, sub_apply, hL, hx, hlift₀, inner_add_left,
    inner_sub_left, key]
  ring

/-- **Framings along a family of frames.**  Let a smooth family of paths of frames be that of `s₀`
outside an interval, `r` tend to `s₀`, and the terms which read operators `D x` along the member at
`r x` tend in order zero and in the order `n` to those of `D₀` along that at `s₀`.  Then a border
framing `D₀` is a piece for gluing of nearby `D x`, with one bound and, for each bound on the
vectors, one window. -/
theorem exists_gluingPieces_family (hn : 2 ≤ n) {D₀ : PairPath M → PairPath M}
    {D : ι → PairPath M → PairPath M}
    {B₀ B₀' B₀'' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (h₀ : IsReadOperator e (F s₀) 0 d D₀ B₀) (h₀' : IsReadOperator e (F s₀) n d D₀ B₀')
    (h₀'' : IsReadOperator e (F s₀) (n + 1) d D₀ B₀'')
    {B B' : ι → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hD : ∀ᶠ x in l, IsReadOperator e (F (r x)) 0 d (D x) (B x))
    (hD' : ∀ᶠ x in l, IsReadOperator e (F (r x)) n d (D x) (B' x))
    (hB : Tendsto B l (𝓝 B₀)) (hB' : Tendsto B' l (𝓝 B₀')) {β : Border (PairPath M) (PairPath M)}
    {Ψ : (Fin β.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin β.n → ℝ)}
    (hβ : IsBorderReading e (F s₀) n d β Ψ Q)
    {Ψ'' : (Fin β.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    {Q'' : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin β.n → ℝ)}
    (hβ'' : IsBorderReading e (F s₀) (n + 1) d β Ψ'' Q'')
    (hf : β.IsFraming D₀ (orientationSubmodule e) (orientationSubmodule e) (evalForms M)) :
    ∃ c, 0 ≤ c ∧ ∀ η > 0, ∃ T, 0 ≤ T ∧ ∀ᶠ x in l,
      ∃ p : GluingPiece e n d (F (r x)) (B' x) β (Fin β.m → ℝ) (Fin β.n → ℝ),
        p.IsTight c η (-T) T := by
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  have hs := fun s a b => isSmoothFamily_transition_family F hF s a b
  have hm := fun s => (eq_ends_of_fixed F hFp hFm s).1
  have hp := fun s => (eq_ends_of_fixed F hFp hFm s).2
  obtain ⟨Jp, hJp⟩ : ∃ Jp : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ]
      (ℝ →ᵇ Completion (PairFields e)), ∀ f t, Jp f t = (hT.inclusion ^ n) (f t) :=
    ⟨mulOp (BoundedContinuousFunction.const ℝ (hT.inclusion ^ n)), fun f t => rfl⟩
  have hcoe : ∀ f : ℝ →ᵇ Completion (PairFields e),
      ⇑(Jp f) = fun t => (hT.inclusion ^ n) (f t) := fun f => funext (hJp f)
  have hJi : Function.Injective Jp := fun u v h => BoundedContinuousFunction.ext fun t =>
    hT.injective_inclusion_pow n (by rw [← hJp, ← hJp, h])
  have hlift₀ := h₀.apply_inclusion h₀'
  obtain ⟨S₀, hS₀⟩ := h₀'.exists_solutionOperator hβ hf
  obtain ⟨a, -, -, hrest, -⟩ := id h₀
  obtain ⟨Qa, Ma, Ra, ha, hnorm⟩ := exists_auxiliaryOperator (hs s₀) h₀ h₀' hJp hS₀
  obtain ⟨Ψx, Qx, hread, hΨ, hQ, htail⟩ := exists_borderReadings_family F hF hFp hFm hr hn hβ
  obtain ⟨Cl, hCl, hgain⟩ := exists_lift_frameFamily F hF hp hm s₀ n (max ‖B₀‖ ‖B₀'‖ + 1)
  have hlift : ∀ᶠ x in l, ∀ t y,
      (hT.inclusion ^ n) (B' x t y) = B x t ((hT.inclusion ^ n) y) := by
    filter_upwards [hD, hD'] with x h h'
    exact h.apply_inclusion h'
  obtain ⟨c, hc, hev⟩ := exists_orderSolutionOperators
    (A := fun x => movingHessian e (F (r x)))
    (A' := fun x => movingOrderHessian e (F (r x)) n) (Ψ := Ψx) (Q := Qx) hJi hS₀ ha hnorm
    hB hΨ hQ (fun δ hδ => eventually_exists_correction_frameFamily F hF hFp hFm hr B₀ hδ)
    (Eventually.of_forall fun x => continuous_movingOrderHessian e (F (r x)) (hs (r x)) n)
    (hlift.mono fun x hx f v => by rw [hcoe f, hcoe v]; exact isWeakPath_movingOrderHessian_iff hx)
    hCl (by
      filter_upwards [hr.eventually hgain, hlift,
        hB.norm.eventually (Iic_mem_nhds ((le_max_left ‖B₀‖ ‖B₀'‖).trans_lt (lt_add_one _))),
        hB'.norm.eventually (Iic_mem_nhds ((le_max_right ‖B₀‖ ‖B₀'‖).trans_lt (lt_add_one _)))]
        with x hg hl hb hb' f v hv
      rw [hcoe f] at hv
      obtain ⟨v', hv', hbound⟩ := hg (B x) (B' x) hb hb' hl f v hv
      exact ⟨v', BoundedContinuousFunction.ext fun t => (hJp v' t).trans (hv' t), hbound⟩)
    (fun z => by
      obtain ⟨hv, -⟩ := hS₀.apply (0, z)
      have hv' : IsWeakPath toCompletion (movingOrderHessian e (F s₀) n) B₀'
          ⇑(-Ψ (S₀ (0, z)).2) (S₀ (0, z)).1 := by
        simpa only [zero_sub] using hv
      have hsucc : ∀ q t, hT.inclusion (Ψ'' q t) = Ψ q t := fun q t => by
        let u : smoothPaths M := ⟨∑ j, q j • β.ψ j, orientationSubmodule_le_smoothPaths
          (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hβ.vec_mem j))⟩
        rw [hβ.vec q u rfl t, hβ''.vec q u rfl t, map_smul, hT.inclusion_embed]
      obtain ⟨v'', hv''⟩ := exists_lift_of_constant_ends (F s₀) (hs s₀) (abs_nonneg a)
        hrest.eq_clamp (h₀.apply_inclusion h₀'') (f' := -Ψ'' (S₀ (0, z)).2)
        (v := Jp (S₀ (0, z)).1)
        (((isWeakPath_movingOrderHessian_iff hlift₀).1 hv').congr_values (fun t => by
          simp [pow_succ, hsucc]) fun t => hJp _ t)
      exact exists_movedData F hF hFp hFm hr hlift₀ hlift hB' hv'
        fun t => (hv'' t).trans (hJp _ t))
  refine ⟨c, hc, fun η hη => ?_⟩
  obtain ⟨T, hT0, hT'⟩ := htail η hη
  refine ⟨T, hT0, ?_⟩
  filter_upwards [hev, hT'] with x hx hx'
  obtain ⟨S, hS, hsol⟩ := hx
  obtain ⟨hsmall, hloc⟩ := hx'
  exact ⟨⟨Ψx x, Qx x, β.M.mulVecLin.toContinuousLinearMap, S, ContinuousLinearEquiv.refl ℝ _,
    ContinuousLinearEquiv.refl ℝ _, hsol, hread x, rfl⟩, hS, by linarith, hsmall, hloc⟩

end Family

end FarTopology.InstantonClosed

end
