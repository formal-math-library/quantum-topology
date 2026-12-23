/-
All derivatives along the frame of a solution are bounded up to a time across which it is glued.
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.CrossingApproximants
import Canon.InstantonFloer.Closed.Proofs.Trajectory.CrossingOrders
import Canon.InstantonFloer.Closed.Proofs.Trajectory.GaugeApproximants
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EigenBasis
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.WeakCrossing

/-!
# Jets across a time

A solution on a punctured interval with bounded velocity, whose limits at the time are carried
into each other by a uniform limit of gauge transformations that also glues the pairings of the
velocity, has all derivatives along the frame bounded up to the time.  The gluing gives the
velocity one order at a time on both sides at once, and the gauge limit then gains approximants of
one order more.  No gauge transformation that is smooth is needed.

## Main results

* `FarTopology.InstantonClosed.exists_formJet_bound_of_crossing`: the bounds in every order.
-/

open Set Module MeasureTheory Filter InstantonFloer.Closed UniformSpace
open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- Uniform limits of gauge transformations with their derivatives are gauge limits. -/
theorem isGaugeLimit_of_tendstoUniformly {g : ℕ → M → ℍ[ℝ]} {φ : M → ℍ[ℝ]}
    {η : Fin 3 → M → ℍ[ℝ]} (hg : ∀ k, g k ∈ gaugeGroup M) (hφ : TendstoUniformly g φ atTop)
    (hη : ∀ a, TendstoUniformly (fun k => e.deriv a (g k)) (η a) atTop) :
    IsGaugeLimit e g φ η where
  mem_gaugeGroup := hg
  continuous := hφ.continuous (Eventually.of_forall fun k => (hg k).1.continuous).frequently
  norm_eq_one x :=
    tendsto_nhds_unique (hφ.tendsto_at x).norm (by simp [(hg _).2 x])
  continuous_deriv a := (hη a).continuous
    (Eventually.of_forall fun k => (e.contMDiff_deriv a (hg k).1).continuous).frequently
  tendsto := tendsto_meanNorm_sub_of_tendstoUniformly hφ
  tendsto_deriv a := tendsto_meanNorm_sub_of_tendstoUniformly (hη a)

/-- The unit is a gauge limit. -/
theorem isGaugeLimit_one :
    IsGaugeLimit e (fun _ _ => (1 : ℍ[ℝ])) (fun _ => 1) (fun _ _ => 0) := by
  refine isGaugeLimit_of_tendstoUniformly (fun _ => (gaugeGroup M).one_mem)
    (Metric.tendstoUniformly_iff.2 fun ε hε => Eventually.of_forall fun _ _ => by simpa using hε)
    fun a => Metric.tendstoUniformly_iff.2 fun ε hε => Eventually.of_forall fun _ x => ?_
  simpa [OrientedFrame.deriv, Manifold.frameDeriv_fun_const] using hε

/-- The gluing map of the unit is the inclusion. -/
theorem hasLimitMap_one [T2Space M] :
    (isGaugeLimit_one (e := e)).HasLimitMap (Completion.toComplL : PairFields e →L[ℝ] _) :=
  fun z => by
  refine tendsto_const_nhds.congr fun k => ?_
  refine congrArg (fun u : PairFields e => (u : Completion (PairFields e))) (toPair_injective ?_)
  rw [IsGaugeLimit.conjMap, toPair_mulEndField contMDiff_const]
  simp

variable [T2Space M] {P : PerturbationFamily e} {π : P.Element} {A : ℝ → Form M} {a b t₀ : ℝ}

namespace IsCrossingFlow

variable (hc : IsCrossingFlow P π A a b t₀)

include hc

/-- **The forcing has one limit at the time.** -/
theorem exists_force_limit {ι : Type*} {bas : HilbertBasis ι ℝ (Completion (PairFields e))}
    {ek : ι → PairFields e} {lam : ι → ℝ}
    (hek : ∀ k, (ek k : Completion (PairFields e)) = bas k)
    {g₁ g₂ : ℕ → M → ℍ[ℝ]} {φ₁ φ₂ : M → ℍ[ℝ]} {η₁ η₂ : Fin 3 → M → ℍ[ℝ]}
    {hg₁ : IsGaugeLimit e g₁ φ₁ η₁} {hg₂ : IsGaugeLimit e g₂ φ₂ η₂}
    {G₁ G₂ : PairFields e →L[ℝ] Completion (PairFields e)} (hG₁ : hg₁.HasLimitMap G₁)
    (hG₂ : hg₂.HasLimitMap G₂) (hiso₁ : ∀ z, ‖G₁ z‖ = ‖z‖) (hiso₂ : ∀ z, ‖G₂ z‖ = ‖z‖)
    {β₁ β₂ β : Form M} (hβ₁ : ∀ i, Continuous (β₁ i)) (hβ₂ : ∀ i, Continuous (β₂ i))
    (hβ : ∀ i, Continuous (β i))
    (hl₁ : ∀ i, TendstoUniformly (fun t => A t i) (β₁ i) (𝓝[<] t₀))
    (hl₂ : ∀ i, TendstoUniformly (fun t => A t i) (β₂ i) (𝓝[>] t₀))
    (hrel₁ : limitTransform φ₁ η₁ β₁ = β) (hrel₂ : limitTransform φ₂ η₂ β₂ = β)
    (happrox : ∀ δ > 0, ∃ A' : Form M, IsConnection A' ∧
      ∫ x, ∑ i, ‖(A' - β) i x‖ ^ 2 ∂Manifold.frameVolume e.toFun ≤ δ)
    (hlim : ∀ k, ∃ l, Tendsto (fun t => ⟪bas k, sideMap G₁ G₂ t₀ t (velocityField e A t)⟫)
      (𝓝[≠] t₀) (𝓝 l)) (k : ι) :
    ∃ l, Tendsto (crossingForce bas lam (zeroHessian e) G₁ G₂ (velocityField e A)
      (fun t => velocityField e (formVelocity A) t - zeroHessian e (velocityField e A t)) t₀ k)
      (𝓝[≠] t₀) (𝓝 l) := by
  have hS : IsOpen (Ioo a b \ {t₀}) := isOpen_Ioo.sdiff isClosed_singleton
  obtain ⟨h₀, hh₀⟩ := exists_hessian_limit P π (ek k) hβ happrox
  obtain ⟨K, R, hK, -, hv, -, -⟩ := hc.exists_bounds
  obtain ⟨Cf, hCf, hf⟩ := exists_norm_formField_apply_le (e := e)
  set N := meanNorm e.toFun fun _ : M => (1 : ℝ)
  have hp : ∀ t ∈ Ioo a b \ {t₀}, ‖velocityField e A t‖ ≤ Cf * K * N := fun t ht => by
    obtain ⟨hvc, hvf, -⟩ := hc.force_eq ht
    rw [hvf, FrameFields.norm_eq]
    exact meanNorm_le_of_norm_le (by positivity) (hf _ hvc K (hv t ht))
  have hmem : ∀ᶠ t in 𝓝[≠] t₀, t ∈ Ioo a b :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hc.lt_left hc.lt_right)
  have hne : ∀ᶠ t in 𝓝[≠] t₀, t ∈ Ioo a b \ {t₀} :=
    (hmem.and self_mem_nhdsWithin).mono fun t ht => ⟨ht.1, ht.2⟩
  set p := velocityField e A
  set Gs := sideMap G₁ G₂ t₀
  have hGp : ∀ᶠ t in 𝓝[≠] t₀, ‖Gs t (p t)‖ ≤ Cf * K * N := hne.mono fun t ht => by
    simp only [Gs, sideMap]
    split_ifs <;> simp only [hiso₁, hiso₂] <;> exact hp t ht
  obtain ⟨m, hm⟩ := exists_tendsto_inner_of_coeff bas hGp hlim h₀
  obtain ⟨l, hl⟩ := hlim k
  refine ⟨m - lam k * l, ?_⟩
  have hmain : Tendsto (fun t => ⟪bas k, Gs t (velocityField e (formVelocity A) t)⟫ -
      ⟪h₀, Gs t (p t)⟫) (𝓝[≠] t₀) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hL := hg₁.eventually_abs_inner_velocity_deriv_sub_le hS hc.contMDiffOn hc.isConnection
      hc.flow hG₁ hβ₁ hrel₁ hh₀ (hne.filter_mono (nhdsWithin_mono _ fun t ht => ne_of_lt ht))
      ((hne.filter_mono (nhdsWithin_mono _ fun t ht => ne_of_lt ht)).mono hp) hl₁ (half_pos hε)
    have hR := hg₂.eventually_abs_inner_velocity_deriv_sub_le hS hc.contMDiffOn hc.isConnection
      hc.flow hG₂ hβ₂ hrel₂ hh₀ (hne.filter_mono (nhdsWithin_mono _ fun t ht => ne_of_gt ht))
      ((hne.filter_mono (nhdsWithin_mono _ fun t ht => ne_of_gt ht)).mono hp) hl₂ (half_pos hε)
    rw [← nhdsLT_sup_nhdsGT, eventually_sup]
    refine ⟨(hL.and self_mem_nhdsWithin).mono fun t ht => ?_,
      (hR.and self_mem_nhdsWithin).mono fun t ht => ?_⟩
    · simp only [Gs, sideMap, if_pos (show t < t₀ from ht.2), Real.dist_eq, sub_zero, ← hek]
      exact ht.1.trans_lt (half_lt_self hε)
    · simp only [Gs, sideMap, if_neg (show t₀ < t from ht.2).not_gt, Real.dist_eq, sub_zero, ← hek]
      exact ht.1.trans_lt (half_lt_self hε)
  have h := (hmain.add hm).sub (hl.const_mul (lam k))
  rw [zero_add] at h
  refine h.congr fun t => ?_
  simp only [crossingForce, crossingDefect, Gs, p, map_sub, inner_sub_right]
  ring

/-- **One order more on both sides** from gluing maps bounded in an order. -/
theorem hasOrder_succ [ConnectedSpace M] {ι : Type*} [Countable ι]
    {bas : HilbertBasis ι ℝ (Completion (PairFields e))} {ek : ι → PairFields e} {lam : ι → ℝ}
    (hek : ∀ k, (ek k : Completion (PairFields e)) = bas k)
    (heig : ∀ k, zeroHessian e (ek k) = lam k • ek k) {n : ℕ} (h2 : 2 ≤ n) (hn : hc.HasOrder n)
    {G H : PairFields e →L[ℝ] Completion (PairFields e)} (hG : IsOrderBounded bas lam n G)
    (hH : IsOrderBounded bas lam n H)
    (hlimG : ∀ k, ∃ l, Tendsto (fun t => ⟪bas k,
      sideMap Completion.toComplL G t₀ t (velocityField e A t)⟫) (𝓝[≠] t₀) (𝓝 l))
    (hlimH : ∀ k, ∃ l, Tendsto (fun t => ⟪bas k,
      sideMap H Completion.toComplL t₀ t (velocityField e A t)⟫) (𝓝[≠] t₀) (𝓝 l)) :
    hc.HasOrder (n + 1) := fun a' b' ha hat htb hb => by
  have hid := isOrderBounded_toCompl hek heig n
  obtain ⟨C₁, hC₁⟩ := hc.exists_order_succ hek heig h2 hn hid hG hlimG ha hat htb hb
  obtain ⟨C₂, hC₂⟩ := hc.exists_order_succ hek heig h2 hn hH hid hlimH ha hat htb hb
  refine ⟨max C₁ C₂, fun s t hst hI => ?_⟩
  rcases lt_or_gt_of_ne (show s ≠ t₀ from (hI (left_mem_Icc.2 hst)).2) with h | h
  · refine (hC₁ s t hst hI fun x hx z => ?_).trans (le_max_left _ _)
    have : x < t₀ := by
      by_contra hx'
      exact (hI ⟨h.le, (not_lt.1 hx').trans hx.2⟩).2 rfl
    simp [sideMap, this]
  · refine (hC₂ s t hst hI fun x hx z => ?_).trans (le_max_right _ _)
    have : ¬ x < t₀ := not_lt.2 (h.le.trans hx.1)
    simp [sideMap, this]

/-- **The second order on both sides.** -/
theorem hasOrder_two {ι : Type*} [Countable ι]
    {bas : HilbertBasis ι ℝ (Completion (PairFields e))} {ek : ι → PairFields e} {lam : ι → ℝ}
    (hek : ∀ k, (ek k : Completion (PairFields e)) = bas k)
    (heig : ∀ k, zeroHessian e (ek k) = lam k • ek k)
    {G H KG KH : PairFields e →L[ℝ] Completion (PairFields e)}
    (hKG : ∀ k z, ⟪bas k, KG z⟫ = crossingDefect bas lam (zeroHessian e) G k z)
    (hKH : ∀ k z, ⟪bas k, KH z⟫ = crossingDefect bas lam (zeroHessian e) H k z)
    (hG : ∀ z, ‖G z‖ = ‖z‖) (hH : ∀ z, ‖H z‖ = ‖z‖)
    (hlimG : ∀ k, ∃ l, Tendsto (fun t => ⟪bas k,
      sideMap Completion.toComplL G t₀ t (velocityField e A t)⟫) (𝓝[≠] t₀) (𝓝 l))
    (hlimH : ∀ k, ∃ l, Tendsto (fun t => ⟪bas k,
      sideMap H Completion.toComplL t₀ t (velocityField e A t)⟫) (𝓝[≠] t₀) (𝓝 l))
    (hforceG : ∀ k, ∃ l, Tendsto (crossingForce bas lam (zeroHessian e) Completion.toComplL G
      (velocityField e A) (fun t => velocityField e (formVelocity A) t -
        zeroHessian e (velocityField e A t)) t₀ k) (𝓝[≠] t₀) (𝓝 l))
    (hforceH : ∀ k, ∃ l, Tendsto (crossingForce bas lam (zeroHessian e) H Completion.toComplL
      (velocityField e A) (fun t => velocityField e (formVelocity A) t -
        zeroHessian e (velocityField e A t)) t₀ k) (𝓝[≠] t₀) (𝓝 l)) :
    hc.HasOrder 2 := fun a' b' ha hat htb hb => by
  have hK0 : ∀ k z, ⟪bas k, (0 : PairFields e →L[ℝ] Completion (PairFields e)) z⟫ =
      crossingDefect bas lam (zeroHessian e) Completion.toComplL k z := fun k z => by
    have h := inner_pow_coe (isSymmetric_extendedHessianEnd isConnection_trivial) hek heig 1 k z
    simp only [pow_one] at h
    simp [crossingDefect, h]
  have hiso : ∀ z : PairFields e,
      ‖(Completion.toComplL : PairFields e →L[ℝ] _) z‖ = ‖z‖ := fun z => by simp
  have hJl : Ioo a' t₀ ⊆ Ioo a' b' \ {t₀} := fun x hx => ⟨⟨hx.1, hx.2.trans htb⟩, hx.2.ne⟩
  have hJr : Ioo t₀ b' ⊆ Ioo a' b' \ {t₀} := fun x hx => ⟨⟨hat.trans hx.1, hx.2⟩, hx.1.ne'⟩
  have hU : Ioo a' b' \ {t₀} ⊆ Ioo a b \ {t₀} := fun x hx =>
    ⟨⟨ha.trans hx.1.1, hx.1.2.trans hb⟩, hx.2⟩
  obtain ⟨C₁, hp₁, hq₁⟩ := hc.exists_first_round hek heig hK0 hKG hiso hG hlimG hforceG ha hat htb
    hb hJl fun x hx z => by simp [sideMap, hx.2]
  obtain ⟨C₂, hp₂, hq₂⟩ := hc.exists_first_round hek heig hKH hK0 hH hiso hlimH hforceH ha hat htb
    hb hJr fun x hx z => by simp [sideMap, hx.1.not_gt]
  obtain ⟨D₁, hD₁⟩ := hc.exists_second_round hat (hJl.trans hU) hp₁ hq₁
  obtain ⟨D₂, hD₂⟩ := hc.exists_second_round htb (hJr.trans hU) hp₂ hq₂
  refine ⟨max D₁ D₂, fun s t hst hI => ?_⟩
  rcases lt_or_gt_of_ne (show s ≠ t₀ from (hI (left_mem_Icc.2 hst)).2) with h | h
  · refine (hD₁ s t hst fun x hx => ⟨(hI hx).1.1, ?_⟩).trans (le_max_left _ _)
    by_contra hx'
    exact (hI ⟨h.le, (not_lt.1 hx').trans hx.2⟩).2 rfl
  · exact (hD₂ s t hst fun x hx => ⟨h.trans_le hx.1, (hI hx).1.2⟩).trans (le_max_right _ _)

/-- **Approximants of one order more** of the gauge limit, from approximants whose products with
the connection on the two sides are bounded in an order. -/
theorem exists_approximants_succ_of_crossing {m : ℕ} {φs : ℕ → M → ℍ[ℝ]} {φ : M → ℍ[ℝ]}
    {β' β : Form M} (hφs : ∀ k, φs k ∈ gaugeGroup M) (hlimφ : TendstoUniformly φs φ atTop)
    (hdφ : ∀ i, TendstoUniformly (fun k => e.deriv i (φs k))
      (fun x => φ x * β' i x - β i x * φ x) atTop)
    (hlim' : ∀ i, TendstoUniformly (fun t => A t i) (β' i) (𝓝[<] t₀))
    (hlim : ∀ i, TendstoUniformly (fun t => A t i) (β i) (𝓝[>] t₀))
    {sl sr : ℕ → ℝ} (hsl : Tendsto sl atTop (𝓝[<] t₀)) (hsr : Tendsto sr atTop (𝓝[>] t₀))
    (hsl' : ∀ k, sl k ∈ Ioo a b \ {t₀}) (hsr' : ∀ k, sr k ∈ Ioo a b \ {t₀})
    {χ : ℕ → M → ℍ[ℝ]} (hχ : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (χ k))
    (hχlim : Tendsto (fun k => meanNorm e.toFun (χ k - φs k)) atTop (𝓝 0)) {C : ℝ}
    (hb : ∀ k i, jetNorm e.toFun m (fun x => χ k x * A (sl k) i x - A (sr k) i x * χ k x) ≤ C) :
    ∃ (C' : ℝ) (χ' : ℕ → M → ℍ[ℝ]), (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (χ' k)) ∧
      (∀ k, jetNorm e.toFun (m + 1) (χ' k) ≤ C') ∧
      Tendsto (fun k => meanNorm e.toFun (χ' k - φs k)) atTop (𝓝 0) := by
  obtain ⟨K, R, -, hR0, -, hR, -⟩ := hc.exists_bounds
  have hφc := (isGaugeLimit_of_tendstoUniformly hφs hlimφ hdφ).continuous
  have hφ1 := (isGaugeLimit_of_tendstoUniformly hφs hlimφ hdφ).norm_eq_one
  set η : ℕ → Fin 3 → M → ℍ[ℝ] := fun k i x => χ k x * A (sl k) i x - A (sr k) i x * χ k x
  have hη : ∀ k i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (η k i) := fun k i =>
    (contMDiff_mul_quaternion (hχ k) (hc.isConnection _ (hsl' k) i).1).sub
      (contMDiff_mul_quaternion (hc.isConnection _ (hsr' k) i).1 (hχ k))
  refine exists_approximants_succ e m (γ := φs) (η := η) (fun k => (hφs k).1) hη ?_ (fun i => ?_) hb
  · intro ε hε
    obtain ⟨n, hn⟩ := eventually_atTop.1 ((tendsto_meanNorm_sub_of_tendstoUniformly (e := e)
      hlimφ).eventually_lt_const (half_pos hε))
    refine ⟨n, fun k hk l hl => ?_⟩
    have hck := (hφs k).1.continuous.sub hφc
    have hcl := (hφs l).1.continuous.sub hφc
    rw [show φs k - φs l = (φs k - φ) + -(φs l - φ) by abel]
    refine (meanNorm_add_le e.isFrame hck hcl.neg).trans_lt ?_
    have hneg : meanNorm e.toFun (-(φs l - φ)) ≤ meanNorm e.toFun (φs l - φ) :=
      (meanNorm_le_mul e.isFrame hcl zero_le_one fun x => by simp [norm_sub_rev]).trans_eq
        (one_mul _)
    linarith [hn k hk, hn l hl]
  · -- the error splits into the one of the approximants and one that tends to zero uniformly
    have hsplit : ∀ k, η k i - Manifold.frameDeriv e.toFun i (φs k) =
        (fun x => (χ k x - φs k x) * A (sl k) i x - A (sr k) i x * (χ k x - φs k x)) +
          fun x => φs k x * A (sl k) i x - A (sr k) i x * φs k x - e.deriv i (φs k) x := fun k => by
      funext x
      simp only [η, Pi.sub_apply, Pi.add_apply, OrientedFrame.deriv]
      noncomm_ring
    set E : ℕ → M → ℍ[ℝ] := fun k x =>
      φs k x * A (sl k) i x - A (sr k) i x * φs k x - e.deriv i (φs k) x
    obtain ⟨hβ', -⟩ := continuous_and_re_eq_zero_of_tendsto (l := 𝓝[<] t₀) (eventually_of_mem
      (Ioo_mem_nhdsLT hc.lt_left) fun t ht => hc.isConnection t
        ⟨⟨ht.1, ht.2.trans hc.lt_right⟩, ht.2.ne⟩) hlim'
    obtain ⟨hβ, -⟩ := continuous_and_re_eq_zero_of_tendsto (l := 𝓝[>] t₀) (eventually_of_mem
      (Ioo_mem_nhdsGT hc.lt_right) fun t ht => hc.isConnection t
        ⟨⟨hc.lt_left.trans ht.1, ht.2⟩, ht.1.ne'⟩) hlim
    choose W' hW' using fun i => (isCompact_univ (X := M)).exists_bound_of_continuousOn
      (hβ' i).continuousOn
    choose W hW using fun i => (isCompact_univ (X := M)).exists_bound_of_continuousOn
      (hβ i).continuousOn
    have hE : TendstoUniformly E (fun _ => 0) atTop := by
      refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
      set δ := ε / (|W' i| + |W i| + 4)
      have hδ : 0 < δ := by positivity
      filter_upwards [Metric.tendstoUniformly_iff.1 hlimφ δ hδ,
        Metric.tendstoUniformly_iff.1 (hdφ i) δ hδ,
        hsl.eventually (Metric.tendstoUniformly_iff.1 (hlim' i) δ hδ),
        hsr.eventually (Metric.tendstoUniformly_iff.1 (hlim i) δ hδ)] with k h1 h2 h3 h4 x
      rw [dist_eq_norm, zero_sub, norm_neg]
      have e1 : ‖φs k x - φ x‖ ≤ δ := by rw [← dist_eq_norm, dist_comm]; exact (h1 x).le
      have e2 : ‖φ x * β' i x - β i x * φ x - e.deriv i (φs k) x‖ ≤ δ := by
        rw [← dist_eq_norm]; exact (h2 x).le
      have e3 : ‖A (sl k) i x - β' i x‖ ≤ δ := by rw [← dist_eq_norm, dist_comm]; exact (h3 x).le
      have e4 : ‖A (sr k) i x - β i x‖ ≤ δ := by rw [← dist_eq_norm, dist_comm]; exact (h4 x).le
      rw [show E k x = φs k x * (A (sl k) i x - β' i x) - (A (sr k) i x - β i x) * φs k x +
          ((φs k x - φ x) * β' i x - β i x * (φs k x - φ x)) +
          (φ x * β' i x - β i x * φ x - e.deriv i (φs k) x) by simp only [E]; noncomm_ring]
      refine (norm_add₃_le).trans_lt ((add_le_add (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) ((norm_sub_le _ _).trans
          (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)))) e2).trans_lt ?_)
      rw [(hφs k).2 x]
      have hδε : δ * (|W' i| + |W i| + 4) = ε := div_mul_cancel₀ ε (by positivity)
      nlinarith [mul_le_mul e1 ((hW' i x (mem_univ x)).trans (le_abs_self _)) (norm_nonneg _)
          hδ.le, mul_le_mul ((hW i x (mem_univ x)).trans (le_abs_self _)) e1 (norm_nonneg _)
          (abs_nonneg _)]
    refine squeeze_zero (fun k => ENNReal.toReal_nonneg) (g := fun k =>
      2 * R * meanNorm e.toFun (χ k - φs k) + meanNorm e.toFun (E k - fun _ => 0)) (fun k => ?_)
      (by
        simpa using (hχlim.const_mul (2 * R)).add
          (tendsto_meanNorm_sub_of_tendstoUniformly (e := e) hE))
    have hAl := (hc.isConnection _ (hsl' k) i).1.continuous
    have hAr := (hc.isConnection _ (hsr' k) i).1.continuous
    have hd := (hχ k).continuous.sub (hφs k).1.continuous
    rw [hsplit]
    refine (meanNorm_add_le e.isFrame ((hd.mul hAl).sub (hAr.mul hd))
      ((((hφs k).1.continuous.mul hAl).sub (hAr.mul (hφs k).1.continuous)).sub
        (e.contMDiff_deriv i (hφs k).1).continuous)).trans (add_le_add ?_ (le_of_eq ?_))
    · refine meanNorm_le_mul e.isFrame hd (by positivity) fun x => ?_
      refine ((norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))).trans ?_
      simp only [Pi.sub_apply]
      nlinarith [mul_le_mul_of_nonneg_left (hR _ (hsl' k) i x) (norm_nonneg (χ k x - φs k x)),
        mul_le_mul_of_nonneg_right (hR _ (hsr' k) i x) (norm_nonneg (χ k x - φs k x))]
    · exact congrArg _ (funext fun x => (sub_zero (E k x)).symm)

end IsCrossingFlow

/-- **The jets are bounded across a time.**  A solution on a punctured interval with bounded
velocity, with uniform limits on the two sides that a uniform limit of gauge transformations
carries into each other and pairings glued by it, has bounded jet norms of all orders. -/
theorem exists_formJet_bound_of_crossing [ConnectedSpace M] (ha : a < t₀) (hb : t₀ < b)
    (hA : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => A p.1 i p.2)
      ((Ioo a b \ {t₀}) ×ˢ univ))
    (hA' : ∀ t ∈ Ioo a b \ {t₀}, IsConnection (A t))
    (hflow : ∀ t ∈ Ioo a b \ {t₀}, formVelocity A t = vectorField P π (A t)) {K : ℝ}
    (hv : ∀ t ∈ Ioo a b \ {t₀}, ∀ i x, ‖vectorField P π (A t) i x‖ ≤ K) {β β' : Form M}
    (hlim' : ∀ i, TendstoUniformly (fun t => A t i) (β' i) (𝓝[<] t₀))
    (hlim : ∀ i, TendstoUniformly (fun t => A t i) (β i) (𝓝[>] t₀))
    {φs : ℕ → M → ℍ[ℝ]} {φ : M → ℍ[ℝ]} (hφs : ∀ k, φs k ∈ gaugeGroup M)
    (hlimφ : TendstoUniformly φs φ atTop)
    (hdφ : ∀ i, TendstoUniformly (fun k => e.deriv i (φs k))
      (fun x => φ x * β' i x - β i x * φ x) atTop)
    (hmode : ∀ ψ, IsConnection ψ →
      (∃ ℓ, Tendsto (fun s => l2Inner e ψ (vectorField P π (A s))) (𝓝[<] t₀) (𝓝 ℓ) ∧
        Tendsto (fun t => l2Inner e ψ fun i x => star (φ x) * vectorField P π (A t) i x * φ x)
          (𝓝[>] t₀) (𝓝 ℓ)) ∧
      ∃ ℓ, Tendsto (fun t => l2Inner e ψ (vectorField P π (A t))) (𝓝[>] t₀) (𝓝 ℓ) ∧
        Tendsto (fun s => l2Inner e ψ fun i x => φ x * vectorField P π (A s) i x * star (φ x))
          (𝓝[<] t₀) (𝓝 ℓ))
    {a' b' : ℝ} (ha' : a < a') (hat : a' < t₀) (htb : t₀ < b') (hb' : b' < b) (m : ℕ) :
    ∃ C, ∀ t ∈ Ioo a' b', t ≠ t₀ → formJet e m (A t) ≤ C := by
  have hc : IsCrossingFlow P π A a b t₀ := ⟨ha, hb, hA, hA', hflow, ⟨K, hv⟩⟩
  -- the limits
  have hconnl : ∀ᶠ t in 𝓝[<] t₀, IsConnection (A t) := eventually_of_mem (Ioo_mem_nhdsLT ha)
    fun t ht => hA' t ⟨⟨ht.1, ht.2.trans hb⟩, ht.2.ne⟩
  have hconnr : ∀ᶠ t in 𝓝[>] t₀, IsConnection (A t) := eventually_of_mem (Ioo_mem_nhdsGT hb)
    fun t ht => hA' t ⟨⟨ha.trans ht.1, ht.2⟩, ht.1.ne'⟩
  obtain ⟨hβ', hβ're⟩ := continuous_and_re_eq_zero_of_tendsto hconnl hlim'
  obtain ⟨hβ, hβre⟩ := continuous_and_re_eq_zero_of_tendsto hconnr hlim
  -- the two gauge limits
  have hgl := isGaugeLimit_of_tendstoUniformly hφs hlimφ hdφ
  have hsφ : TendstoUniformly (fun k x => star (φs k x)) (fun x => star (φ x)) atTop :=
    Metric.tendstoUniformly_iff.2 fun ε hε => (Metric.tendstoUniformly_iff.1 hlimφ ε hε).mono
      fun k hk x => by simpa [dist_eq_norm, ← star_sub] using hk x
  have : StarModule ℝ ℍ[ℝ] :=
    ⟨fun s q => by rw [star_trivial s]; exact Quaternion.star_smul s q⟩
  have hstar : ∀ {f : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f → ∀ i x,
      e.deriv i (fun y => star (f y)) x = star (e.deriv i f x) := fun hf i x =>
    Manifold.frameDeriv_clm_apply e.toFun i ((starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (hf.mdifferentiableAt (by simp))
  have hdsφ : ∀ i, TendstoUniformly (fun k => e.deriv i fun x => star (φs k x))
      (fun x => star (φ x * β' i x - β i x * φ x)) atTop := fun i =>
    Metric.tendstoUniformly_iff.2 fun ε hε => (Metric.tendstoUniformly_iff.1 (hdφ i) ε hε).mono
      fun k hk x => by
        rw [hstar (hφs k).1]
        simpa [dist_eq_norm, ← star_sub] using hk x
  have hgr := isGaugeLimit_of_tendstoUniformly
    (fun k => star_mem_gaugeGroup (hφs k)) hsφ hdsφ
  -- the relations
  have hrel0 : ∀ B : Form M, limitTransform (fun _ => 1) (fun _ _ => 0) B = B := fun B => by
    funext i x; simp [limitTransform]
  have hu : ∀ x, star (φ x) * φ x = 1 ∧ φ x * star (φ x) = 1 := fun x => by
    constructor
    · rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hgl.norm_eq_one x]; simp
    · rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hgl.norm_eq_one x]; simp
  have hrell : limitTransform φ (fun i x => φ x * β' i x - β i x * φ x) β = β' := by
    funext i x
    simp only [limitTransform]
    rw [mul_sub, ← mul_assoc (star (φ x)) (φ x), (hu x).1, one_mul, ← mul_assoc (star (φ x)) (β i x)]
    abel
  have hrelr : limitTransform (fun x => star (φ x))
      (fun i x => star (φ x * β' i x - β i x * φ x)) β' = β := by
    funext i x
    simp only [limitTransform, star_star, star_sub, star_mul,
      Quaternion.star_eq_neg.2 (hβre i x), Quaternion.star_eq_neg.2 (hβ're i x)]
    rw [mul_sub, neg_mul, mul_neg, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc, (hu x).2, one_mul]
    abel
  -- the basis
  obtain ⟨ι, bas, ek, lam, hek, heig, hwin⟩ := Cylinder.exists_eigenBasis
    (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).toRegularOperator
  have : Countable ι := countable_of_finite_windows hwin
  obtain ⟨G, hG, hGiso, KG, hKG⟩ := hgl.exists_sideMap hek heig
  obtain ⟨H, hH, hHiso, KH, hKH⟩ := hgr.exists_sideMap hek heig
  -- the glued coefficients
  have hψ : ∀ k, IsConnection (toPair (ek k)).2 := fun k => (isSmoothPair_toPair (ek k)).2.2
  have hcoe : ∀ t ∈ Ioo a b \ {t₀}, ∀ k, ⟪bas k,
      ((velocityField e A t :) : Completion (PairFields e))⟫ =
        l2Inner e (toPair (ek k)).2 (vectorField P π (A t)) := fun t ht k => by
    obtain ⟨hvc, hvf, -⟩ := hc.force_eq ht
    rw [← hek, Completion.inner_coe, hvf, ← hflow t ht, inner_eq_integral_pairInner,
      show toPair (formField e _ hvc) = (0, formVelocity A t) from toPair_ofPair _ _]
    simp [pairInner, l2Inner]
  have hptl : ∀ x, Tendsto (fun k => φs k x) atTop (𝓝 (φ x)) := hlimφ.tendsto_at
  have hcoeG : ∀ t ∈ Ioo a b \ {t₀}, ∀ k, ⟪bas k, G (velocityField e A t)⟫ =
      l2Inner e (toPair (ek k)).2 fun i x => star (φ x) * vectorField P π (A t) i x * φ x :=
    fun t ht k => by
    obtain ⟨hvc, hvf, -⟩ := hc.force_eq ht
    rw [← hek, hvf, hgl.inner_sideMap_formField hG hptl hvc, hflow t ht]
  have hcoeH : ∀ t ∈ Ioo a b \ {t₀}, ∀ k, ⟪bas k, H (velocityField e A t)⟫ =
      l2Inner e (toPair (ek k)).2 fun i x => φ x * vectorField P π (A t) i x * star (φ x) :=
    fun t ht k => by
    obtain ⟨hvc, hvf, -⟩ := hc.force_eq ht
    rw [← hek, hvf, hgr.inner_sideMap_formField hH (fun x => hsφ.tendsto_at x) hvc, hflow t ht]
    simp only [star_star]
  have hevl : ∀ᶠ t in 𝓝[<] t₀, t < t₀ ∧ t ∈ Ioo a b \ {t₀} := eventually_of_mem
    (Ioo_mem_nhdsLT ha) fun t ht => ⟨ht.2, ⟨ht.1, ht.2.trans hb⟩, ht.2.ne⟩
  have hevr : ∀ᶠ t in 𝓝[>] t₀, t₀ < t ∧ t ∈ Ioo a b \ {t₀} := eventually_of_mem
    (Ioo_mem_nhdsGT hb) fun t ht => ⟨ht.1, ⟨ha.trans ht.1, ht.2⟩, ht.1.ne'⟩
  have hlimG : ∀ k, ∃ l, Tendsto (fun t => ⟪bas k,
      sideMap Completion.toComplL G t₀ t (velocityField e A t)⟫) (𝓝[≠] t₀) (𝓝 l) := fun k => by
    obtain ⟨⟨l, h1, h2⟩, -⟩ := hmode _ (hψ k)
    refine ⟨l, ?_⟩
    rw [← nhdsLT_sup_nhdsGT, tendsto_sup]
    refine ⟨h1.congr' (hevl.mono fun t ht => ?_), h2.congr' (hevr.mono fun t ht => ?_)⟩
    · simp only [sideMap, if_pos ht.1]
      exact (hcoe t ht.2 k).symm
    · simp only [sideMap, if_neg ht.1.not_gt]
      exact (hcoeG t ht.2 k).symm
  have hlimH : ∀ k, ∃ l, Tendsto (fun t => ⟪bas k,
      sideMap H Completion.toComplL t₀ t (velocityField e A t)⟫) (𝓝[≠] t₀) (𝓝 l) := fun k => by
    obtain ⟨-, l, h1, h2⟩ := hmode _ (hψ k)
    refine ⟨l, ?_⟩
    rw [← nhdsLT_sup_nhdsGT, tendsto_sup]
    refine ⟨h2.congr' (hevl.mono fun t ht => ?_), h1.congr' (hevr.mono fun t ht => ?_)⟩
    · simp only [sideMap, if_pos ht.1]
      exact (hcoeH t ht.2 k).symm
    · simp only [sideMap, if_neg ht.1.not_gt]
      exact (hcoe t ht.2 k).symm
  have hone := hasLimitMap_one (e := e)
  have hiso : ∀ z : PairFields e,
      ‖(Completion.toComplL : PairFields e →L[ℝ] _) z‖ = ‖z‖ := fun z => by simp
  -- connections near the limits
  have happrox : ∀ {l : Filter ℝ} [l.NeBot] {γ : Form M}, (∀ᶠ t in l, IsConnection (A t)) →
      (∀ i, TendstoUniformly (fun t => A t i) (γ i) l) → (∀ i, Continuous (γ i)) →
      ∀ δ > 0, ∃ A' : Form M, IsConnection A' ∧
        ∫ x, ∑ i, ‖(A' - γ) i x‖ ^ 2 ∂Manifold.frameVolume e.toFun ≤ δ := by
    intro l _ γ hev hu hγ δ hδ
    have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
    have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
      ⟨(isCompact_univ (X := M)).measure_lt_top⟩
    set V := (Manifold.frameVolume e.toFun).real univ
    obtain ⟨t, ht, htu⟩ := (hev.and (eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (hu i)
      (√(δ / (3 * V + 1))) (Real.sqrt_pos.2 (div_pos hδ (by positivity))))).exists
    refine ⟨A t, ht, (integral_mono (g := fun _ => 3 * (δ / (3 * V + 1))) (integrable_form_sq
      fun i => (ht i).1.continuous.sub (hγ i)) (integrable_const _) fun x => ?_).trans ?_⟩
    · refine (Finset.sum_le_sum (g := fun _ => δ / (3 * V + 1)) fun i _ => ?_).trans_eq (by simp)
      rw [← Real.sq_sqrt (show 0 ≤ δ / (3 * V + 1) by positivity)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      simp only [Pi.sub_apply]
      rw [← dist_eq_norm, dist_comm]
      exact (htu i x).le
    · rw [integral_const, smul_eq_mul, show V * (3 * (δ / (3 * V + 1))) =
        δ * (3 * V) / (3 * V + 1) by ring, div_le_iff₀ (by positivity)]
      nlinarith
  have hforceG := hc.exists_force_limit (lam := lam) hek hone hG hiso hGiso hβ' hβ hβ' hlim' hlim
    (hrel0 β') hrell (happrox hconnl hlim' hβ') hlimG
  have hforceH := hc.exists_force_limit (lam := lam) hek hH hone hHiso hiso hβ' hβ hβ hlim' hlim
    hrelr (hrel0 β) (happrox hconnr hlim hβ) hlimH
  have h2 : hc.HasOrder 2 :=
    hc.hasOrder_two hek heig hKG hKH hGiso hHiso hlimG hlimH hforceG hforceH
  -- sequences of times on the two sides
  obtain ⟨C₀, hC₀⟩ := hc.exists_powerSum_difference_le h2 ha' hat htb hb'
  obtain ⟨u, -, hu', hulim⟩ := exists_seq_strictAnti_tendsto' (sub_pos.2 hat)
  obtain ⟨w, -, hw', hwlim⟩ := exists_seq_strictAnti_tendsto' (sub_pos.2 htb)
  set sl : ℕ → ℝ := fun k => t₀ - u k
  set sr : ℕ → ℝ := fun k => t₀ + w k
  have hsl : Tendsto sl atTop (𝓝[<] t₀) := tendsto_nhdsWithin_iff.2
    ⟨by simpa [sl] using hulim.const_sub t₀, Eventually.of_forall fun k => sub_lt_self _ (hu' k).1⟩
  have hsr : Tendsto sr atTop (𝓝[>] t₀) := tendsto_nhdsWithin_iff.2
    ⟨by simpa [sr] using hwlim.const_add t₀,
      Eventually.of_forall fun k => lt_add_of_pos_right _ (hw' k).1⟩
  have hslI : ∀ k, sl k ∈ Ioo a' b' \ {t₀} := fun k =>
    ⟨⟨by linarith [(hu' k).2], by linarith [(hu' k).1]⟩, (sub_lt_self _ (hu' k).1).ne⟩
  have hsrI : ∀ k, sr k ∈ Ioo a' b' \ {t₀} := fun k =>
    ⟨⟨by linarith [(hw' k).1], by linarith [(hw' k).2]⟩, (lt_add_of_pos_right _ (hw' k).1).ne'⟩
  have hsub : Ioo a' b' \ {t₀} ⊆ Ioo a b \ {t₀} := fun x hx =>
    ⟨⟨ha'.trans hx.1.1, hx.1.2.trans hb'⟩, hx.2⟩
  -- the bound of a component of the connection
  have hjetA : ∀ n, hc.HasOrder n → ∃ C, ∀ t ∈ Ioo a' b' \ {t₀}, formJet e n (A t) ≤ C := fun n hn => by
    obtain ⟨D, hD⟩ := hc.exists_powerSum_difference_le hn ha' hat htb hb'
    obtain ⟨p, hp, hjet⟩ := exists_jetNorm_le_powerSum (e := e) isConnection_trivial n
    obtain ⟨q, hq, hform⟩ := exists_formJet_le_jetNorm_formField (e := e) n
    refine ⟨q * (p * D), fun t ht => (hform _ (hA' t (hsub ht))).trans
      (mul_le_mul_of_nonneg_left ?_ hq)⟩
    refine (hjet _).trans (mul_le_mul_of_nonneg_left ?_ hp)
    have h : differenceField e 0 A t = formField e (A t) (hA' t (hsub ht)) := by
      simp only [differenceField]
      rw [dif_pos (by simpa using hA' t (hsub ht))]
      simp only [sub_zero]
    exact h ▸ hD t ht
  set mulH := ContinuousLinearMap.mul ℝ ℍ[ℝ]
  have hθ : ∀ (n : ℕ) (χ : ℕ → M → ℍ[ℝ]) (C : ℝ), (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (χ k)) →
      (∀ k t, t ∈ Ioo a' b' \ {t₀} → ∀ i,
        jetNorm e.toFun n (fun x => mulH (χ k x) (A t i x)) ≤ C ∧
          jetNorm e.toFun n (fun x => mulH (A t i x) (χ k x)) ≤ C) →
      ∀ k i, jetNorm e.toFun n (fun x => χ k x * A (sl k) i x - A (sr k) i x * χ k x) ≤ C + C := by
    intro n χ C hχ hC k i
    refine (jetNorm_sub_le e.isFrame n
      (contMDiff_mul_quaternion (hχ k) (hA' _ (hsub (hslI k)) i).1)
      (contMDiff_mul_quaternion (hA' _ (hsub (hsrI k)) i).1 (hχ k))).trans
      (add_le_add (hC k _ (hslI k) i).1 (hC k _ (hsrI k) i).2)
  -- approximants of the second order
  have hq2 : ∃ (C : ℝ) (χ : ℕ → M → ℍ[ℝ]), (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (χ k)) ∧
      (∀ k, jetNorm e.toFun 2 (χ k) ≤ C) ∧
      Tendsto (fun k => meanNorm e.toFun (χ k - φs k)) atTop (𝓝 0) := by
    obtain ⟨J, hJ⟩ := hjetA 2 h2
    obtain ⟨K', R, -, hR0, -, hR, -⟩ := hc.exists_bounds
    have hbd : ∀ {f : ℕ → M → ℍ[ℝ]} {f₀ : M → ℍ[ℝ]}, (∀ k, Continuous (f k)) →
        TendstoUniformly f f₀ atTop → ∃ B, ∀ k, meanNorm e.toFun (f k) ≤ B := fun {f f₀} hf hf0 => by
      have hc0 : Continuous f₀ := hf0.continuous (Eventually.of_forall hf).frequently
      obtain ⟨B, hB⟩ := (tendsto_meanNorm_sub_of_tendstoUniformly (e := e) hf0).bddAbove_range
      refine ⟨B + meanNorm e.toFun f₀, fun k => ?_⟩
      have h := meanNorm_add_le (e := e.toFun) e.isFrame ((hf k).sub hc0) hc0
      rw [sub_add_cancel] at h
      linarith [hB ⟨k, rfl⟩]
    obtain ⟨B₀, hB₀⟩ := hbd (fun k => (hφs k).1.continuous) hlimφ
    choose B hB using fun i => hbd (fun k => (e.contMDiff_deriv i (hφs k).1).continuous) (hdφ i)
    set L := ‖mulH‖ * (1 * |J| + R * (B₀ + ∑ i, B i))
    refine hc.exists_approximants_succ_of_crossing hφs hlimφ hdφ hlim' hlim hsl hsr
      (fun k => hsub (hslI k)) (fun k => hsub (hsrI k)) (fun k => (hφs k).1)
      (by simp [meanNorm]) (hθ 1 φs L (fun k => (hφs k).1) fun k t ht i => ?_)
    have hA1 : jetNorm e.toFun 1 (A t i) ≤ |J| :=
      ((jetNorm_le_formJet 1 _ i).trans (formJet_mono one_le_two _)).trans
        ((hJ t ht).trans (le_abs_self J))
    have hφ1 : jetNorm e.toFun 1 (φs k) ≤ B₀ + ∑ i, B i :=
      add_le_add (hB₀ k) (Finset.sum_le_sum fun i _ => hB i k)
    constructor
    · exact (jetNorm_one_bilin_le_sup mulH (hφs k).1 (hA' t (hsub ht) i).1
        (fun x => ((hφs k).2 x).le) (hR t (hsub ht) i) zero_le_one hR0).trans
        (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hA1 zero_le_one)
          (mul_le_mul_of_nonneg_left hφ1 hR0)) (norm_nonneg _))
    · refine (jetNorm_one_bilin_le_sup mulH (hA' t (hsub ht) i).1 (hφs k).1
        (hR t (hsub ht) i) (fun x => ((hφs k).2 x).le) hR0 zero_le_one).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [add_comm]
      exact add_le_add (mul_le_mul_of_nonneg_left hA1 zero_le_one)
        (mul_le_mul_of_nonneg_left hφ1 hR0)
  -- the induction
  have hind : ∀ n, 2 ≤ n → hc.HasOrder n ∧ ∃ (C : ℝ) (χ : ℕ → M → ℍ[ℝ]),
      (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (χ k)) ∧ (∀ k, jetNorm e.toFun n (χ k) ≤ C) ∧
      Tendsto (fun k => meanNorm e.toFun (χ k - φs k)) atTop (𝓝 0) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨h2, hq2⟩
    | succ n hn ih =>
      obtain ⟨hord, C, χ, hχ, hχb, hχl⟩ := ih
      obtain ⟨J, hJ⟩ := hjetA n hord
      obtain ⟨W, hW, hWb⟩ := exists_jetNorm_bilin_le e.isFrame finrank_euclideanSpace_fin mulH n hn
      obtain ⟨C', χ', hχ', hχ'b, hχ'l⟩ :=
        hc.exists_approximants_succ_of_crossing hφs hlimφ hdφ hlim' hlim hsl hsr
          (fun k => hsub (hslI k)) (fun k => hsub (hsrI k)) hχ hχl
          (hθ n χ (W * (|C| * |J|)) hχ fun k t ht i => by
            have h1 : jetNorm e.toFun n (A t i) ≤ |J| :=
              (jetNorm_le_formJet n _ i).trans ((hJ t ht).trans (le_abs_self J))
            have h2 : jetNorm e.toFun n (χ k) ≤ |C| := (hχb k).trans (le_abs_self C)
            constructor
            · exact (hWb _ (hχ k) _ (hA' t (hsub ht) i).1).trans (mul_le_mul_of_nonneg_left
                (mul_le_mul h2 h1 (jetNorm_nonneg _ _) (abs_nonneg C)) hW)
            · refine (hWb _ (hA' t (hsub ht) i).1 _ (hχ k)).trans (mul_le_mul_of_nonneg_left ?_ hW)
              rw [mul_comm |C|]
              exact mul_le_mul h1 h2 (jetNorm_nonneg _ _) (abs_nonneg J))
      refine ⟨?_, C', χ', hχ', hχ'b, hχ'l⟩
      set S := ((starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      have hSχ : Tendsto (fun k => meanNorm e.toFun
          ((fun x => S (χ' k x)) - fun x => star (φs k x))) atTop (𝓝 0) := by
        refine squeeze_zero (fun k => ENNReal.toReal_nonneg) (fun k => ?_) hχ'l
        exact (meanNorm_le_mul e.isFrame ((hχ' k).continuous.sub (hφs k).1.continuous) zero_le_one
          fun x => by simp [S, ← star_sub]).trans_eq (one_mul _)
      exact hc.hasOrder_succ hek heig hn hord
        (hgl.exists_sum_sq_pow_le hek heig hn hG hχ' hχ'b hχ'l)
        (hgr.exists_sum_sq_pow_le hek heig hn hH (χ := fun k x => S (χ' k x))
          (fun k => S.contMDiff.comp (hχ' k))
          (fun k => (jetNorm_clm_le e.isFrame S (n + 1) (hχ' k)).trans
            (mul_le_mul_of_nonneg_left (hχ'b k) (norm_nonneg S))) hSχ) hlimG hlimH
  obtain ⟨C, hC⟩ := hjetA (max m 2) (hind _ (le_max_right m 2)).1
  exact ⟨C, fun t ht hne => (formJet_mono (le_max_left m 2) _).trans (hC t ⟨ht, hne⟩)⟩

end FarTopology.InstantonClosed
