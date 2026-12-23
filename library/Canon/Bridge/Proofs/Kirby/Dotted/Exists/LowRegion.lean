/-
Low regions of handle orders from planar models.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.Region
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.SourceBasin
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.LowOrder
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.LowPart
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.Transfer

/-!
# Low regions of handle orders

A low system on space with as many saddles as a handle order has saddles of index one is carried
into the low part of the order, conjugating the flows off a small ball about the source.  The
order, changed in the image of that ball, then has the model's flow on the whole low part, and a
hollow ball that is transversal to the model gives a low region of the changed order.

## Main results

* `Canon.IsHandleOrder.exists_isLowRegion_of_model`
-/

open Set Filter Function Metric Real Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Compactly many orbits going below a level are below it at one time. -/
private theorem exists_time_forall_lt {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
    [IsManifold (𝓡 4) ∞ M] [T2Space M] {f : M → ℝ} {X : M → E4} {φ : ℝ → M → M} {a b : ℝ}
    (h : IsHandleOrder f X φ a b) {C : Set M} (hC : IsCompact C)
    (hsub : C ⊆ sublevelOrbits f φ a) : ∃ T, ∀ x ∈ C, f (φ T x) < a := by
  refine (hC.induction_on (p := fun S => ∀ᶠ T in atBot, ∀ x ∈ S, f (φ T x) < a)
    (by simp) (fun S S' hS h' => h'.mono fun T hT x hx => hT x (hS hx))
    (fun S S' h1 h2 => ?_) fun x hx => ?_).exists
  · filter_upwards [h1, h2] with T hT hT' x hx
    exact hx.elim (hT x) (hT' x)
  · obtain ⟨t, ht⟩ := hsub hx
    have hcont : Continuous fun y => f (φ t y) :=
      h.isMorse.1.continuous.comp (h.isFlow.contMDiff_time t).continuous
    refine ⟨{y | f (φ t y) < a}, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt hcont continuous_const).mem_nhds ht), ?_⟩
    filter_upwards [eventually_le_atBot t] with T hT y hy
    exact (h.isGradientLike.monotone_height h.isFlow h.isMorse.1 y hT).trans_lt hy

variable {W : Type*} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  [T2Space W] [CompactSpace W]

omit [CompactSpace W] in
/-- The orbits of a low part stay in it. -/
private theorem lowBasin_flow {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
    [IsManifold (𝓡 4) ∞ M] {X : M → E4} {φ : ℝ → M → M} (hφ : IsFlowOf φ X) {p : M} {κ : Type*}
    {v : κ → M} {x : M} (hx : x ∈ lowBasin φ p v) (t : ℝ) : φ t x ∈ lowBasin φ p v := by
  have key : ∀ {q}, Tendsto (fun s => φ s x) atBot (𝓝 q) →
      Tendsto (fun s => φ s (φ t x)) atBot (𝓝 q) := fun H =>
    (H.comp (tendsto_atBot_add_const_right _ t tendsto_id)).congr fun s => hφ.map_add s t x
  exact hx.imp key (Exists.imp fun _ => key)

/-- A low system on space that a hollow ball cuts transversally gives, for a handle order with as
many saddles of index one, a handle order equal to it from the lower level on and a low region of
that one. -/
theorem IsHandleOrder.exists_isLowRegion_of_model {k : ℕ} {c : Fin k → ℂ} {ε : ℝ}
    {Y : E4 → E4} {ψ : ℝ → E4 → E4} {z : Fin k → E4} (hY : IsLowSystem Y ψ 0 z)
    (hconf : Kirby.IsDotConfiguration (range c) ε) (hc : Injective c)
    (hsub : Kirby.squeezedHollow c ε 1 ⊆ lowBasin ψ 0 z)
    (hzero : ∀ η ∈ Ioc (0 : ℝ) 1,
      0 ∈ Kirby.openSqueezedHollow c ε η ∧ ∀ u, z u ∈ Kirby.openSqueezedHollow c ε η)
    (hout : ∀ η ∈ Ioc (0 : ℝ) 1, ∀ p ∈ Kirby.squeezedHollow c ε η, Kirby.stretchSq η p = 1 →
      ∃ d > 0, HasDerivAt (fun t => Kirby.stretchSq η (ψ t p)) d 0)
    (hin : ∀ p ∈ Kirby.squeezedHollow c ε 1, ∀ i, ‖Kirby.secondCoord p - c i‖ = ε →
      ∃ d < 0, HasDerivAt (fun t => ‖Kirby.secondCoord (ψ t p) - c i‖ ^ 2) d 0)
    {f : W → ℝ} {X : W → E4} {φ : ℝ → W → W} {a b : ℝ} (h : IsHandleOrder f X φ a b)
    (hk : {q | IsLinearZero X q 1}.ncard = k) (o : Manifold.Orientation (𝓡 4) W) :
    ∃ (f' : W → ℝ) (X' : W → E4) (φ' : ℝ → W → W) (Φ : E4 → W) (U : Set E4),
      IsHandleOrder f' X' φ' a b ∧ (∀ x, f' x < a ↔ f x < a) ∧
      (∀ x, a ≤ f x → f' x = f x ∧ X' x = X x) ∧ Kirby.IsLowRegion o f' φ' a c ε Φ U := by
  obtain ⟨p, hp, -⟩ := h.existsUnique_source
  have := h.finite_saddles
  obtain ⟨n, ⟨e₀⟩⟩ := Finite.exists_equiv_fin {q // IsLinearZero X q 1}
  obtain rfl : n = k := (Nat.card_eq_of_equiv_fin e₀).symm.trans
    ((Nat.card_coe_set_eq {q | IsLinearZero X q 1}).trans hk)
  set v : Fin n → W := fun u => e₀.symm u
  have hsys : IsLowSystem X φ p v :=
    { isFlow := h.isFlow
      contMDiff_field := h.isGradientLike.1
      source := hp
      saddle := fun u => (e₀.symm u).2
      injective := Subtype.val_injective.comp e₀.symm.injective
      branch := fun u => (h.isLowSystem hp).branch (e₀.symm u) }
  have hlow : lowBasin φ p v = sublevelOrbits f φ a := by
    rw [sublevelOrbits, ← h.lowBasin_eq hp]
    ext x
    exact or_congr_right
      ⟨fun ⟨u, hu⟩ => ⟨e₀.symm u, hu⟩, fun ⟨q, hq⟩ => ⟨e₀ q, by simpa [v] using hq⟩⟩
  -- the map of the low parts
  obtain ⟨E₀, hE⟩ := hY.exists_isPositiveBasinMap (standardOrientation 4) (by norm_num)
  have hN : E₀ '' closedBall 0 1 ∈ 𝓝 (0 : E4) := by
    have := hE.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap.image_mem_nhds
      (closedBall_mem_nhds (0 : E4) one_pos)
    rwa [hE.map_zero] at this
  obtain ⟨e, e', K, ⟨hto, hfrom, hleft, hright⟩, hBo, hloc, -, he0, hev, ⟨-, -, hKN, -⟩,
    hcomm, -⟩ := hY.exists_diffeo (by norm_num : 2 ≤ 3) hsys (standardOrientation 4) o.toOther hN
  set D : Set E4 := lowBasin ψ 0 z
  have hEr : range E₀ ⊆ D := fun x hx => .inl (hE.mem_range_iff.1 hx)
  obtain ⟨L, hL, hLi, hLD⟩ :=
    exists_compact_between (Kirby.isCompact_squeezedHollow one_pos le_rfl) hBo hsub
  have hEc : Continuous E₀ := hE.isLocalDiffeomorph.contMDiff.continuous
  -- one time carries a compact piece below the level
  obtain ⟨T, hT⟩ : ∃ T, ∀ y ∈ L ∪ E₀ '' closedBall 0 3, f (φ T (e y)) < a := by
    have hC : L ∪ E₀ '' closedBall 0 3 ⊆ D :=
      union_subset hLD ((image_subset_range _ _).trans hEr)
    obtain ⟨T, hT⟩ := exists_time_forall_lt h ((hL.union
      ((isCompact_closedBall _ _).image hEc)).image_of_continuousOn (fun y hy =>
        (hloc y (hC hy)).1.contMDiffAt.continuousAt.continuousWithinAt))
      (by rintro _ ⟨y, hy, rfl⟩; exact hlow ▸ hto (hC hy))
    exact ⟨T, fun y hy => hT _ (mem_image_of_mem e hy)⟩
  set Φ : E4 → W := fun y => φ T (e y)
  have hΦd : ∀ y ∈ D, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ Φ y := fun y hy =>
    (hloc y hy).1.comp (K := 𝓡 4) (P := W) (g := φ T)
      (hg := h.isFlow.isLocalDiffeomorph_time T _)
  have hΦinj : InjOn Φ D := fun x hx y hy he => hleft.injOn hx hy (by
    rw [← h.isFlow.neg_apply T (e x), show φ T (e x) = φ T (e y) from he, h.isFlow.neg_apply])
  have hΦ0 : Φ 0 = p := by simp only [Φ, he0, hsys.flow_source]
  have hΦv : ∀ u, Φ (z u) = v u := fun u => by simp only [Φ, hev, hsys.flow_saddle]
  have hΦto : ∀ x ∈ sublevelOrbits f φ a, ∃ y ∈ D, Φ y = x := fun x hx => by
    have hx' : φ (-T) x ∈ lowBasin φ p v := lowBasin_flow h.isFlow (hlow.symm ▸ hx) _
    refine ⟨e' (φ (-T) x), hfrom hx', ?_⟩
    simp only [Φ, hright hx', h.isFlow.apply_neg]
  have hΦflow : ∀ y ∈ D, y ∉ K → ∀ t, 0 ≤ t → Φ (ψ t y) = φ t (Φ y) := fun y hy hyK t ht => by
    simp only [Φ, hcomm y hy hyK t ht, ← h.isFlow.map_add, add_comm]
  -- the new handle order
  set G : E4 → W := fun u => Φ (E₀ u)
  have hGd : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ G := fun u =>
    (hE.isLocalDiffeomorph u).comp (K := 𝓡 4) (P := W) (g := Φ)
      (hg := hΦd _ (hEr (mem_range_self u)))
  have hGinj : Injective G := fun x y he =>
    hE.injective (hΦinj (hEr (mem_range_self x)) (hEr (mem_range_self y)) he)
  have hG0 : G 0 = p := by simp only [G, hE.map_zero, hΦ0]
  have hnotK : ∀ u : E4, 1 < ‖u‖ → E₀ u ∉ K := fun u hu hK => by
    obtain ⟨w, hw, he⟩ := hKN hK
    rw [← hE.injective he, ← not_le] at hu
    exact hu (mem_closedBall_zero_iff.1 hw)
  have hrad : ∀ u, 1 < ‖u‖ → X (G u) = differential (𝓡 4) (𝓡 4) G u u := fun u hu => by
    set s := -log ‖u‖ / 2
    have hu0 : 0 < ‖u‖ := one_pos.trans hu
    have hs : s < 0 := by have := Real.log_pos hu; simp only [s]; linarith
    have hus : 1 < ‖exp s • u‖ := by
      rw [norm_smul, norm_of_nonneg (exp_pos _).le, ← exp_log hu0, ← exp_add]
      exact one_lt_exp_iff.2 (by have := Real.log_pos hu; simp only [s]; linarith)
    have hstep : ∀ t, s ≤ t → G (exp t • u) = φ (t - s) (G (exp s • u)) := fun t ht => by
      rw [show exp t • u = exp (t - s) • exp s • u by rw [smul_smul, ← exp_add, sub_add_cancel]]
      change Φ (E₀ (exp (t - s) • exp s • u)) = _
      rw [hE.map_exp_smul]
      exact hΦflow _ (hEr (mem_range_self _)) (hnotK _ hus) _ (sub_nonneg.2 ht)
    have hgerm : (fun t => G (exp t • u)) =ᶠ[𝓝 0] fun t => φ t (G u) := by
      filter_upwards [eventually_ge_nhds hs] with t ht
      have h0 := hstep 0 hs.le
      rw [exp_zero, one_smul] at h0
      rw [hstep t ht, h0, zero_sub, ← h.isFlow.map_add t (-s), sub_eq_add_neg]
    have hγ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) (fun t : ℝ => exp t • u) 0
        (ContinuousLinearMap.toSpanSingleton ℝ (exp 0 • u)) :=
      ((hasDerivAt_exp 0).smul_const u).hasFDerivAt.hasMFDerivAt
    have h1 := (((hGd _).mdifferentiableAt (by simp)).hasMFDerivAt.comp 0 hγ).congr_of_eventuallyEq
      hgerm.symm
    have h2 := h.isFlow.isIntegralCurve (G u) 0
    have he := DFunLike.congr_fun (hasMFDerivAt_unique h2 h1) (1 : ℝ)
    simp only [h.isFlow.map_zero] at he
    change (1 : ℝ) • X (G u) =
      differential (𝓡 4) (𝓡 4) G (exp 0 • u) ((1 : ℝ) • (exp 0 • u)) at he
    rw [exp_zero] at he
    simpa only [one_smul] using he
  have hfix : ∀ {x}, IsCriticalPoint (𝓡 4) f x → ∀ t, φ t x = x := fun hx t =>
    h.isGradientLike.flow_eq_self h.isFlow hx t
  have hcrit : ∀ u, IsCriticalPoint (𝓡 4) f (G u) → u = 0 := fun u hu => by
    have hmem : G u ∈ lowBasin φ p v :=
      lowBasin_flow h.isFlow (hto (hEr (mem_range_self u))) T
    rcases hmem with hl | ⟨j, hl⟩ <;> simp only [hfix hu, tendsto_const_nhds_iff] at hl
    · exact hGinj (hl.trans hG0.symm)
    · have he : E₀ u = z j := hΦinj (hEr (mem_range_self u))
        (.inr ⟨j, by simp only [hY.flow_saddle]; exact tendsto_const_nhds⟩)
        (hl.trans (hΦv j).symm)
      have hzr : z j ∈ range E₀ := ⟨u, he⟩
      have := hE.mem_range_iff.1 hzr
      simp only [hY.flow_saddle, tendsto_const_nhds_iff] at this
      exact absurd this (hY.saddle_ne_source j)
  obtain ⟨f', X', φ', h', heq, hB, hflow⟩ := h.exists_radialBasin hGd hGinj (hG0.symm ▸ hp)
    (fun u hu => hT _ (.inr ⟨u, mem_closedBall_zero_iff.2 hu, rfl⟩)) hrad hcrit
  have hiff : ∀ x, f' x < a ↔ f x < a := fun x => by
    by_cases hx : x ∈ G '' closedBall 0 3
    · obtain ⟨u, hu, rfl⟩ := hx
      exact iff_of_true (hB _ ⟨u, hu, rfl⟩) (hT _ (.inr ⟨u, hu, rfl⟩))
    · rw [(heq x hx).1]
  have hhigh : ∀ x, a ≤ f x → f' x = f x ∧ X' x = X x := fun x hx => heq x fun hxB => by
    obtain ⟨u, hu, rfl⟩ := hxB
    exact hx.not_gt (hT _ (.inr ⟨u, hu, rfl⟩))
  -- the model flow on the whole low part
  have hconj : ∀ y ∈ D, ∀ t, φ' t (Φ y) = Φ (ψ t y) := fun y hy t => by
    by_cases hyr : y ∈ range E₀
    · obtain ⟨u, rfl⟩ := hyr
      rw [← hE.map_exp_smul]
      exact hflow t u
    · have hnr : ∀ s, ψ s y ∉ range E₀ := fun s hs => hyr (by
        simpa [hY.isFlow.neg_apply] using hE.flow_mem_range hs (-s))
      have hnK : ∀ s, ψ s y ∉ K := fun s hs => hnr s (image_subset_range _ _ (hKN hs))
      have hall : ∀ s, φ s (Φ y) = Φ (ψ s y) := fun s => by
        rcases le_total 0 s with hs | hs
        · exact (hΦflow y hy (by simpa [hY.isFlow.map_zero] using hnK 0) s hs).symm
        · have := hΦflow _ (lowBasin_flow hY.isFlow hy s) (hnK s) (-s) (neg_nonneg.2 hs)
          rw [hY.isFlow.neg_apply] at this
          rw [this, h.isFlow.apply_neg]
      rw [← hall t]
      refine h.isFlow.eq_of_forall_eq h'.isFlow h'.isGradientLike.1 (fun s => (heq _ ?_).2) t
      rintro ⟨u, -, hu⟩
      rw [hall] at hu
      exact hnr s (hΦinj (hEr (mem_range_self u)) (lowBasin_flow hY.isFlow hy s) hu ▸
        mem_range_self u)
  refine ⟨f', X', φ', Φ, interior L, h', hiff, hhigh, ?_⟩
  have hUD : interior L ⊆ D := interior_subset.trans hLD
  have hread : ∀ q ∈ interior L,
      (fun t => invFunOn Φ (interior L) (φ' t (Φ q))) =ᶠ[𝓝 0] fun t => ψ t q := fun q hq => by
    have hcont : Continuous fun t => ψ t q :=
      hY.isFlow.continuous.comp (Continuous.prodMk_left q)
    filter_upwards [hcont.continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds (by simpa [hY.isFlow.map_zero] using hq))] with t ht
    rw [hconj q (hUD hq)]
    exact (hΦinj.mono hUD).leftInvOn_invFunOn ht
  refine
    { config := hconf
      injective := hc
      isOpen := isOpen_interior
      hollow_subset := hLi
      injOn := hΦinj.mono hUD
      localDiffeo := fun q hq => hΦd q (hUD hq)
      oriented := fun q hq => ?_
      below := fun q hq => (hiff _).2 (hT q (.inl (interior_subset hq)))
      outward := fun η hη q hq hq1 => ?_
      inward := fun q hq i hi => ?_
      backward := fun η hη x hx => ?_ }
  · rw [Manifold.Orientation.preservesAt_iff_other]
    have hpos : PreservesOrientationAt (standardOrientation 4) o.toOther Φ q :=
      (h.isFlow.preservesOrientationAt_time o.toOther T (e q)).comp (hloc q (hUD hq)).2
        ((h.isFlow.contMDiff_time T).contMDiffAt.mdifferentiableAt (by simp))
        ((hloc q (hUD hq)).1.mdifferentiableAt (by simp))
    rw [← Manifold.Orientation.toOther_euclidean] at hpos
    exact hpos
  · obtain ⟨d, hd, hder⟩ := hout η hη q hq hq1
    exact ⟨d, hd, hder.congr_of_eventuallyEq
      ((hread q (hLi ((Kirby.squeezedHollow_mono hη.1 hη.2) hq))).mono fun t ht => by
        simp only [ht])⟩
  · obtain ⟨d, hd, hder⟩ := hin q hq i hi
    exact ⟨d, hd, hder.congr_of_eventuallyEq ((hread q (hLi hq)).mono fun t ht => by
      simp only [ht])⟩
  · obtain ⟨q, hqc, hlim⟩ := h'.isGradientLike.exists_tendsto_atBot h'.isFlow h'.isMorse x
    have hle : f' q ≤ f' (φ' 0 x) :=
      (h'.isGradientLike.monotone_height h'.isFlow h'.isMorse.1 x).le_of_tendsto
        ((h'.isMorse.1.continuous.tendsto q).comp hlim) 0
    rw [h'.isFlow.map_zero] at hle
    have hqa : f q < a := (hiff q).1 ((hle.trans hx).lt_of_ne (h'.ne_low hqc))
    obtain ⟨y, hy, rfl⟩ := hΦto q ⟨0, by rwa [h.isFlow.map_zero]⟩
    have hyfix : ∀ t, ψ t y = y := fun t => hΦinj (lowBasin_flow hY.isFlow hy t) hy (by
      rw [← hconj y hy, h'.isGradientLike.flow_eq_self h'.isFlow hqc])
    have hyo : y ∈ Kirby.openSqueezedHollow c ε η := by
      rcases hy with hl | ⟨j, hl⟩ <;> simp only [hyfix, tendsto_const_nhds_iff] at hl
      exacts [hl ▸ (hzero η hη).1, hl ▸ (hzero η hη).2 j]
    obtain ⟨Ψ, hyΨ, hΨ⟩ := hΦd y hy
    have hnhds : Φ '' Kirby.openSqueezedHollow c ε η ∈ 𝓝 (Φ y) := by
      refine mem_of_superset ((Ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        (Ψ.open_source.inter Kirby.isOpen_openSqueezedHollow) inter_subset_left).mem_nhds
          ⟨y, ⟨hyΨ, hyo⟩, (hΨ hyΨ).symm⟩) ?_
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨w, hw.2, hΨ hw.1⟩
    obtain ⟨t, ht, ht0⟩ := ((hlim.eventually hnhds).and (eventually_le_atBot 0)).exists
    exact ⟨t, ht0, ht⟩

end Canon

end
