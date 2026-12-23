/-
Small components of nearly holomorphic maps in the domain of their limit.
-/
import Canon.Lemmas.BareCurves.ImmersedArea
import Canon.Lemmas.BareCurves.Sheets.Levels
import Canon.Lemmas.BareCurves.Sheets.MapKernel
import Canon.Lemmas.BareCurves.Sheets.Unordered
import Canon.Lemmas.BareCurves.ThinFibres

/-!
# Small components in the domain of a limit

A limit of nearly holomorphic maps may be constant on a continuum, so a part of a near map with a
small image may be large in the domain of the limit.  Almost all fibres are totally disconnected,
though.

## Main results

* `BareCurves.HasLimits.isLimitArea`: measures that depend continuously on the map are limits of
  areas.
* `BareCurves.exists_forall_mem_of_isPreconnected`: off a part of small area, connected sets with
  small images are small in the domain of the limit.
-/

open Filter Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Near

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] {L : Set X} {w : X → V}
  {u v : BareMap L} {W : Set u.carrier} {ψ : u.carrier → v.carrier} {δ b : ℝ} {c : V}

/-- Over a ball that does not meet the image of `W`, the domain of a near map is embedded. -/
private theorem exists_notMem_of_isCloseOff
    (h : BareMap.IsExactOff W {x | ‖w x.2 - w (u.toFun x.1)‖ < δ} ψ)
    (hW : ∀ y ∈ W, b ≤ ‖w (u.toFun y) - c‖) {x : v.carrier} (hx : ‖w (v.toFun x) - c‖ ≤ b - δ) :
    ∃ y ∉ W, ψ y = x ∧ ‖w (v.toFun x) - w (u.toFun y)‖ < δ := by
  by_cases h1 : x ∈ ψ '' Wᶜ
  · obtain ⟨y, hy, rfl⟩ := h1
    exact ⟨y, hy, rfl, h.2.1 y hy⟩
  · obtain ⟨y, hy, h2⟩ := h.2.2 x h1
    have h2 : ‖w (v.toFun x) - w (u.toFun y)‖ < δ := h2
    rw [norm_sub_rev] at h2
    linarith [hW y hy, norm_sub_le_norm_sub_add_norm_sub (w (u.toFun y)) (w (v.toFun x)) c]

/-- A connected set over such a ball comes from a connected set in the domain of the limit. -/
private theorem mem_connectedComponentIn_of_isCloseOff
    (h : BareMap.IsExactOff W {x | ‖w x.2 - w (u.toFun x.1)‖ < δ} ψ)
    (hW : ∀ y ∈ W, b ≤ ‖w (u.toFun y) - c‖) {C : Set v.carrier} (hC : IsPreconnected C)
    (hCb : ∀ x ∈ C, ‖w (v.toFun x) - c‖ ≤ b - δ) {p p' : u.carrier} (hp : p ∉ W) (hp' : p' ∉ W)
    (hpC : ψ p ∈ C) (hpC' : ψ p' ∈ C) :
    p' ∈ connectedComponentIn {x | ‖w (u.toFun x) - c‖ < b} p := by
  obtain ⟨O, hO, hψ, -⟩ := h.1
  have h1 : (fun x : O => ψ x) '' {x : O | ψ x ∈ C ∧ (x : u.carrier) ∉ W} = C := by
    refine subset_antisymm (image_subset_iff.2 fun x hx => hx.1) fun x hx => ?_
    obtain ⟨y, hy, rfl, -⟩ := exists_notMem_of_isCloseOff h hW (hCb x hx)
    exact ⟨⟨y, hO hy⟩, ⟨hx, hy⟩, rfl⟩
  have h2 : IsPreconnected {x : O | ψ x ∈ C ∧ (x : u.carrier) ∉ W} :=
    hψ.isInducing.isPreconnected_image.1 (by rwa [h1])
  refine (h2.image _ continuous_subtype_val.continuousOn).subset_connectedComponentIn
    ⟨⟨p, hO hp⟩, ⟨hpC, hp⟩, rfl⟩ ?_ ⟨⟨p', hO hp'⟩, ⟨hpC', hp'⟩, rfl⟩
  rintro _ ⟨x, ⟨hx, hxW⟩, rfl⟩
  have h3 : ‖w (v.toFun (ψ x)) - w (u.toFun x)‖ < δ := h.2.1 x hxW
  rw [norm_sub_rev] at h3
  exact (norm_sub_le_norm_sub_add_norm_sub _ (w (v.toFun (ψ x))) _).trans_lt
    (by linarith [hCb _ hx])

end Near

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {L : Set X} {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J : ℝ → EndoField E X} {μ : ℝ → ∀ u : BareMap L, Measure u.carrier} {t : ℝ}

/-- The integrals of functions on the target converge. -/
theorem HasLimits.tendsto_integral_comp (hμ : HasLimits σ J μ) {u : BareMap L}
    {P : Finset u.carrier} {f : X → ℝ} (hf : Continuous f) :
    Tendsto (fun q : ℝ × Σ v : BareMap L, u.carrier → v.carrier =>
      ∫ x, f (q.2.1.toFun x) ∂μ q.1 q.2.1) (𝓝 t ×ˢ nearly (σ t) (J t) u P)
      (𝓝 (∫ p, f (u.toFun p) ∂μ t u)) := by
  have hfu := hf.comp u.continuous_toFun
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hfu.continuousOn
  refine hμ.tendsto_integral (B := B + 1) tendsto_id (fun q => hf.comp q.2.1.continuous_toFun) ?_
    hfu fun O hO hP ε hε => (Sheets.eventually_isNear hf hO hP hε).mono fun q hq => hq.abs_sub_le
  filter_upwards [Sheets.eventually_isNear (t := t) (P := P) hf isOpen_univ (subset_univ _) one_pos]
    with q hq x
  obtain ⟨p, -, h1⟩ := hq.exists_abs_sub_le x (by simp)
  have h2 := hB p (mem_univ p)
  rw [Real.norm_eq_abs] at h2
  exact (sub_le_iff_le_add'.1 (abs_sub_abs_le_abs_sub _ _)).trans (add_le_add h2 h1)

/-- Measures that depend continuously on the map are limits of areas. -/
theorem HasLimits.isLimitArea (hμ : HasLimits σ J μ)
    (hμ' : ∀ t (u : BareMap L), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
      (∀ p, 0 ≤ areaDensity (σ t) u p) → IsAreaMeasure u (σ t) (μ t u))
    (hJ : IsAlmostComplexStructure (J t)) (hσ : (σ t).IsTamed (J t)) (u : BareMap L)
    (P : Finset u.carrier) : IsLimitArea (σ t) (J t) u P (μ t u) :=
  ⟨hμ.1 t u, μ t, fun v hv => hμ' t v hv.1 (hv.areaDensity_nonneg hJ hσ), fun _ hf =>
    (hμ.tendsto_integral_comp hf).comp (tendsto_const_nhds.prodMk tendsto_id)⟩

variable [FiniteDimensional ℝ E] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {w : X → V}

/-- Almost the whole area off `L` belongs to a compact set of points whose fibres are totally
disconnected and do not meet `P`. -/
private theorem exists_isCompact_measure_lt {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
    {u : BareMap L} {P : Finset u.carrier} {μ : Measure u.carrier} [(nearly σ J u P).NeBot]
    (h : IsLimitArea σ J u P μ) (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (hL : IsClosed L) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : Set u.carrier, IsCompact D ∧ (∀ p ∈ D, u.toFun p ∉ L ∧
      IsTotallyDisconnected (u.toFun ⁻¹' {u.toFun p}) ∧ ∀ p' ∈ P, u.toFun p' ≠ u.toFun p) ∧
        μ.real ((u.toFun ⁻¹' L)ᶜ \ D) < ε := by
  have := h.1
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) u.carrier
  have h1 : ∀ᵐ p ∂μ, ∀ p' ∈ P, u.toFun p ∉ L → u.toFun p' ≠ u.toFun p := by
    refine (Filter.eventually_all_finset P).2 fun p' _ => measure_mono_null (fun p hp => ?_)
      (h.measure_preimage_eq_zero hw hJ hσ hL (c := fun _ => u.toFun p')
        (BoundedVariationOn.of_subsingleton (subsingleton_singleton (a := 0))))
    obtain ⟨h2, h3⟩ := Classical.not_imp.1 hp
    exact ⟨⟨0, rfl, not_not.1 h3⟩, h2⟩
  set N : Set u.carrier := toMeasurable μ {p | ¬((u.toFun p ∉ L →
    IsTotallyDisconnected (u.toFun ⁻¹' {u.toFun p})) ∧
      ∀ p' ∈ P, u.toFun p ∉ L → u.toFun p' ≠ u.toFun p)}
  have hN : μ N = 0 := (measure_toMeasurable _).trans
    ((h.ae_isTotallyDisconnected hw hJ hσ hL).and h1)
  have hG : MeasurableSet (u.toFun ⁻¹' L)ᶜ :=
    (hL.preimage u.continuous_toFun).measurableSet.compl
  obtain ⟨D, hD, hDc, hDε⟩ := (hG.diff (measurableSet_toMeasurable μ _)).exists_isCompact_sdiff_lt
    (measure_ne_top μ ((u.toFun ⁻¹' L)ᶜ \ N)) (ENNReal.ofReal_pos.2 hε).ne'
  refine ⟨D, hDc, fun p hp => ?_, ?_⟩
  · obtain ⟨h2, h3⟩ := hD hp
    obtain ⟨h4, h5⟩ := not_not.1 fun h4 => h3 (subset_toMeasurable μ _ h4)
    exact ⟨h2, h4 h2, fun p' hp' => h5 p' hp' h2⟩
  · refine (ENNReal.toReal_lt_of_lt_ofReal (lt_of_le_of_lt ?_ hDε))
    refine (measure_mono (t := ((u.toFun ⁻¹' L)ᶜ \ N) \ D ∪ N) fun p hp => ?_).trans
      ((measure_union_le _ _).trans_eq (by rw [hN, add_zero]))
    by_cases hpN : p ∈ N
    exacts [.inr hpN, .inl ⟨⟨hp.1, hpN⟩, hp.2⟩]

/-- **Small components of nearly holomorphic maps** near `u` are small in the domain of `u`, too,
off a part of small area. -/
theorem exists_forall_mem_of_isPreconnected (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : IsAlmostComplexStructure (J t)) (hσ : (σ t).IsTamed (J t)) (hL : IsClosed L)
    (hμ : HasLimits σ J μ) (hμ' : ∀ t (u : BareMap L), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
      (∀ p, 0 ≤ areaDensity (σ t) u p) → IsAreaMeasure u (σ t) (μ t u)) {u : BareMap L}
    {P : Finset u.carrier} (hu : (nearly (σ t) (J t) u P).NeBot) {K : Set X} (hK : IsCompact K)
    (hKL : Disjoint K L) {Q : Set (u.carrier × u.carrier)} (hQ : IsOpen Q) (hQ' : ∀ p, (p, p) ∈ Q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : Set u.carrier, IsCompact D ∧ Disjoint D ↑P ∧ ∃ r > 0,
      ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P,
        (μ q.1 q.2.1).real {x | q.2.1.toFun x ∈ K ∧ x ∉ q.2.2 '' D} ≤ ε ∧
        ∀ p ∈ D, ∀ p' ∈ D, ∀ C : Set q.2.1.carrier, IsPreconnected C → q.2.2 p ∈ C →
          q.2.2 p' ∈ C → (∀ x ∈ C, ‖w (q.2.1.toFun x) - w (q.2.1.toFun (q.2.2 p))‖ ≤ r) →
            (p, p') ∈ Q := by
  have := hμ.1
  have : TopologicalSpace.MetrizableSpace X := hw.isEmbedding.metrizableSpace
  set f : u.carrier → V := fun p => w (u.toFun p) with hf_def
  have hwc := hw.isEmbedding.continuous
  have hf (p : u.carrier) : Continuous fun x => ‖f x - f p‖ :=
    ((hwc.comp u.continuous_toFun).sub continuous_const).norm
  obtain ⟨D₀, hD₀c, hD₀, hD₀ε⟩ :=
    exists_isCompact_measure_lt (hμ.isLimitArea hμ' hJ hσ u P) hw hJ hσ hL hε
  -- small balls round the values of `u`
  have h1 : ∀ p ∈ D₀, ∃ b > 0, (∀ p' ∈ P, b < ‖f p' - f p‖) ∧
      ∀ y ∈ Qᶜ, y.2 ∉ connectedComponentIn {x | ‖f x - f p‖ < b} y.1 := fun p hp => by
    have h2 : {x | ‖f x - f p‖ = 0} = u.toFun ⁻¹' {u.toFun p} := by
      ext x
      simp [hf_def, sub_eq_zero, hw.isEmbedding.injective.eq_iff]
    have h3 := Sheets.eventually_notMem_connectedComponentIn (hf p) (fun _ => norm_nonneg _)
      (h2 ▸ (hD₀ p hp).2.1) hQ hQ'
    have h4 : ∀ᶠ b in 𝓝 (0 : ℝ), ∀ p' ∈ P, b < ‖f p' - f p‖ :=
      (Filter.eventually_all_finset P).2 fun p' hp' => gt_mem_nhds (norm_pos_iff.2
        (sub_ne_zero.2 fun h => (hD₀ p hp).2.2 p' hp' (hw.isEmbedding.injective h)))
    obtain ⟨b, h5, hb⟩ := (((h4.and h3).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    exact ⟨b, hb, h5⟩
  choose! b hb hbP hbQ using h1
  obtain ⟨T, hT, hT'⟩ := hD₀c.elim_nhds_subcover (fun p => {x | ‖f x - f p‖ < b p / 16})
    fun p hp => (isOpen_lt (hf p) continuous_const).mem_nhds (by
      simpa using hb p hp : ‖f p - f p‖ < b p / 16)
  obtain ⟨δ, h1, hδ⟩ : ∃ δ : ℝ, (∀ p ∈ T, δ < b p / 16) ∧ 0 < δ :=
    ((((Filter.eventually_all_finset T).2 fun p hp => gt_mem_nhds (by
      linarith [hb p (hT p hp)])).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  -- a function on the target that is one on the rest of `K`
  obtain ⟨F, hF0, hF1, hF⟩ := exists_continuous_zero_one_of_isClosed
    (s := L ∪ u.toFun '' D₀) (t := K ∩ ⋂ p ∈ T, {x | b p / 16 ≤ ‖w x - f p‖})
    (hL.union (hD₀c.image u.continuous_toFun).isClosed)
    (hK.isClosed.inter (isClosed_biInter fun p _ =>
      isClosed_le continuous_const (hwc.sub continuous_const).norm))
    (disjoint_left.2 fun x hx hx' => hx.elim (disjoint_left.1 hKL hx'.1) fun ⟨y, hy, hyx⟩ => by
      obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 (hT' hy)
      have h2 : b p / 16 ≤ ‖w x - f p‖ := mem_iInter₂.1 hx'.2 p hp
      exact h2.not_gt (hyx ▸ hyp : ‖w x - f p‖ < b p / 16))
  have hF2 : ∫ p, F (u.toFun p) ∂μ t u < ε := by
    have h2 : MeasurableSet ((u.toFun ⁻¹' L)ᶜ \ D₀) :=
      (hL.preimage u.continuous_toFun).measurableSet.compl.diff hD₀c.isClosed.measurableSet
    refine lt_of_le_of_lt ?_ hD₀ε
    rw [← integral_indicator_one h2]
    refine integral_mono ((F.continuous.comp u.continuous_toFun).integrable_of_hasCompactSupport
      (.of_compactSpace _)) ((integrable_const 1).indicator h2) fun p => ?_
    by_cases hp : p ∈ (u.toFun ⁻¹' L)ᶜ \ D₀
    · rw [indicator_of_mem hp]
      exact (hF _).2
    · rw [indicator_of_notMem hp]
      refine (hF0 ?_).le
      by_contra h3
      exact hp ⟨fun h4 => h3 (.inl h4), fun h4 => h3 (.inr ⟨p, h4, rfl⟩)⟩
  -- the parts over the balls
  have hW : IsOpen (⋂ p ∈ T, {x | b p < ‖f x - f p‖}) := isOpen_biInter_finset fun p _ =>
    isOpen_lt continuous_const (hf p)
  set W : Set u.carrier := ⋂ p ∈ T, {x | b p < ‖f x - f p‖}
  have hPW : ↑P ⊆ W := fun x hx => mem_iInter₂.2 fun p hp => hbP p (hT p hp) x hx
  have hWb : ∀ p ∈ T, ∀ y ∈ W, b p ≤ ‖f y - f p‖ := fun p hp y hy => (mem_iInter₂.1 hy p hp).le
  have hDW : ∀ p ∈ T, ∀ x, ‖f x - f p‖ ≤ b p / 8 → x ∉ W := fun p hp x hx hxW => by
    linarith [hWb p hp x hxW, hb p (hT p hp)]
  refine ⟨⋃ p ∈ T, {x | ‖f x - f p‖ ≤ b p / 8}, T.isCompact_biUnion fun p _ =>
    (isClosed_le (hf p) continuous_const).isCompact,
    disjoint_left.2 fun x hx hxP => ?_, δ, hδ, ?_⟩
  · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
    exact hDW p hp x hxp (hPW hxP)
  have hU : IsOpen {x : u.carrier × _ | ‖w x.2 - w (u.toFun x.1)‖ < δ} :=
    isOpen_lt ((hwc.comp continuous_snd).sub
      (hwc.comp (u.continuous_toFun.comp continuous_fst))).norm continuous_const
  have hnear : ∀ᶠ q in u.exactApproach P,
      BareMap.IsExactOff W {x | ‖w x.2 - w (u.toFun x.1)‖ < δ} q.2 :=
    mem_iInf_of_mem W (mem_iInf_of_mem ⟨hW, hPW⟩ (mem_iInf_of_mem _ (mem_iInf_of_mem
      ⟨hU, fun p => by simpa using hδ⟩ (mem_principal_self _))))
  filter_upwards [(hμ.tendsto_integral_comp F.continuous).eventually (gt_mem_nhds hF2),
    tendsto_snd.eventually (hnear.filter_mono inf_le_left)] with q h2 h3
  refine ⟨?_, fun p hp p' hp' C hC hpC hpC' hCr => ?_⟩
  · have h4 := mul_meas_ge_le_integral_of_nonneg (μ := μ q.1 q.2.1)
      (.of_forall fun x => (hF (q.2.1.toFun x)).1) ((F.continuous.comp
        q.2.1.continuous_toFun).integrable_of_hasCompactSupport (.of_compactSpace _)) 1
    rw [one_mul] at h4
    refine le_trans (measureReal_mono ?_) (h4.trans h2.le)
    rintro x ⟨hx, hxD⟩
    refine (hF1 ⟨hx, mem_iInter₂.2 fun p hp => ?_⟩).ge
    by_contra h5
    have h5 : ‖w (q.2.1.toFun x) - f p‖ < b p / 16 := not_le.1 h5
    obtain ⟨y, -, rfl, hy⟩ := exists_notMem_of_isCloseOff h3 (hWb p hp) (x := x)
      (by linarith [h1 p hp, hb p (hT p hp)])
    rw [norm_sub_rev] at hy
    refine hxD ⟨y, mem_iUnion₂.2 ⟨p, hp, (norm_sub_le_norm_sub_add_norm_sub _
      (w (q.2.1.toFun (q.2.2 y))) _).trans ?_⟩, rfl⟩
    linarith [h1 p hp]
  · obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 hp
    obtain ⟨y', hy', hpy'⟩ := mem_iUnion₂.1 hp'
    have h4 : ‖f p - f y‖ ≤ b y / 8 := hpy
    have h5 : ‖w (q.2.1.toFun (q.2.2 p)) - f p‖ < δ := h3.2.1 p (hDW y hy p hpy)
    by_contra h6
    refine hbQ y (hT y hy) (p, p') h6 (mem_connectedComponentIn_of_isCloseOff h3 (hWb y hy) hC
      (fun x hx => ?_) (hDW y hy p hpy) (hDW y' hy' p' hpy') hpC hpC')
    linarith [hCr x hx, h1 y hy, norm_sub_le_norm_sub_add_norm_sub (w (q.2.1.toFun x))
      (w (q.2.1.toFun (q.2.2 p))) (f y), norm_sub_le_norm_sub_add_norm_sub
        (w (q.2.1.toFun (q.2.2 p))) (f p) (f y)]

end BareCurves
