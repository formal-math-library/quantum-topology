/-
Splittings of functions adapted to a knot.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotSplit.Move

/-!
# Splittings keeping a knot are unique

The splitting sets which come from pseudo-gradients tangent to the knot exist, are kept by nearby
adapted functions, and any two of them are moved into each other by flows keeping the knot.  The
segment between two such fields is freed of bad connections without changing it on the knot away
from small neighbourhoods of the two ends; there it is changed back, which creates no connection,
as orbits near a minimum come from it and orbits near a maximum go to it.

## Main definitions

* `FloerAnalysis.KnotSplit.IsKnotSplittingSet K f U`: a splitting set by a tangent field.

## Main results

* `FloerAnalysis.IsKnotHeight.exists_isKnotSplittingSet`: existence.
* `FloerAnalysis.IsKnotHeight.isKnotMovable_of_isKnotSplittingSet`: uniqueness.
* `FloerAnalysis.KnotSplit.IsKnotSplittingSet.eventually_of_contMDiff`: stability.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.KnotSplit

variable {M : ClosedOrientedManifold 3} {K : Circle → M.carrier}

/-- The set `U` is the lower side of a splitting of `f` by a field tangent to the knot. -/
def IsKnotSplittingSet (K : Circle → M.carrier) (f : M.carrier → ℝ) (U : Set M.carrier) : Prop :=
  ∃ X h, IsSplitting f X h ∧ IsTangentField K X ∧ {x | h x < 0} = U

/-- A knot splitting set is a splitting set. -/
theorem IsKnotSplittingSet.isSplittingSet {f : M.carrier → ℝ} {U : Set M.carrier}
    (h : IsKnotSplittingSet K f U) : IsSplittingSet f U :=
  let ⟨X, k, hs, _, e⟩ := h
  ⟨X, k, hs, e⟩

/-- Near a strict local minimum `p` every descending orbit has no limit other than `p`, among a
finite set of points. -/
theorem exists_open_backward_limit_eq {g : M.carrier → ℝ} (hg : Continuous g) {p : M.carrier}
    (hmin : ∀ᶠ x in 𝓝[≠] p, g p < g x) {Z : Set M.carrier} (hZ : Z.Finite) :
    ∃ W, IsOpen W ∧ p ∈ W ∧ ∀ (γ : ℝ → M.carrier) (t₀ : ℝ), Continuous γ →
      Monotone (fun t => g (γ t)) → γ t₀ ∈ W → ∀ a ∈ Z, Tendsto γ atBot (𝓝 a) → a = p := by
  obtain ⟨N, hN, hNc, hNsub⟩ := exists_mem_nhds_isClosed_subset
    (Filter.inter_mem (eventually_nhdsWithin_iff.1 hmin)
      (((hZ.sdiff (t := {p})).isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl))
  have hfr : ∀ y ∈ frontier N, g p < g y := fun y hy =>
    (hNsub (hNc.frontier_subset hy)).1 fun (h : y = p) =>
      disjoint_left.1 disjoint_interior_frontier (mem_interior_iff_mem_nhds.2 (h ▸ hN)) hy
  obtain ⟨m, hpm, hm⟩ : ∃ m, g p < m ∧ ∀ y ∈ frontier N, m ≤ g y := by
    rcases (frontier N).eq_empty_or_nonempty with he | hne
    · exact ⟨g p + 1, lt_add_one _, by simp [he]⟩
    · obtain ⟨y, hy, hymin⟩ := (isClosed_frontier (s := N)).isCompact.exists_isMinOn hne
        hg.continuousOn
      exact ⟨g y, hfr y hy, fun z hz => hymin hz⟩
  refine ⟨interior N ∩ {x | g x < m}, isOpen_interior.inter (isOpen_lt hg continuous_const),
    ⟨mem_interior_iff_mem_nhds.2 hN, hpm⟩, fun γ t₀ hγ hmono ht₀ a ha hlim => ?_⟩
  have hsub : γ '' Iic t₀ ⊆ interior N := by
    refine (isPreconnected_Iic.image _ hγ.continuousOn).subset_left_of_subset_union
      isOpen_interior hNc.isOpen_compl (disjoint_compl_right.mono_left interior_subset) ?_
      ⟨γ t₀, mem_image_of_mem _ self_mem_Iic, ht₀.1⟩
    rintro _ ⟨t, ht, rfl⟩
    by_contra hout
    rw [mem_union, not_or, mem_compl_iff, not_not] at hout
    exact (hm (γ t) ⟨subset_closure hout.2, hout.1⟩).not_gt
      (lt_of_le_of_lt (hmono (mem_Iic.1 ht)) ht₀.2)
  have haN : a ∈ N := hNc.mem_of_tendsto hlim (Eventually.mono (Iic_mem_atBot t₀) fun t ht =>
    interior_subset (hsub (mem_image_of_mem _ ht)))
  exact not_not.1 fun hne => (hNsub haN).2 ⟨ha, hne⟩

/-- Two tangent pseudo-gradients are changed away from a closed set without critical points so
that they stay tangent and no field of their segment has a connection into the low points. -/
theorem _root_.FloerAnalysis.IsKnotHeight.exists_segment_hasNoConnection
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) {f : M.carrier → ℝ}
    (hf : IsKnotHeight K f) (hm : IsMorseFunction (𝓡 3) f) {X Y : M.carrier → EuclideanSpace ℝ
        (Fin 3)}
    (hX : IsPseudoGradient f X) (hY : IsPseudoGradient f Y) (hTX : IsTangentField K X)
    (hTY : IsTangentField K Y) {L : Set M.carrier} (hLc : IsClosed L)
    (hL : ∀ p, IsCriticalPoint (𝓡 3) f p → p ∉ L) :
    ∃ X' Y', IsPseudoGradient f X' ∧ IsPseudoGradient f Y' ∧ IsTangentField K X' ∧
      IsTangentField K Y' ∧ EqOn X' X L ∧ EqOn Y' Y L ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ φ : ℝ → M.carrier → M.carrier,
        IsFlowOf φ (fun x => (1 - u) • X' x + u • Y' x) →
          HasNoConnection (fun x => (1 - u) • X' x + u • Y' x) φ {p | IsLowCritical f p} := by
  have hfs := hf.contMDiff
  have hfin := hm.finite_setOf_isCriticalPoint
  obtain ⟨W₀, hW₀, h1W, hbwd⟩ := exists_open_backward_limit_eq hfs.continuous
    ((eventually_lt_of_chartHessian_pos hm hf.source_critical (.inl rfl) fun v hv => by
      simpa using hf.source_pos v hv).mono fun x hx => by simpa using hx) hfin
  obtain ⟨W₁, hW₁, h2W, hfwd⟩ := exists_open_backward_limit_eq (g := fun x => -f x)
    hfs.continuous.neg
    ((eventually_lt_of_chartHessian_pos hm hf.sink_critical (.inr rfl) fun v hv => by
      simpa using hf.sink_neg v hv).mono fun x hx => by simpa using hx) hfin
  obtain ⟨C, hCc, hC, hCW⟩ := exists_compact_between
    (toFinite {K 1, K (-1)}).isCompact (hW₀.union hW₁)
    (insert_subset (Or.inl h1W) (singleton_subset_iff.2 (Or.inr h2W)))
  set L' := L ∪ range K \ interior C
  have hL' : ∀ p, IsCriticalPoint (𝓡 3) f p → p ∉ L' := fun p hp h => by
    rcases h with h | ⟨⟨z, rfl⟩, hz⟩
    · exact hL p hp h
    · rcases hf.eq_or_eq_of_isCriticalPoint hK.isImmersion.contMDiff hp with rfl | rfl
      exacts [hz (hC (mem_insert _ _)), hz (hC (Or.inr rfl))]
  obtain ⟨X₁, Y₁, hX₁, hY₁, hXL, hYL, hno⟩ := hX.exists_segment_hasNoConnection hY hm
    (hLc.union ((isCompact_range hK.isEmbedding.continuous).isClosed.sdiff isOpen_interior)) hL'
  obtain ⟨ρ, hρ0, hρ1, hρI⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := (⊤ : ℕ∞))
    (hW₀.union hW₁).isClosed_compl (isClosed_closure (s := interior C))
    (disjoint_left.2 fun x hx hxC => hx (hCW (by
      have := closure_mono interior_subset hxC
      rwa [hCc.isClosed.closure_eq] at this)))
  set X' : M.carrier → EuclideanSpace ℝ (Fin 3) := fun x => ρ x • X x + (1 - ρ x) • X₁ x
  set Y' : M.carrier → EuclideanSpace ℝ (Fin 3) := fun x => ρ x • Y x + (1 - ρ x) • Y₁ x
  have hmix : ∀ {A B : M.carrier → EuclideanSpace ℝ (Fin 3)}, IsPseudoGradient f A →
      IsPseudoGradient f B → IsPseudoGradient f fun x => ρ x • A x + (1 - ρ x) • B x :=
    fun {A B} hA hB =>
      ⟨(ρ.contMDiff.smul_section hA.contMDiff_field).add_section
        ((contMDiff_const.sub ρ.contMDiff).smul_section hB.contMDiff_field),
      fun p hp => by simp [hA.eq_zero p hp, hB.eq_zero p hp],
      fun x hx => by
        rw [map_add, map_smul, map_smul]
        exact convex_Ioi (0 : ℝ) (hA.pos x hx) (hB.pos x hx) (hρI x).1
          (sub_nonneg.2 (hρI x).2) (add_sub_cancel _ _)⟩
  have htan : ∀ {A B : M.carrier → EuclideanSpace ℝ (Fin 3)}, IsTangentField K A → EqOn B A L' →
      IsTangentField K fun x => ρ x • A x + (1 - ρ x) • B x := fun {A B} hA hAB z => by
    have : ρ (K z) • A (K z) + (1 - ρ (K z)) • B (K z) = A (K z) := by
      by_cases hz : K z ∈ interior C
      · simp [show ρ (K z) = 1 from hρ1 (subset_closure hz)]
      · rw [hAB (Or.inr ⟨⟨z, rfl⟩, hz⟩), ← add_smul, add_sub_cancel, one_smul]
    show ρ (K z) • A (K z) + (1 - ρ (K z)) • B (K z) ∈ range _
    rw [this]
    exact hA z
  have heqL : ∀ {A B : M.carrier → EuclideanSpace ℝ (Fin 3)}, EqOn B A L' →
      EqOn (fun x => ρ x • A x + (1 - ρ x) • B x) A L := fun {A B} hAB x hx => by
    show ρ x • A x + (1 - ρ x) • B x = A x
    rw [hAB (Or.inl hx), ← add_smul, add_sub_cancel, one_smul]
  refine ⟨X', Y', hmix hX hX₁, hmix hY hY₁, htan hTX hXL, htan hTY hYL, heqL hXL, heqL hYL,
    fun u hu φ hφ x a b ha hb haL hbL hta htb => ?_⟩
  have hZ := (hmix hX hX₁).convexComb (hmix hY hY₁) hu.1 hu.2
  have hZ₁ := hX₁.convexComb hY₁ hu.1 hu.2
  obtain ⟨φ₁, hφ₁⟩ := exists_isFlowOf hZ₁.contMDiff_field
  have hcφ : Continuous fun t => φ t x :=
    hφ.continuous.comp (continuous_id.prodMk continuous_const)
  have hmono := hZ.monotone_height hφ hfs x
  have hout : ∀ t, φ t x ∉ W₀ ∪ W₁ := by
    rintro t (ht | ht)
    · exact haL ((hbwd _ t hcφ hmono ht a (hZ.eq_zero_iff.1 ha) hta).symm ▸ hf.low_one)
    · have := hfwd (fun s => φ (-s) x) (-t) (hcφ.comp continuous_neg)
        (fun s s' hs => neg_le_neg (hmono (neg_le_neg hs))) (by rwa [neg_neg]) b hbL.1
        (htb.comp tendsto_neg_atBot_atTop)
      exact hf.not_low_neg_one (this ▸ hbL)
  have heq : ∀ t, φ t x = φ₁ t x := fun t => by
    have hcur : IsMIntegralCurveOn (I := 𝓡 3) (fun s => φ s x)
        (fun y => (1 - u) • X₁ y + u • Y₁ y) (Ioo (-(|t| + 1)) (|t| + 1)) := fun s hs => by
      have h0 : ρ (φ s x) = 0 := hρ0 (hout s)
      refine ((hφ.isIntegralCurve x s).congr_mfderiv ?_).hasMFDerivWithinAt
      simp [X', Y', h0]
      rfl
    exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0)
      ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
      (hZ₁.contMDiff_field.of_le (by simp)) hcur ((hφ₁.isIntegralCurve x).isMIntegralCurveOn _)
      (by simp [hφ.map_zero, hφ₁.map_zero])
      ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  exact hno u hu φ₁ hφ₁ x a b (hZ₁.eq_zero a (hZ.eq_zero_iff.1 ha)) (hZ₁.eq_zero b hbL.1) haL hbL
    (hta.congr heq) (htb.congr heq)

/-- Every adapted function has a knot splitting set. -/
theorem _root_.FloerAnalysis.IsKnotHeight.exists_isKnotSplittingSet
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K)
    {f : M.carrier → ℝ} (hf : IsKnotHeight K f) (hm : IsMorseFunction (𝓡 3) f) :
    ∃ U, IsKnotSplittingSet K f U := by
  obtain ⟨X, hX, hT⟩ := hf.exists_tangent hK
  obtain ⟨X', Y', hX', -, hT', -, -, -, hno⟩ := hf.exists_segment_hasNoConnection hK hm hX hX hT hT
    isClosed_empty fun _ _ => notMem_empty _
  have hno₀ := hno 0 (left_mem_Icc.2 zero_le_one)
  simp only [sub_zero, one_smul, zero_smul, add_zero] at hno₀
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX'.contMDiff_field
  obtain ⟨h, hh⟩ := hX'.exists_isSplitting hm hφ (hno₀ φ hφ)
  exact ⟨_, X', h, hh, hT', rfl⟩

/-- The knot splittings at the ends of a family of tangent pseudo-gradients without connections
into the low points are moved into each other keeping the knot. -/
theorem _root_.FloerAnalysis.IsKnotHeight.isKnotMovable_of_family
    {f : M.carrier → ℝ} (hf : IsKnotHeight K f)
    (hm : IsMorseFunction (𝓡 3) f) {V : ℝ → M.carrier → EuclideanSpace ℝ (Fin 3)}
    (hV : ∀ u ∈ Icc (0 : ℝ) 1, IsPseudoGradient f (V u))
    (hT : ∀ u ∈ Icc (0 : ℝ) 1, IsTangentField K (V u))
    (hcont : Continuous fun q : ℝ × M.carrier =>
      (⟨q.2, V q.1 q.2⟩ : TangentBundle (𝓡 3) M.carrier))
    (hno : ∀ u ∈ Icc (0 : ℝ) 1, ∀ φ : ℝ → M.carrier → M.carrier, IsFlowOf φ (V u) →
      HasNoConnection (V u) φ {p | IsLowCritical f p})
    {h₀ h₁ : M.carrier → ℝ} (hs₀ : IsSplitting f (V 0) h₀) (hs₁ : IsSplitting f (V 1) h₁) :
    IsKnotMovable K {x | h₀ x < 0} {x | h₁ x < 0} := by
  have hone : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → ∀ {h h' : M.carrier → ℝ}, IsSplitting f (V u) h →
      IsSplitting f (V u) h' → IsKnotMovable K {x | h x < 0} {x | h' x < 0} :=
    fun {u} hu {h h'} hh hh' => hf.isKnotMovable hm (hV u hu) (hT u hu) hh.cut hh'.cut fun p hp =>
      (hh.neg_iff p hp).trans (hh'.neg_iff p hp).symm
  have hnear : ∀ u ∈ Icc (0 : ℝ) 1, ∃ k : M.carrier → ℝ,
      ∀ᶠ v in 𝓝[Icc 0 1] u, IsSplitting f (V v) k := by
    intro u hu
    obtain ⟨φ, hφ⟩ := exists_isFlowOf (hV u hu).contMDiff_field
    obtain ⟨k, hk⟩ := (hV u hu).exists_isSplitting hm hφ (hno u hu φ hφ)
    refine ⟨k, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hk.cut.eventually_of_continuous (V := V)
      ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) (n := ∞)).continuous.comp
        ((hk.cut.contMDiff.continuous_tangentMap (by simp)).comp hcont))),
      self_mem_nhdsWithin] with v hcut hv using ⟨hV v hv, hcut, hk.neg_iff⟩
  choose! k hk using hnear
  set P : ℝ → Prop := fun u => ∀ h, IsSplitting f (V u) h →
    IsKnotMovable K {x | h₀ x < 0} {x | h x < 0}
  have hP : ∀ u ∈ Icc (0 : ℝ) 1, ∀ᶠ v in 𝓝[Icc 0 1] u, (P u → P v) ∧ (P v → P u) := by
    intro u hu
    have hku := (hk u hu).self_of_nhdsWithin hu
    filter_upwards [hk u hu, self_mem_nhdsWithin] with v hv hvI
    exact ⟨fun hPu h hh => (hPu _ hku).trans (hone hvI hv hh),
      fun hPv h hh => (hPv _ hv).trans (hone hu hku hh)⟩
  exact (isPreconnected_Icc.induction₂' (fun u v => P u → P v) (fun u hu => hP u hu)
    (fun u v w _ _ _ a b => b ∘ a) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one))
    (fun h hh => hone (left_mem_Icc.2 zero_le_one) hs₀ hh) h₁ hs₁

/-- Any two knot splitting sets of an adapted function are moved into each other keeping the
knot. -/
theorem _root_.FloerAnalysis.IsKnotHeight.isKnotMovable_of_isKnotSplittingSet
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) {f : M.carrier → ℝ}
    (hf : IsKnotHeight K f) (hm : IsMorseFunction (𝓡 3) f) {U V : Set M.carrier} (hU :
        IsKnotSplittingSet K f U)
    (hV : IsKnotSplittingSet K f V) : IsKnotMovable K U V := by
  obtain ⟨X, h₀, hs₀, hTX, rfl⟩ := hU
  obtain ⟨Y, h₁, hs₁, hTY, rfl⟩ := hV
  set L : Set M.carrier := {x | h₀ x = 0} ∪ {x | h₁ x = 0}
  obtain ⟨X', Y', hX', hY', hTX', hTY', hXL, hYL, hno⟩ :=
    hf.exists_segment_hasNoConnection hK hm hs₀.pseudoGradient hs₁.pseudoGradient hTX hTY (L := L)
      ((isClosed_eq hs₀.cut.contMDiff.continuous continuous_const).union
        (isClosed_eq hs₁.cut.contMDiff.continuous continuous_const)) (by
        rintro p hp (h | h)
        · exact hs₀.cut.ne_zero_of_field_eq_zero (hs₀.pseudoGradient.eq_zero p hp) h
        · exact hs₁.cut.ne_zero_of_field_eq_zero (hs₁.pseudoGradient.eq_zero p hp) h)
  refine hf.isKnotMovable_of_family hm (V := fun u x => (1 - u) • X' x + u • Y' x)
    (fun u hu => hX'.convexComb hY' hu.1 hu.2) (fun u _ => hTX'.combination hTY' _ _)
    (continuous_segment_field hX'.contMDiff_field hY'.contMDiff_field) hno ?_ ?_
  · simp only [sub_zero, one_smul, zero_smul, add_zero]
    exact ⟨hX', ⟨hs₀.cut.contMDiff, fun x hx => by
      rw [hXL (Or.inl hx)]; exact hs₀.cut.pos x hx⟩, hs₀.neg_iff⟩
  · simp only [sub_self, zero_smul, one_smul, zero_add]
    exact ⟨hY', ⟨hs₁.cut.contMDiff, fun x hx => by
      rw [hYL (Or.inr hx)]; exact hs₁.cut.pos x hx⟩, hs₁.neg_iff⟩

/-- Nearby adapted functions of a smooth family keep a knot splitting set. -/
theorem IsKnotSplittingSet.eventually_of_contMDiff
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) {F : ℝ → M.carrier → ℝ} {t₀ : ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    (hf : IsMorseFunction (𝓡 3) (F t₀)) {U : Set M.carrier}
    (hU : IsKnotSplittingSet K (F t₀) U) :
    ∀ᶠ t in 𝓝 t₀, IsKnotHeight K (F t) → IsKnotSplittingSet K (F t) U := by
  obtain ⟨X, h, hs, hT, rfl⟩ := hU
  have hrate : Continuous fun q : ℝ × M.carrier =>
      differential (𝓡 3) 𝓘(ℝ, ℝ) (F q.1) q.2 (X q.2) :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) (n := ∞)).continuous.comp
      ((contMDiff_tangentMap_family (g := F) hF).continuous.comp
        (continuous_fst.prodMk (hs.pseudoGradient.contMDiff_field.continuous.comp continuous_snd)))
  have hLc : IsClosed {x | h x = 0} := isClosed_eq hs.cut.contMDiff.continuous continuous_const
  filter_upwards [IsSplittingSet.eventually_of_contMDiff hF hf ⟨X, h, hs, rfl⟩,
    hLc.isCompact.eventually_forall_of_forall_eventually
      (P := fun t x => 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (F t) x (X x)) fun x hx =>
      (hrate.tendsto (t₀, x)).eventually (eventually_gt_nhds (hs.pseudoGradient.pos x fun hc =>
        hs.cut.ne_zero_of_field_eq_zero (hs.pseudoGradient.eq_zero x hc) hx))]
    with t hsplit hpos hkh
  obtain ⟨Z₀, h', hs', e⟩ := hsplit
  obtain ⟨Z, hZ, hTZ, hZX⟩ :=
    hkh.exists_tangent_eqOn hK hLc hs.pseudoGradient.contMDiff_field hpos hT
  refine ⟨Z, h, ⟨hZ, ⟨hs.cut.contMDiff, fun x hx => ?_⟩, fun p hp => ?_⟩, hTZ, rfl⟩
  · rw [hZX hx]; exact hs.cut.pos x hx
  · exact (Set.ext_iff.1 e p).symm.trans (hs'.neg_iff p hp)

end FloerAnalysis.KnotSplit

end
