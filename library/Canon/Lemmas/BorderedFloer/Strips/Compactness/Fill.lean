/-
The fill lemma: what a curve bounds by small balls lies near these balls.
-/
import Canon.BorderedFloer.HolomorphicCurves
import Canon.Lemmas.BorderedFloer.DomainFiniteness
import Canon.Lemmas.RiemannSurface.Trap

/-!
# The fill lemma for bordered diagrams

The complements of the lower and of the upper set are connected, and the region of the basepoint is
open and never covered.  So an open image whose edge goes into one of these sets and into `g` small
balls lies near the balls, with one radius for all choices of the centres.

## Main results

* `BorderedFloer.Strips.isOpen_baseRegion`, `BorderedFloer.Strips.nonempty_baseRegion_sdiff`.
* `BorderedFloer.Strips.isPreconnected_compl_alphaSet`,
  `BorderedFloer.Strips.isPreconnected_compl_betaSet`.
* `BorderedFloer.Strips.exists_fill_radius`: the fill lemma.
-/

open scoped Topology
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The region of the basepoint is open. -/
theorem isOpen_baseRegion : IsOpen H.baseRegion := by
  have := ChartedSpace.locallyPathConnectedSpace ℂ H.Surface
  exact isOpen_biUnion fun a _ => ((DomainFiniteness.isClosed_alphaSet H).union
    (DomainFiniteness.isClosed_betaSet H)).isOpen_compl.connectedComponentIn

/-- The region of the basepoint has a point off the curves. -/
theorem nonempty_baseRegion_sdiff : (H.baseRegion \ (H.alphaSet ∪ H.betaSet)).Nonempty := by
  have hr : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have ha : H.endChart.symm ((1 / 2 : ℝ) : ℂ) ∈ H.baseRay := ⟨_, hr, rfl⟩
  obtain ⟨hsrc, hoff⟩ := DomainFiniteness.baseRay_subset H ha
  have hoff' : H.endChart.symm ((1 / 2 : ℝ) : ℂ) ∉ H.alphaSet ∪ H.betaSet := by
    rintro (h | h)
    · exact hoff h
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (H.circle_spec.1 j).2 hj hsrc
  exact ⟨_, mem_iUnion₂.2 ⟨_, ha, mem_connectedComponentIn hoff'⟩, hoff'⟩

/-- The complement of the lower set is connected. -/
theorem isPreconnected_compl_alphaSet : IsPreconnected H.alphaSetᶜ :=
  H.connected.1.isPreconnected

/-- The complement of the upper set is connected. -/
theorem isPreconnected_compl_betaSet : IsPreconnected H.betaSetᶜ := by
  refine H.connected.2.isPreconnected.subset_closure
    (compl_subset_compl.2 subset_union_right) fun a ha => ?_
  rcases eq_or_ne a H.puncture with rfl | hne
  · refine mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨hsrc, -, -⟩ := H.endChart_spec
    set N' := interior N ∩ H.endChart.source
    have hN' : IsOpen (H.endChart '' N') :=
      H.endChart.isOpen_image_of_subset_source (isOpen_interior.inter H.endChart.open_source)
        inter_subset_right
    obtain ⟨z, ⟨b, hb, rfl⟩, hz0⟩ : (H.endChart '' N' \ {H.endChart H.puncture}).Nonempty :=
      ((infinite_of_mem_nhds (H.endChart H.puncture) (hN'.mem_nhds
        ⟨_, ⟨mem_interior_iff_mem_nhds.2 hN, hsrc⟩, rfl⟩)).sdiff (finite_singleton _)).nonempty
    refine ⟨b, interior_subset hb.1, ?_⟩
    rintro (h | h)
    · exact hz0 (congrArg H.endChart h)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (H.circle_spec.1 j).2 hj hb.2
  · exact subset_closure fun h => h.elim hne ha

/-- **The fill lemma.** For a closed part `A` of the curves with connected complement and a
continuous injection `e` into a metric space there is for each `ε` one radius `δ` such that a
closed set which misses the region of the basepoint, has its points off the curves dense, and is
a neighbourhood of each of its points off `A` and off the `δ`-balls about `g` centres, lies within
`ε` of the centres. -/
theorem exists_fill_radius {A : Set H.Surface} (hA : IsClosed A) (hAc : IsPreconnected Aᶜ)
    (hAC : A ⊆ H.alphaSet ∪ H.betaSet) {G : Type*} [MetricSpace G] {e : H.Surface → G}
    (he : Continuous e) (hinj : Function.Injective e) (g : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (c : Fin g → H.Surface) (K : Set H.Surface), IsClosed K →
      Disjoint K H.baseRegion → K ⊆ closure (K \ (H.alphaSet ∪ H.betaSet)) →
      (∀ s ∈ K, s ∉ A → (∀ i, δ ≤ dist (e s) (e (c i))) → K ∈ 𝓝 s) →
      ∀ s ∈ K, ∃ i, dist (e s) (e (c i)) ≤ ε := by
  have hind := (he.isClosedEmbedding hinj).isInducing
  have hstep : ∀ c : Fin g → H.Surface, ∃ r > 0, ∀ K : Set H.Surface, IsClosed K →
      Disjoint K H.baseRegion → K ⊆ closure (K \ (H.alphaSet ∪ H.betaSet)) →
      (∀ s ∈ K, s ∉ A → (∀ i, r ≤ dist (e s) (e (c i))) → K ∈ 𝓝 s) →
      ∀ s ∈ K, ∃ i, dist (e s) (e (c i)) ≤ ε / 2 := by
    intro c
    set W : Set H.Surface := ⋃ i, {s | dist (e s) (e (c i)) ≤ ε / 2}
    obtain ⟨W', hW', htrap⟩ := RiemannSurface.Trap.exists_trap_nhds hA hAc hAC
      (fun p U hU => DomainFiniteness.exists_cover H p hU) (isOpen_baseRegion H)
      ((nonempty_baseRegion_sdiff H).mono (sdiff_subset_sdiff_right hAC)) (finite_range c)
      (W := W) (forall_mem_range.2 fun i => mem_of_superset
        ((he.continuousAt).preimage_mem_nhds (Metric.closedBall_mem_nhds _ (half_pos hε)))
        fun s hs => mem_iUnion.2 ⟨i, hs⟩)
      (isClosed_iUnion_of_finite fun i => isClosed_le (he.dist continuous_const) continuous_const)
    have hr : ∀ i, ∃ r > 0, e ⁻¹' Metric.ball (e (c i)) r ⊆ W' := fun i => by
      obtain ⟨V, hV, hVW⟩ := Filter.mem_comap.1 (hind.nhds_eq_comap (c i) ▸
        hW' _ (mem_range_self i))
      obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
      exact ⟨r, hr, (preimage_mono hrV).trans hVW⟩
    choose r hr0 hrW using hr
    obtain ⟨r₀, hr₀, hr₀le⟩ : ∃ r₀ > 0, ∀ i, r₀ ≤ r i := by
      rcases isEmpty_or_nonempty (Fin g) with h | h
      · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
      · obtain ⟨i, hi⟩ := Finite.exists_min r
        exact ⟨r i, hr0 i, hi⟩
    refine ⟨r₀, hr₀, fun K hK hKO hd hopen s hs => ?_⟩
    have hW : s ∈ W := htrap K hK hKO hd (fun p hp hp' => hopen p hp (fun h => hp' (.inl h))
      fun i => le_of_not_gt fun h =>
        hp' (.inr (hrW i (Metric.mem_ball.2 (h.trans_le (hr₀le i)))))) hs
    simpa [W] using hW
  choose r hr hfill using hstep
  have hnhds : ∀ c : Fin g → H.Surface,
      {c' : Fin g → H.Surface | ∀ i, dist (e (c' i)) (e (c i)) < min (r c / 2) (ε / 2)} ∈ 𝓝 c := by
    intro c
    refine eventually_all.2 fun i => ?_
    exact ((he.comp (continuous_apply i)).continuousAt).preimage_mem_nhds
      (Metric.ball_mem_nhds _ (lt_min (half_pos (hr c)) (half_pos hε)))
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover _ fun c _ => hnhds c
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ > 0, ∀ c ∈ T, δ ≤ r c / 2 := by
    rcases T.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨c, hc, hmin⟩ := T.exists_min_image (fun c => r c / 2) h
      exact ⟨_, half_pos (hr c), hmin⟩
  refine ⟨δ, hδ, fun c' K hK hKO hd hopen s hs => ?_⟩
  obtain ⟨c, hcT, hc⟩ := mem_iUnion₂.1 (hT (mem_univ c'))
  have hc' : ∀ i, dist (e (c' i)) (e (c i)) < min (r c / 2) (ε / 2) := hc
  obtain ⟨i, hi⟩ := hfill c K hK hKO hd (fun p hp hpA hfar => hopen p hp hpA fun i => by
    have := dist_triangle (e p) (e (c' i)) (e (c i))
    linarith [hfar i, hδle c hcT, (lt_min_iff.1 (hc' i)).1]) s hs
  refine ⟨i, ?_⟩
  have := dist_triangle_right (e s) (e (c' i)) (e (c i))
  linarith [(lt_min_iff.1 (hc' i)).2]

end BorderedFloer.Strips
