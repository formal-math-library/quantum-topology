import Canon.Lemmas.BordismPresentation.StringNet.Closed.Agreement
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.LegsCongr

/-!
# Legs of graphs that agree on one side of a piece

Two graphs which agree outside a piece and leave it in the same legs have the same legs in every
piece that contains the first one or does not overlap it.  Two graphs which agree inside a piece and
leave it in the same legs have the same legs in all smaller pieces.

## Main definitions and results

* `BordismPresentation.StringNets.HasLegs.of_agreeOutside_piece`: agreement outside a piece.
* `BordismPresentation.StringNets.SamePart`: agreement inside a piece.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S} {h : ℂ → S}
  {P Q R : Set ℂ} {L L' : List (Leg C)}

/-- Near an inner point of an edge the graph is that edge. -/
theorem eventually_mem_edge (G : ColouredGraph C σ U) {e : Fin G.numEdges} {τ : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) 1) {O : Set ℝ} (hO : O ∈ 𝓝 τ) :
    ∀ᶠ y in 𝓝 (G.edge e τ), y ∈ G.support → ∃ t ∈ O, t ∈ Icc (0 : ℝ) 1 ∧ G.edge e t = y := by
  obtain ⟨O', hO'O, hO', hτO'⟩ := mem_nhds_iff.1 hO
  have hc : ∀ e', IsCompact (G.edge e' '' (Icc 0 1 \ {t | e' = e ∧ t ∈ O'})) := fun e' => by
    refine (isCompact_Icc.diff ?_).image_of_continuousOn
      ((continuousOn_graph_edge G e').mono sdiff_subset)
    by_cases he : e' = e
    · simpa [he] using hO'
    · simp [he]
  have hF : IsClosed (range G.vertex ∪ ⋃ e', G.edge e' '' (Icc 0 1 \ {t | e' = e ∧ t ∈ O'})) :=
    (finite_range _).isClosed.union (isCompact_iUnion hc).isClosed
  have hn : G.edge e τ ∉
      range G.vertex ∪ ⋃ e', G.edge e' '' (Icc 0 1 \ {t | e' = e ∧ t ∈ O'}) := by
    rintro (hv | he)
    · exact (G.edge_mem e τ hτ).2 hv
    · obtain ⟨e', t, ⟨ht, hn⟩, h'⟩ := mem_iUnion.1 he
      obtain ⟨rfl, rfl⟩ := eq_of_edge_eq G hτ ht h'.symm
      exact hn ⟨rfl, hτO'⟩
  filter_upwards [hF.isOpen_compl.mem_nhds hn] with y hy hys
  rcases hys with hv | he
  · exact absurd (.inl hv) hy
  obtain ⟨e', t, ht, rfl⟩ := mem_iUnion.1 he
  by_cases hn : e' = e ∧ t ∈ O'
  · obtain ⟨rfl, htO⟩ := hn
    exact ⟨t, hO'O htO, ht, rfl⟩
  · exact absurd (.inr (mem_iUnion.2 ⟨e', t, ⟨ht, hn⟩, rfl⟩)) hy

/-- The edge through the point `y` crosses from the set `K`, where it comes from when the sign is
positive and where it goes otherwise, and on the side of `K` the set `R` holds it or not, as `p`
says. -/
def CrossesFrom (G : GraphData C S) (K : Set S) (y : S) (a : C × Bool) (R : Set S) (p : Prop) :
    Prop :=
  ∃ e, ∃ τ ∈ Ioo (0 : ℝ) 1, G.edge e τ = y ∧ G.colour e = a.1 ∧
    ∀ᶠ t in 𝓝[≠] τ, (G.edge e t ∈ K ↔ (t < τ ↔ a.2 = true)) ∧
      (G.edge e t ∈ K → (G.edge e t ∈ R ↔ p))

/-- A leg passes to a graph that agrees outside a closed set when both cross from this set. -/
theorem IsLegAt.of_crossesFrom {G : ColouredGraph C σ U} (G' : ColouredGraph C σ U') {K : Set S}
    (hK : IsClosed K) (ho : G'.toGraphData.OccursOutside G.toGraphData K) {x : Leg C}
    {a : C × Bool} {p : Prop} (H : CrossesFrom G.toGraphData K (h x.point) a (h '' R) p)
    (H' : CrossesFrom G'.toGraphData K (h x.point) a (h '' R) p)
    (hx : IsLegAt G.toGraphData h R x) : IsLegAt G'.toGraphData h R x := by
  obtain ⟨e, τ, hτ, he, hc, hev⟩ := hx
  obtain ⟨e₁, τ₁, hτ₁, he₁, hc₁, hev₁⟩ := H
  obtain ⟨e', τ', hτ', he', hc', hev'⟩ := H'
  obtain ⟨rfl, rfl⟩ := eq_of_edge_eq G hτ (Ioo_subset_Icc_self hτ₁) (he.trans he₁.symm)
  have hboth := hev.and hev₁
  -- the side of `K`
  have hp : p ↔ (a.2 = true ↔ x.colour.2 = true) := by
    cases ha : a.2
    · obtain ⟨t, ⟨h1, h2, h3⟩, ht⟩ := ((hboth.filter_mono (nhdsGT_le_nhdsNE τ₁)).and
        eventually_mem_nhdsWithin).exists
      have ht' : ¬ t < τ₁ := (mem_Ioi.1 ht).not_gt
      simp only [ha, ht', false_iff, Bool.false_eq_true, iff_true] at h1 h2 h3 ⊢
      rw [← h3 h2, h1]
    · obtain ⟨t, ⟨h1, h2, h3⟩, ht⟩ := ((hboth.filter_mono (nhdsLT_le_nhdsNE τ₁)).and
        eventually_mem_nhdsWithin).exists
      have ht' : t < τ₁ := ht
      simp only [ha, ht', true_iff] at h1 h2 h3 ⊢
      simp only [iff_true] at h2
      rw [← h3 h2, h1]
  refine ⟨e', τ', hτ', he', hc'.trans (hc₁.symm.trans hc), ?_⟩
  -- the other side
  have hO := eventually_mem_edge G (e := e₁) hτ (eventually_nhdsWithin_iff.1 hboth)
  have hcont : ContinuousAt (G'.edge e') τ' :=
    (continuousOn_graph_edge G' e').continuousAt (Icc_mem_nhds hτ'.1 hτ'.2)
  filter_upwards [hev', (hcont.eventually (he'.trans he.symm ▸ hO)).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hτ'.1 hτ'.2)]
    with t h1 h2 hne ht01
  by_cases hKt : G'.edge e' t ∈ K
  · rw [h1.2 hKt, hp, h1.1.1 hKt]
  · obtain ⟨t₁, h3, ht₁, h4⟩ := h2 (support_sdiff_subset hK ho
      ⟨edge_mem_support _ e' (Ioo_subset_Icc_self ht01), hKt⟩)
    have hne' : t₁ ≠ τ₁ := by
      rintro rfl
      exact hne (G'.edge_injOn e' ht01 hτ' (h4.symm.trans (he.trans he'.symm)))
    obtain ⟨h5, h6, -⟩ := h3 hne'
    rw [h4] at h5 h6
    rw [h5, not_iff_not.1 ((not_iff.1 (h6.not.1 hKt)).trans (not_iff.1 (h1.1.not.1 hKt)).symm)]

omit [T2Space S] in
/-- While an edge stays in the piece it is inside. -/
theorem HasLegs.mem_interior {G : ColouredGraph C σ U} (H : HasLegs G.toGraphData h Q L)
    {e : Fin G.numEdges} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hev : ∀ᶠ r in 𝓝 t, G.edge e r ∈ h '' Q) : G.edge e t ∈ h '' interior Q := by
  obtain ⟨w, hw, hwt⟩ := hev.self_of_nhds
  by_contra hn
  obtain ⟨x, hx, rfl⟩ := H.exists_leg w ⟨subset_closure hw, fun hi => hn ⟨w, hi, hwt⟩⟩
    (hwt ▸ edge_mem_support G.toGraphData e (Ioo_subset_Icc_self ht))
  obtain ⟨e', τ, hτ, he, -, hev'⟩ := H.isLegAt x hx
  obtain ⟨rfl, rfl⟩ := eq_of_edge_eq G ht (Ioo_subset_Icc_self hτ) (hwt.symm.trans he.symm)
  have hboth := hev'.and (hev.filter_mono nhdsWithin_le_nhds)
  obtain ⟨r, ⟨h1, h2⟩, hr⟩ := ((hboth.filter_mono (nhdsLT_le_nhdsNE τ)).and
    eventually_mem_nhdsWithin).exists
  obtain ⟨r', ⟨h3, h4⟩, hr'⟩ := ((hboth.filter_mono (nhdsGT_le_nhdsNE τ)).and
    eventually_mem_nhdsWithin).exists
  have h5 := (h1.1 h2).1 hr
  exact (mem_Ioi.1 hr').not_gt ((h3.1 h4).2 h5)

omit [T2Space S] in
/-- Near a leg the edge is inside the piece on one side and outside on the other. -/
theorem HasLegs.exists_crossing {G : ColouredGraph C σ U} (H : HasLegs G.toGraphData h Q L)
    {x : Leg C} (hx : x ∈ L) : ∃ e, ∃ τ ∈ Ioo (0 : ℝ) 1, G.edge e τ = h x.point ∧
      G.colour e = x.colour.1 ∧ ∀ᶠ t in 𝓝[≠] τ,
        (G.edge e t ∈ h '' Q ↔ (t < τ ↔ x.colour.2 = true)) ∧
          (G.edge e t ∈ h '' Q → G.edge e t ∈ h '' interior Q) := by
  obtain ⟨e, τ, hτ, he, hc, hev⟩ := H.isLegAt x hx
  refine ⟨e, τ, hτ, he, hc, hev.and ?_⟩
  filter_upwards [eventually_eventually_nhdsWithin.2 hev, hev, eventually_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hτ.1 hτ.2)] with t h1 h2 hne ht hQ
  refine H.mem_interior ht ?_
  rw [isOpen_compl_singleton.nhdsWithin_eq hne] at h1
  have hside := h2.1 hQ
  rcases lt_or_gt_of_ne (show t ≠ τ from hne) with hlt | hgt
  · filter_upwards [h1, Iio_mem_nhds hlt] with r hr hrτ
    exact hr.2 (by simpa [mem_Iio.1 hrτ, hlt] using hside)
  · filter_upwards [h1, Ioi_mem_nhds hgt] with r hr hrτ
    exact hr.2 (by simpa [(mem_Ioi.1 hrτ).not_gt, hgt.not_gt] using hside)

omit [T2Space S] in
/-- Near a leg of a piece the edge crosses from the piece. -/
theorem HasLegs.crossesFrom {G : ColouredGraph C σ U} (H : HasLegs G.toGraphData h Q L)
    (hd : InjOn h unitSquare) (hQ : Q ⊆ unitSquare) (hR : R ⊆ unitSquare) {p : Prop}
    (hQR : ∀ z ∈ interior Q, (z ∈ R ↔ p)) {x : Leg C} (hx : x ∈ L) :
    CrossesFrom G.toGraphData (h '' Q) (h x.point) x.colour (h '' R) p := by
  obtain ⟨e, τ, hτ, he, hc, hev⟩ := H.exists_crossing hx
  refine ⟨e, τ, hτ, he, hc, hev.mono fun t ht => ⟨ht.1, fun hin => ?_⟩⟩
  obtain ⟨z, hz, hzt⟩ := ht.2 hin
  rw [← hQR z hz, ← hzt, hd.mem_image_iff hR (hQ (interior_subset hz))]

omit [T2Space S] in
/-- Near a leg of a piece the edge crosses from the outside of the piece. -/
theorem HasLegs.crossesFrom_compl {G : ColouredGraph C σ U} (H : HasLegs G.toGraphData h Q L)
    (hRQ : R ⊆ Q) {x : Leg C} (hx : x ∈ L) :
    CrossesFrom G.toGraphData (h '' interior Q)ᶜ (h x.point) (opposite x.colour) (h '' R)
      False := by
  obtain ⟨e, τ, hτ, he, hc, hev⟩ := H.exists_crossing hx
  refine ⟨e, τ, hτ, he, hc, hev.mono fun t ht => ?_⟩
  have hi : G.edge e t ∈ h '' interior Q ↔ G.edge e t ∈ h '' Q :=
    ⟨fun hi => image_mono interior_subset hi, ht.2⟩
  rw [mem_compl_iff, hi]
  refine ⟨?_, fun hn => iff_false_intro fun hR => hn (image_mono hRQ hR)⟩
  rw [ht.1]
  change ¬(t < τ ↔ x.colour.2 = true) ↔ (t < τ ↔ (!x.colour.2) = true)
  cases x.colour.2 <;> simp

/-- **Graphs that agree outside a piece and leave it in the same legs** have the same legs in
every piece that contains it or does not overlap it. -/
theorem HasLegs.of_agreeOutside_piece {G : ColouredGraph C σ U} (G' : ColouredGraph C σ U')
    {U₀ : Set S} (hd : IsEmbeddedDisc σ U₀ h) (hP : IsPiece P) (hR : IsPiece R)
    (ha : G.toGraphData.AgreeOutside G'.toGraphData (h '' P)) (HP : HasLegs G.toGraphData h P L)
    (HP' : HasLegs G'.toGraphData h P L) {p : Prop} (hPR : ∀ z ∈ interior P, (z ∈ R ↔ p))
    (H : HasLegs G.toGraphData h R L') : HasLegs G'.toGraphData h R L' := by
  have hK : IsClosed (h '' P) :=
    (hP.isCompact.image_of_continuousOn ((continuousOn_disc hd).mono hP.subset)).isClosed
  have hfr : ∀ {z}, z ∈ frontier R → h z ∈ h '' P → z ∈ frontier P := by
    intro z hz hzP
    have hzP' := (hd.injOn.mem_image_iff hP.subset (hR.subset (hR.frontier_subset hz))).1 hzP
    refine ⟨subset_closure hzP', fun hi => hz.2 ?_⟩
    have hp : p := (hPR z hi).1 (hR.frontier_subset hz)
    exact interior_maximal (fun w hw => (hPR w hw).2 hp) isOpen_interior hi
  have hsupp : ∀ {z}, z ∈ frontier R → h z ∈ G'.support → h z ∈ G.support := fun {z} hz hzs => by
    by_cases hzP : h z ∈ h '' P
    · obtain ⟨y, hy, rfl⟩ := HP'.exists_leg z (hfr hz hzP) hzs
      exact mem_support_of_isLegAt (HP.isLegAt y hy)
    · exact support_sdiff_subset hK ha.2 ⟨hzs, hzP⟩
  refine ⟨H.mem_frontier, fun x hx => ?_, H.nodup, H.isCcw,
    fun z hz hzs => H.exists_leg z hz (hsupp hz hzs), fun z hz v hv => ?_⟩
  · by_cases hxP : h x.point ∈ h '' P
    · obtain ⟨y, hy, hyx⟩ := HP.exists_leg _ (hfr (H.mem_frontier x hx) hxP)
        (mem_support_of_isLegAt (H.isLegAt x hx))
      exact (H.isLegAt x hx).of_crossesFrom G' hK ha.2
        (hyx ▸ HP.crossesFrom hd.injOn hP.subset hR.subset hPR hy)
        (hyx ▸ HP'.crossesFrom hd.injOn hP.subset hR.subset hPR hy)
    · exact (H.isLegAt x hx).of_occursOutside hK ha.1 hxP
  · by_cases hzP : h z ∈ h '' P
    · exact HP'.vertex_ne z (hfr hz hzP) v hv
    · obtain ⟨w, hw, -⟩ := ha.2.2 v (hv ▸ hzP)
      exact H.vertex_ne z hz w (hw.trans hv)

/-- The parts of two graphs in a piece are the same: the graphs agree inside it and leave it in the
same legs. -/
structure SamePart (G : ColouredGraph C σ U) (G' : ColouredGraph C σ U') (h : ℂ → S) (Q : Set ℂ)
    (L : List (Leg C)) : Prop where
  agreeInside : G.toGraphData.AgreeOutside G'.toGraphData (h '' interior Q)ᶜ
  left : HasLegs G.toGraphData h Q L
  right : HasLegs G'.toGraphData h Q L

namespace SamePart

variable {G : ColouredGraph C σ U} {G' : ColouredGraph C σ U'} {U₀ : Set S}

omit [T2Space S] in
theorem symm (H : SamePart G G' h Q L) : SamePart G' G h Q L :=
  ⟨⟨H.agreeInside.2, H.agreeInside.1⟩, H.right, H.left⟩

omit [T2Space S] in
/-- The points are the same. -/
theorem support_subset (H : SamePart G G' h Q L) (hd : IsEmbeddedDisc σ U₀ h) (hQ : IsPiece Q) :
    G.support ∩ h '' Q ⊆ G'.support := by
  rintro _ ⟨hs, w, hw, rfl⟩
  by_cases hi : w ∈ interior Q
  · exact support_sdiff_subset (isOpen_image_interior hd hQ).isClosed_compl H.agreeInside.1
      ⟨hs, fun hn => hn (mem_image_of_mem h hi)⟩
  · obtain ⟨x, hx, rfl⟩ := H.left.exists_leg w ⟨subset_closure hw, hi⟩ hs
    exact mem_support_of_isLegAt (H.right.isLegAt x hx)

omit [T2Space S] in
/-- Two graphs with the same part as a third one. -/
theorem trans {U'' : Set S} {G'' : ColouredGraph C σ U''} (H : SamePart G G' h Q L)
    (H' : SamePart G' G'' h Q L) : SamePart G G'' h Q L :=
  ⟨AgreeOutside.trans H.agreeInside H'.agreeInside, H.left, H'.right⟩

/-- In a smaller piece the parts are the same. -/
theorem of_subset (H : SamePart G G' h Q L) (hd : IsEmbeddedDisc σ U₀ h) (hQ : IsPiece Q)
    (hR : IsClosed R) (hRQ : R ⊆ Q) (HR : HasLegs G.toGraphData h R L') :
    SamePart G G' h R L' := by
  have hK : IsClosed (h '' interior Q)ᶜ := (isOpen_image_interior hd hQ).isClosed_compl
  have hin : ∀ {z}, z ∈ interior Q → h z ∉ (h '' interior Q)ᶜ := fun hz hn =>
    hn (mem_image_of_mem h hz)
  have hm := compl_subset_compl.2 (image_mono (f := h) (interior_mono hRQ))
  refine ⟨AgreeOutside.of_support H.agreeInside (inter_subset_right.trans hm)
    (inter_subset_right.trans hm), HR,
    HR.mem_frontier, fun x hx => ?_, HR.nodup, HR.isCcw, fun z hz hzs => HR.exists_leg z hz
      (H.symm.support_subset hd hQ ⟨hzs, mem_image_of_mem h (hRQ (hR.frontier_subset hz))⟩),
    fun z hz v hv => ?_⟩
  · have hxQ := hRQ (hR.frontier_subset (HR.mem_frontier x hx))
    by_cases hi : x.point ∈ interior Q
    · exact (HR.isLegAt x hx).of_occursOutside hK H.agreeInside.1 (hin hi)
    · obtain ⟨y, hy, hyx⟩ := H.left.exists_leg _ ⟨subset_closure hxQ, hi⟩
        (mem_support_of_isLegAt (HR.isLegAt x hx))
      exact (HR.isLegAt x hx).of_crossesFrom G' hK H.agreeInside.2
        (hyx ▸ H.left.crossesFrom_compl hRQ hy) (hyx ▸ H.right.crossesFrom_compl hRQ hy)
  · have hzQ := hRQ (hR.frontier_subset hz)
    by_cases hi : z ∈ interior Q
    · obtain ⟨w, hw, -⟩ := H.agreeInside.2.2 v (hv ▸ hin hi)
      exact HR.vertex_ne z hz w (hw.trans hv)
    · exact H.right.vertex_ne z ⟨subset_closure hzQ, hi⟩ v hv

/-- One direction of the agreement in the closed piece. -/
theorem occursOutside (H : SamePart G G' h Q L) :
    G.toGraphData.OccursOutside G'.toGraphData (h '' Q)ᶜ := by
  refine ⟨fun e a ha b hb hab hin => ?_, fun v hv => H.agreeInside.1.2 v fun hn => ?_⟩
  · have hI : ∀ t ∈ Ioo a b, G.edge e t ∈ h '' interior Q := fun t ht =>
      H.left.mem_interior ⟨ha.1.trans_lt ht.1, ht.2.trans_le hb.2⟩ <| by
        filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr using not_not.1 (hin r hr)
    refine isTraced_of_interior G G' ha.1 hb.2 hab (fun t ht => ?_) fun s u has hsu hub => ?_
    · rintro ⟨w, hw⟩
      obtain ⟨v, hv, -⟩ := H.agreeInside.2.2 w fun hn => hn (hw ▸ hI t ht)
      exact (G.edge_mem e t ⟨ha.1.trans_lt ht.1, ht.2.trans_le hb.2⟩).2 ⟨v, hv.trans hw⟩
    · exact H.agreeInside.1.1 e s ⟨ha.1.trans has.le, (hsu.trans hub).le.trans hb.2⟩ u
        ⟨ha.1.trans (has.trans hsu).le, hub.le.trans hb.2⟩ hsu fun t ht hn =>
          hn (hI t ⟨has.trans_le ht.1, ht.2.trans_lt hub⟩)
  · obtain ⟨w, hw, hwv⟩ := not_not.1 hv
    exact H.left.vertex_ne w ⟨subset_closure hw, fun hi => hn ⟨w, hi, hwv⟩⟩ v hwv.symm

/-- The graphs agree in the closed piece. -/
theorem agreeOutside (H : SamePart G G' h Q L) :
    G.toGraphData.AgreeOutside G'.toGraphData (h '' Q)ᶜ :=
  ⟨H.occursOutside, H.symm.occursOutside⟩

end SamePart

/-- Graphs that agree outside a piece and leave it in the same legs have the same part in every
piece that does not overlap it. -/
theorem samePart_of_agreeOutside {G : ColouredGraph C σ U} (G' : ColouredGraph C σ U')
    {U₀ : Set S} (hd : IsEmbeddedDisc σ U₀ h) (hP : IsPiece P) (hR : IsPiece R)
    (ha : G.toGraphData.AgreeOutside G'.toGraphData (h '' P)) (HP : HasLegs G.toGraphData h P L)
    (HP' : HasLegs G'.toGraphData h P L) (hPR : Disjoint (interior P) R)
    (hRP : Disjoint (interior R) P) (H : HasLegs G.toGraphData h R L') :
    SamePart G G' h R L' := by
  have hm : h '' P ⊆ (h '' interior R)ᶜ := fun _ ⟨z, hz, e⟩ ⟨w, hw, e'⟩ => disjoint_left.1 hRP hw
    (hd.injOn (hP.subset hz) (hR.subset (interior_subset hw)) (e.trans e'.symm) ▸ hz)
  exact ⟨AgreeOutside.of_support ha (inter_subset_right.trans hm) (inter_subset_right.trans hm), H,
    HP.of_agreeOutside_piece G' hd hP hR ha HP' (p := False)
      (fun z hz => iff_false_intro fun hzR => disjoint_left.1 hPR hz hzR) H⟩

end BordismPresentation.StringNets
