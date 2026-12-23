import Canon.Lemmas.BordismPresentation.StringNet.Forest.Glue
import Canon.Lemmas.BordismPresentation.StringNet.Local.DiscOpen
import Canon.Lemmas.BordismPresentation.StringNet.Value.Invariants

/-!
# The times of the legs

A point of the square that the disc carries to an edge off the vertices has a stop: the number of
the edge and the time there.  Between two stops of the legs of a piece an edge stays inside the
piece or outside, so the stops of the legs beyond a cut change no key.

## Main definitions and results

* `BordismPresentation.StringNets.IsStopMap`: a function giving the stops.
* `BordismPresentation.StringNets.HasLegs.mem_interior_of_noStop`: an edge between stops.
* `BordismPresentation.StringNets.HasLegs.stopKey_union`: stops beyond a cut change no key.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- The stops of the points of the square on the edges. -/
def IsStopMap (G : GraphData C S) (h : ℂ → S) (s : ℂ → Stop) : Prop :=
  ∀ z ∈ unitSquare, ∀ (e : Fin G.numEdges), ∀ τ ∈ Ioo (0 : ℝ) 1, G.edge e τ = h z →
    s z = ((e : ℕ), τ)

/-- A leg with its stop. -/
abbrev markLeg (s : ℂ → Stop) (x : Leg C) : Marked C :=
  (x.colour, s x.point)

/-- The stops of legs. -/
abbrev legStops (s : ℂ → Stop) (L : List (Leg C)) : Set Stop :=
  stopSet (L.map (markLeg s))

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Membership in the stops of legs. -/
theorem mem_legStops {s : ℂ → Stop} {L : List (Leg C)} {p : Stop} :
    p ∈ legStops s L ↔ ∃ x ∈ L, s x.point = p := by
  simp

variable [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S}
  {h : ℂ → S} {Q : Set ℂ}

/-- There is a stop map. -/
theorem exists_isStopMap (G : ColouredGraph C σ U') : ∃ s, IsStopMap G.toGraphData h s := by
  classical
  refine ⟨fun z => if hz : ∃ p : Fin G.numEdges × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 ∧
      G.edge p.1 p.2 = h z then ((hz.choose.1 : ℕ), hz.choose.2) else (0, 0),
    fun z _ e τ hτ he => ?_⟩
  have hz : ∃ p : Fin G.numEdges × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 ∧ G.edge p.1 p.2 = h z :=
    ⟨(e, τ), hτ, he⟩
  obtain ⟨h1, h2⟩ := hz.choose_spec
  obtain ⟨e1, e2⟩ := eq_of_edge_eq G hτ (Ioo_subset_Icc_self h1) (he.trans h2.symm)
  simp only [dif_pos hz]
  rw [e1, e2]

variable {G : ColouredGraph C σ U'} {s : ℂ → Stop} {L : List (Leg C)}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- The stop of a leg. -/
theorem IsLegAt.exists_stop {G : GraphData C S} (hs : IsStopMap G h s) {x : Leg C}
    (hx : IsLegAt G h Q x) (hxs : x.point ∈ unitSquare) :
    ∃ (e : Fin G.numEdges) (τ : ℝ), τ ∈ Ioo (0 : ℝ) 1 ∧ G.edge e τ = h x.point ∧
      G.colour e = x.colour.1 ∧ s x.point = ((e : ℕ), τ) ∧
      ∀ᶠ t in 𝓝[≠] τ, (G.edge e t ∈ h '' Q ↔ (t < τ ↔ x.colour.2 = true)) := by
  obtain ⟨e, τ, hτ, he, hc, hev⟩ := hx
  exact ⟨e, τ, hτ, he, hc, hs _ hxs e τ hτ he, hev⟩

/-- Different legs have different stops. -/
theorem HasLegs.nodup_stops (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    (hs : IsStopMap G.toGraphData h s) (H : HasLegs G.toGraphData h Q L) :
    ((L.map (markLeg s)).map Prod.snd).Nodup := by
  rw [List.map_map]
  refine List.Nodup.map_on (fun x hx y hy e => ?_) H.nodup.of_map
  have hxs := hQ.subset (hQ.frontier_subset (H.mem_frontier x hx))
  have hys := hQ.subset (hQ.frontier_subset (H.mem_frontier y hy))
  obtain ⟨a, τ, -, hax, -, hsx, -⟩ := (H.isLegAt x hx).exists_stop hs hxs
  obtain ⟨b, υ, -, hby, -, hsy, -⟩ := (H.isLegAt y hy).exists_stop hs hys
  simp only [Function.comp, hsx, hsy, Prod.mk.injEq] at e
  obtain ⟨e1, rfl⟩ := e
  obtain rfl := Fin.ext e1
  exact List.inj_on_of_nodup_map H.nodup hx hy (hd.injOn hxs hys (hax.symm.trans hby))

variable [T2Space S]

/-- An edge without stop in an interval which meets the piece is in its interior there. -/
theorem HasLegs.mem_interior_of_noStop (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    (hs : IsStopMap G.toGraphData h s) (H : HasLegs G.toGraphData h Q L) (e : Fin G.numEdges)
    {I : Set ℝ} (hI : _root_.IsPreconnected I) (hI01 : I ⊆ Ioo 0 1)
    (hno : ∀ t ∈ I, ((e : ℕ), t) ∉ legStops s L) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (h₀ : G.edge e t₀ ∈ h '' Q) : ∀ t ∈ I, G.edge e t ∈ h '' interior Q := by
  have hc : ContinuousOn (G.edge e) (Ioo (0 : ℝ) 1) :=
    (continuousOn_iff_continuous_domRestrict.2 (G.isPLPath e).1).mono Ioo_subset_Icc_self
  have hu := hc.isOpen_inter_preimage isOpen_Ioo
    (isOpen_image_disc hd isOpen_interior hQ.interior_subset_openUnitSquare)
  have hv := hc.isOpen_inter_preimage isOpen_Ioo
    ((hQ.isCompact.image_of_continuousOn ((continuousOn_disc hd).mono hQ.subset)).isClosed
      ).isOpen_compl
  have hsplit : ∀ t ∈ I, G.edge e t ∈ h '' Q → G.edge e t ∈ h '' interior Q := by
    rintro t ht ⟨z, hz, hzt⟩
    by_cases hzi : z ∈ interior Q
    · exact ⟨z, hzi, hzt⟩
    · have hzf : z ∈ frontier Q := ⟨subset_closure hz, hzi⟩
      obtain ⟨x, hx, rfl⟩ := H.exists_leg z hzf
        (hzt ▸ .inr (mem_iUnion.2 ⟨e, t, Ioo_subset_Icc_self (hI01 ht), rfl⟩))
      exact absurd (mem_legStops.2 ⟨x, hx, hs _ (hQ.subset hz) e t (hI01 ht) hzt.symm⟩) (hno t ht)
  intro t ht
  refine (hI.subset_left_of_subset_union hu hv ?_ (fun r hr => ?_)
    ⟨t₀, ht₀, hI01 ht₀, hsplit t₀ ht₀ h₀⟩ ht).2
  · exact disjoint_left.2 fun r hr hr' => hr'.2 (image_mono interior_subset hr.2)
  · by_cases hrQ : G.edge e r ∈ h '' Q
    · exact .inl ⟨hI01 hr, hsplit r hr hrQ⟩
    · exact .inr ⟨hI01 hr, hrQ⟩

/-- An edge which meets the piece and has no leg there lies in it. -/
theorem HasLegs.image_subset_of_noStop (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    (hs : IsStopMap G.toGraphData h s) (H : HasLegs G.toGraphData h Q L) (e : Fin G.numEdges)
    (hno : ∀ t ∈ Ioo (0 : ℝ) 1, ((e : ℕ), t) ∉ legStops s L) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (h₀ : G.edge e t₀ ∈ h '' Q) :
    G.edge e '' Icc 0 1 ⊆ h '' Q := by
  have hcl : IsClosed (h '' Q) :=
    (hQ.isCompact.image_of_continuousOn ((continuousOn_disc hd).mono hQ.subset)).isClosed
  have hin := H.mem_interior_of_noStop hd hQ hs e isPreconnected_Ioo subset_rfl hno ht₀ h₀
  have hc : ContinuousOn (G.edge e) (closure (Ioo (0 : ℝ) 1)) := by
    rw [closure_Ioo (zero_ne_one (α := ℝ))]
    exact continuousOn_iff_continuous_domRestrict.2 (G.isPLPath e).1
  rw [← closure_Ioo (zero_ne_one (α := ℝ))]
  refine hc.image_closure.trans (hcl.closure_subset_iff.2 ?_)
  rintro _ ⟨t, ht, rfl⟩
  exact image_mono interior_subset (hin t ht)

/-- **Stops of legs on the other side of a cut change no key.** -/
theorem HasLegs.stopKey_union (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    (hs : IsStopMap G.toGraphData h s) (H : HasLegs G.toGraphData h Q L) {Q' : Set ℂ}
    (hQ' : IsPiece Q') {L' : List (Leg C)} (H' : HasLegs G.toGraphData h Q' L')
    (hdis : Disjoint (interior Q) Q') {x : Leg C} (hx : x ∈ L) :
    stopKey (legStops s L) (s x.point) x.colour.2 =
      stopKey (legStops s L ∪ legStops s L') (s x.point) x.colour.2 := by
  obtain ⟨e, τ, hτ, -, -, hsx, hev⟩ :=
    (H.isLegAt x hx).exists_stop hs (hQ.subset (hQ.frontier_subset (H.mem_frontier x hx)))
  -- no stop of the other side lies in a part of the edge inside the piece
  have hout : ∀ (I : Set ℝ), _root_.IsPreconnected I → I ⊆ Ioo 0 1 →
      (∀ t ∈ I, ((e : ℕ), t) ∉ legStops s L) → ∀ t₀ ∈ I, G.edge e t₀ ∈ h '' Q →
      ∀ r ∈ I, ((e : ℕ), r) ∉ legStops s L' := by
    intro I hI hI01 hno t₀ ht₀ h₀ r hr hmem
    obtain ⟨z, hz, hzr⟩ := H.mem_interior_of_noStop hd hQ hs e hI hI01 hno ht₀ h₀ r hr
    obtain ⟨y, hy, hys⟩ := mem_legStops.1 hmem
    have hyQ := hQ'.frontier_subset (H'.mem_frontier y hy)
    obtain ⟨e', τ', -, he', -, hsy, -⟩ := (H'.isLegAt y hy).exists_stop hs (hQ'.subset hyQ)
    rw [hsy, Prod.mk.injEq] at hys
    obtain ⟨h1, rfl⟩ := hys
    obtain rfl := Fin.ext h1
    obtain rfl := hd.injOn (hQ.subset (interior_subset hz)) (hQ'.subset hyQ) (hzr.trans he')
    exact hdis.notMem_of_mem_left hz hyQ
  have hfin : (legStops s L ∪ legStops s L').Finite :=
    (stopSet_finite _).union (stopSet_finite _)
  have hTin : ∀ r, ((e : ℕ), r) ∈ legStops s L ∪ legStops s L' → r ∈ Ioo (0 : ℝ) 1 := by
    intro r hr
    have : ∀ {Q₀ : Set ℂ} {L₀ : List (Leg C)}, IsPiece Q₀ → HasLegs G.toGraphData h Q₀ L₀ →
        ((e : ℕ), r) ∈ legStops s L₀ → r ∈ Ioo (0 : ℝ) 1 := by
      intro Q₀ L₀ hQ₀ H₀ hr₀
      obtain ⟨y, hy, hys⟩ := mem_legStops.1 hr₀
      obtain ⟨e', τ', hτ', -, -, hsy, -⟩ :=
        (H₀.isLegAt y hy).exists_stop hs (hQ₀.subset (hQ₀.frontier_subset (H₀.mem_frontier y hy)))
      rw [hsy, Prod.mk.injEq] at hys
      exact hys.2 ▸ hτ'
    exact hr.elim (this hQ H) (this hQ' H')
  rw [hsx]
  refine stopKey_congr hfin subset_union_left (fun hb r hr => ?_) fun hb r hr hrT => ?_
  · obtain ⟨hrτ, hrT⟩ := hr
    by_contra hno
    push Not at hno
    have hno' : ∀ t ∈ Ico r τ, ((e : ℕ), t) ∉ legStops s L := fun t ht hm =>
      absurd ht.1 (hno t ⟨ht.2, hm⟩).not_ge
    obtain ⟨t₀, h₀, ht₀⟩ := ((hev.filter_mono (nhdsLT_le_nhdsNE τ)).and
      (Ioo_mem_nhdsLT hrτ : Ioo r τ ∈ 𝓝[<] τ)).exists
    refine hout (Ico r τ) isPreconnected_Ico
      (fun t ht => ⟨(hTin r hrT).1.trans_le ht.1, ht.2.trans hτ.2⟩) hno' t₀
      (Ioo_subset_Ico_self ht₀) (h₀.2 (by simp [hb, ht₀.2])) r ⟨le_rfl, hrτ⟩ ?_
    exact hrT.resolve_left (hno' r ⟨le_rfl, hrτ⟩)
  · by_contra hno
    push Not at hno
    have hno' : ∀ t ∈ Ioc τ r, ((e : ℕ), t) ∉ legStops s L := fun t ht hm => hno t ht.1 hm
    obtain ⟨t₀, h₀, ht₀⟩ := ((hev.filter_mono (nhdsGT_le_nhdsNE τ)).and
      (Ioo_mem_nhdsGT hr : Ioo τ r ∈ 𝓝[>] τ)).exists
    refine hout (Ioc τ r) isPreconnected_Ioc
      (fun t ht => ⟨hτ.1.trans ht.1, ht.2.trans_lt (hTin r hrT).2⟩) hno' t₀
      (Ioo_subset_Ioc_self ht₀) (h₀.2 (by simp [hb, ht₀.1.le])) r ⟨hr, le_rfl⟩ ?_
    exact hrT.resolve_left (hno' r ⟨hr, le_rfl⟩)

end BordismPresentation.StringNets
