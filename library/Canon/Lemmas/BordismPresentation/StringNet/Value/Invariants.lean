import Canon.BordismPresentation.StringNet.Value
import Canon.Lemmas.BordismPresentation.StringNet.Value.Marks
import Canon.Lemmas.BordismPresentation.StringNet.Value.Pieces

/-!
# The legs of a value

The legs of a value of a coloured graph in a piece of a disc are exactly the points in which the
graph meets the frontier of the piece, without repetition and counterclockwise; the colour and
direction of a leg are those of the edge through it, and no vertex lies on the frontier.  So the
legs are determined up to rotation.

## Main definitions and results

* `BordismPresentation.StringNets.HasLegs`: a list of legs of a graph in a piece.
* `BordismPresentation.StringNets.hasLegs_of_hasValue`: the legs of a value are such a list.
* `BordismPresentation.StringNets.HasLegs.isRotated`: two such lists differ by a rotation.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} {h : ℂ → S} {Q : Set ℂ}

/-- An edge passes through the point of the leg with the colour of the leg, coming from inside the
piece when the sign is positive and from outside when it is negative. -/
def IsLegAt (G : GraphData C S) (h : ℂ → S) (Q : Set ℂ) (x : Leg C) : Prop :=
  ∃ e, ∃ τ ∈ Ioo (0 : ℝ) 1, G.edge e τ = h x.point ∧ G.colour e = x.colour.1 ∧
    ∀ᶠ t in 𝓝[≠] τ, (G.edge e t ∈ h '' Q ↔ (t < τ ↔ x.colour.2 = true))

/-- A list of the legs of a graph in a piece. -/
structure HasLegs (G : GraphData C S) (h : ℂ → S) (Q : Set ℂ) (L : List (Leg C)) : Prop where
  mem_frontier : ∀ x ∈ L, x.point ∈ frontier Q
  isLegAt : ∀ x ∈ L, IsLegAt G h Q x
  nodup : (L.map Leg.point).Nodup
  isCcw : ∀ z ∈ interior Q, IsCcwList z Leg.point L
  exists_leg : ∀ z ∈ frontier Q, h z ∈ G.support → ∃ x ∈ L, x.point = z
  vertex_ne : ∀ z ∈ frontier Q, ∀ v, G.vertex v ≠ h z

theorem mem_support_of_isLegAt {G : GraphData C S} {x : Leg C} (hx : IsLegAt G h Q x) :
    h x.point ∈ G.support := by
  obtain ⟨e, τ, hτ, he, -⟩ := hx
  exact .inr (mem_iUnion.2 ⟨e, τ, Ioo_subset_Icc_self hτ, he⟩)

variable [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S}

/-- The edges are continuous. -/
theorem continuousOn_graph_edge (G : ColouredGraph C σ U') (e : Fin G.numEdges) :
    ContinuousOn (G.edge e) (Icc 0 1) :=
  continuousOn_iff_continuous_domRestrict.2 (G.isPLPath e).1

/-- The point of an edge at an inner time is on the edge alone. -/
theorem eq_of_edge_eq (G : ColouredGraph C σ U') {e e' : Fin G.numEdges} {τ τ' : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) 1) (hτ' : τ' ∈ Icc (0 : ℝ) 1) (he : G.edge e τ = G.edge e' τ') :
    e' = e ∧ τ' = τ := by
  rcases hτ'.1.eq_or_lt with rfl | h0
  · exact absurd ⟨_, (G.edge_zero e').symm.trans he.symm⟩ (G.edge_mem e τ hτ).2
  rcases hτ'.2.eq_or_lt with rfl | h1
  · exact absurd ⟨_, (G.edge_one e').symm.trans he.symm⟩ (G.edge_mem e τ hτ).2
  by_cases hee : e' = e
  · subst hee
    exact ⟨rfl, G.edge_injOn e' ⟨h0, h1⟩ hτ he.symm⟩
  · exact absurd he.symm (G.edge_disjoint e' e hee τ' ⟨h0, h1⟩ τ hτ)

/-- A point of an edge off the vertices is taken at an inner time. -/
theorem mem_Ioo_of_edge_eq (G : ColouredGraph C σ U') {e : Fin G.numEdges} {τ : ℝ} {y : S}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (he : G.edge e τ = y) (hy : ∀ v, G.vertex v ≠ y) :
    τ ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨hτ.1.lt_of_ne ?_, hτ.2.lt_of_ne ?_⟩
  · rintro rfl
    exact hy _ ((G.edge_zero e).symm.trans he)
  · rintro rfl
    exact hy _ ((G.edge_one e).symm.trans he)

/-- At one point there is one leg. -/
theorem IsLegAt.colour_eq (G : ColouredGraph C σ U') {x y : Leg C}
    (hx : IsLegAt G.toGraphData h Q x) (hy : IsLegAt G.toGraphData h Q y)
    (hxy : x.point = y.point) : x = y := by
  obtain ⟨e, τ, hτ, he, hc, hev⟩ := hx
  obtain ⟨e', τ', hτ', he', hc', hev'⟩ := hy
  obtain ⟨rfl, rfl⟩ := eq_of_edge_eq G hτ (Ioo_subset_Icc_self hτ')
    (he.trans ((congrArg h hxy).trans he'.symm))
  obtain ⟨t, ⟨h1, h2⟩, ht⟩ := (((hev.and hev').filter_mono (nhdsLT_le_nhdsNE τ')).and
    eventually_mem_nhdsWithin).exists
  have hs : x.colour.2 = y.colour.2 := by
    have := h1.symm.trans h2
    simpa [mem_Iio.1 ht] using this
  obtain ⟨px, cx, bx⟩ := x
  obtain ⟨py, cy, by'⟩ := y
  simp only at hxy hs hc hc'
  subst hxy hs hc hc'
  rfl

variable [T2Space S]

/-- A piece with a leg of the smaller piece off the line of the cut has it too. -/
theorem IsLegAt.of_inter (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    {T : Set ℂ} {x : Leg C} (hx : IsLegAt G.toGraphData h (Q ∩ T) x) (hxQ : x.point ∈ Q)
    (hT : T ∈ 𝓝 x.point) : IsLegAt G.toGraphData h Q x := by
  obtain ⟨e, τ, hτ, he, hc, hev⟩ := hx
  refine ⟨e, τ, hτ, he, hc, ?_⟩
  have hcont : ContinuousAt (G.edge e) τ :=
    (continuousOn_iff_continuous_domRestrict.2 (G.isPLPath e).1).continuousAt
      (Icc_mem_nhds hτ.1 hτ.2)
  have himp : ∀ᶠ t in 𝓝[≠] τ, G.edge e t ∈ h '' Q → G.edge e t ∈ h '' (Q ∩ T) :=
    (hcont.eventually (he ▸ eventually_mem_image_imp hd hQ hxQ hT)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hev, himp] with t h1 h2
  rw [← h1]
  exact ⟨h2, fun h3 => image_mono inter_subset_left h3⟩

/-- The legs of a vertex with straight legs. -/
theorem hasLegs_of_isStar (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    {L : List (Leg C)} {v : Fin G.numVertices} {m : ℂ} (he : G.ends v = L.map Leg.colour)
    (hs : G.toGraphData.IsStar h Q v m (L.map Leg.point)) :
    HasLegs G.toGraphData h Q L := by
  have hccw := isCcwList_of_isStar (G.ofSubset (subset_univ U')) (hd.mono (subset_univ U))
    (hQ.interior_subset_openUnitSquare hs.1) hs
  obtain ⟨hm, hfr, hlen, hv, hlegs, huniq, hedge⟩ := hs
  have hinj : InjOn h Q := hd.injOn.mono hQ.subset
  have hfrL : ∀ x ∈ L, x.point ∈ frontier Q := fun x hx => hfr _ (List.mem_map_of_mem hx)
  have hvert : ∀ z ∈ frontier Q, ∀ w, G.vertex w ≠ h z := by
    intro z hz w hw
    obtain rfl := huniq w ⟨z, hQ.frontier_subset hz, hw.symm⟩
    exact hz.2 (hinj (hQ.frontier_subset hz) (interior_subset hm) (hw.symm.trans hv) ▸ hm)
  -- the half-edge of a leg
  have hleg : ∀ i (hi : i < L.length), ∃ (a : Fin G.numEdges × Bool) (ψ : ℝ → ℝ),
      (G.halfEdges v)[i]? = some a ∧ (G.colour a.1, a.2) = L[i].colour ∧ ψ 0 = 0 ∧
      StrictMonoOn ψ (Icc 0 1) ∧ ContinuousOn ψ (Icc 0 1) ∧ ψ 1 ∈ Ioo (0 : ℝ) 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, G.germ a (ψ t) = h ((1 - t : ℝ) * m + (t : ℝ) * L[i].point) := by
    intro i hi
    have hi' : i < (G.halfEdges v).length := by simpa [← hlen] using hi
    obtain ⟨ψ, h0, hmono, hc, hmaps, hg⟩ := hlegs i _ L[i].point (List.getElem?_eq_getElem hi')
      (by simp [List.getElem?_eq_getElem hi])
    have hcol := List.getElem_of_eq he (i := i) (by simpa using hi')
    simp only [GraphData.ends, List.getElem_map] at hcol
    refine ⟨_, ψ, List.getElem?_eq_getElem hi', hcol, h0, hmono, hc, ?_, hg⟩
    have h1 := hg 1 (right_mem_Icc.2 zero_le_one)
    simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add] at h1
    refine ⟨h0 ▸ hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos,
      (hmaps (right_mem_Icc.2 zero_le_one)).2.lt_of_ne fun h11 => ?_⟩
    rw [h11] at h1
    refine hvert _ (hfrL _ (List.getElem_mem hi)) ?_ (h1.symm.trans ?_).symm
    · exact cond ((G.halfEdges v)[i]).2 (G.target ((G.halfEdges v)[i]).1)
        (G.source ((G.halfEdges v)[i]).1)
    · unfold GraphData.germ
      cases ((G.halfEdges v)[i]).2 <;> simp [G.edge_zero, G.edge_one]
  -- two legs have no common point on the graph but the vertex
  have hsep : ∀ i (hi : i < L.length) j (hj : j < L.length) (a b : Fin G.numEdges × Bool) (t u : ℝ),
      (G.halfEdges v)[i]? = some a → (G.halfEdges v)[j]? = some b → t ∈ Icc (0 : ℝ) 1 →
      u ∈ Icc (0 : ℝ) 1 → G.germ a t = G.germ b u → t ∈ Ioo (0 : ℝ) 1 →
      a.1 = b.1 ∧ cond a.2 t (1 - t) = cond b.2 u (1 - u) := by
    intro i _ j _ a b t u _ _ ht hu hg ht'
    have h1 : cond a.2 t (1 - t) ∈ Ioo (0 : ℝ) 1 := by
      cases a.2
      · exact ⟨sub_pos.2 ht'.2, sub_lt_self _ ht'.1⟩
      · exact ht'
    have h2 : cond b.2 u (1 - u) ∈ Icc (0 : ℝ) 1 := by
      cases b.2
      · exact ⟨sub_nonneg.2 hu.2, sub_le_self _ hu.1⟩
      · exact hu
    obtain ⟨e1, e2⟩ := eq_of_edge_eq G h1 h2 hg
    exact ⟨e1.symm, e2.symm⟩
  have hnod : (L.map Leg.point).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    rw [List.length_map] at hi hj
    simp only [List.getElem_map] at hij
    obtain ⟨a, ψ, ha, -, hψ0, hψ, hψc, hψ1, hga⟩ := hleg i hi
    obtain ⟨b, χ, hb, -, hχ0, hχ, hχc, hχ1, hgb⟩ := hleg j hj
    have hI : ∀ t ∈ Ioc (0 : ℝ) 1, ψ t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
      ⟨hψ0 ▸ hψ (left_mem_Icc.2 zero_le_one) (Ioc_subset_Icc_self ht) ht.1,
        lt_of_le_of_lt (hψ.monotoneOn (Ioc_subset_Icc_self ht) (right_mem_Icc.2 zero_le_one) ht.2)
          hψ1.2⟩
    have key : ∀ t ∈ Ioc (0 : ℝ) 1,
        a.1 = b.1 ∧ cond a.2 (ψ t) (1 - ψ t) = cond b.2 (χ t) (1 - χ t) := fun t ht =>
      hsep i hi j hj a b _ _ ha hb (Ioo_subset_Icc_self (hI t ht))
        ⟨hχ0 ▸ hχ.monotoneOn (left_mem_Icc.2 zero_le_one) (Ioc_subset_Icc_self ht) ht.1.le,
          (hχ.monotoneOn (Ioc_subset_Icc_self ht) (right_mem_Icc.2 zero_le_one) ht.2).trans
            hχ1.2.le⟩
        (by rw [hga t (Ioc_subset_Icc_self ht), hgb t (Ioc_subset_Icc_self ht), hij]) (hI t ht)
    have hab : a = b := by
      refine Prod.ext (key 1 ⟨one_pos, le_rfl⟩).1 ?_
      by_contra hne
      -- the two germs would start at opposite ends of one edge
      have hlim : ∀ {φ : ℝ → ℝ}, φ 0 = 0 → ContinuousOn φ (Icc 0 1) →
          Tendsto φ (𝓝[Ioc 0 1] 0) (𝓝 0) := fun {φ} e hc => by
        have := (hc 0 (left_mem_Icc.2 zero_le_one)).mono Ioc_subset_Icc_self
        rwa [ContinuousWithinAt, e] at this
      have : NeBot (𝓝[Ioc (0 : ℝ) 1] 0) := left_nhdsWithin_Ioc_neBot one_pos
      have h1 : Tendsto (fun t => cond a.2 (ψ t) (1 - ψ t)) (𝓝[Ioc 0 1] 0)
          (𝓝 (cond a.2 0 1)) := by
        cases a.2
        · simpa using (hlim hψ0 hψc).const_sub 1
        · exact hlim hψ0 hψc
      have h2 : Tendsto (fun t => cond a.2 (ψ t) (1 - ψ t)) (𝓝[Ioc 0 1] 0)
          (𝓝 (cond b.2 0 1)) := by
        refine Tendsto.congr' (eventually_mem_nhdsWithin.mono fun t ht => (key t ht).2.symm) ?_
        cases b.2
        · simpa using (hlim hχ0 hχc).const_sub 1
        · exact hlim hχ0 hχc
      have h3 := tendsto_nhds_unique h1 h2
      revert h3 hne
      cases a.2 <;> cases b.2 <;> simp
    obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 ha
    obtain ⟨hj', hb'⟩ := List.getElem?_eq_some_iff.1 hb
    exact Fin.ext ((G.nodup_halfEdges v).getElem_inj_iff.1 (hab.trans hb'.symm))
  refine ⟨hfrL, fun x hx => ?_, hnod, fun z hz => ?_, fun z hz hzs => ?_, hvert⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨⟨e, b⟩, ψ, ha, hcol, hψ0, hψ, hψc, hψ1, hg⟩ := hleg i hi
    have hq := hfrL _ (List.getElem_mem hi)
    have hsub : ∀ t ∈ Icc (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) * m + (t : ℝ) * L[i].point ∈ Q :=
      fun t ht => hQ.segment_subset hm hq (mem_segment_iff_exists.2 ⟨t, ht, rfl⟩)
    -- the graph inside the piece runs up to the leg along the half-edge
    have hin : ∀ u ∈ Ioo 0 (ψ 1), G.germ (e, b) u ∈ h '' Q := by
      intro u hu
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc zero_le_one hψc
        (show u ∈ Icc (ψ 0) (ψ 1) from ⟨by rw [hψ0]; exact hu.1.le, hu.2.le⟩)
      exact hg t ht ▸ mem_image_of_mem h (hsub t ht)
    -- and leaves it there
    have hcg : ContinuousAt (G.germ (e, b)) (ψ 1) := by
      have hc : ∀ τ ∈ Ioo (0 : ℝ) 1, ContinuousAt (G.edge e) τ := fun τ hτ =>
        (continuousOn_iff_continuous_domRestrict.2 (G.isPLPath e).1).continuousAt
          (Icc_mem_nhds hτ.1 hτ.2)
      cases b
      · exact (hc _ ⟨sub_pos.2 hψ1.2, sub_lt_self _ hψ1.1⟩).comp (f := fun t : ℝ => 1 - t)
          (continuous_const.sub continuous_id).continuousAt
      · exact hc _ hψ1
    have hout : ∀ᶠ u in 𝓝 (ψ 1), G.germ (e, b) u ∈ h '' Q → u ≤ ψ 1 := by
      let K : Set S := h '' ⋃ z ∈ {z ∈ L.map Leg.point | z ≠ L[i].point}, segment ℝ m z
      have hKQ : (⋃ z ∈ {z ∈ L.map Leg.point | z ≠ L[i].point}, segment ℝ m z) ⊆ Q := by
        simp only [iUnion_subset_iff]
        exact fun z hz => hQ.segment_subset hm (hfr z hz.1)
      have hK : IsClosed K := by
        refine (IsCompact.image_of_continuousOn ?_
          ((continuousOn_disc hd).mono (hKQ.trans hQ.subset))).isClosed
        refine Set.Finite.isCompact_biUnion ((L.map Leg.point).finite_toSet.subset fun z hz => hz.1)
          fun z _ => ?_
        rw [segment_eq_image]
        exact isCompact_Icc.image (by fun_prop)
      have hτK : G.germ (e, b) (ψ 1) ∉ K := by
        rintro ⟨z, hz, hzh⟩
        have hzQ := hKQ hz
        obtain ⟨w, hw, hz⟩ := mem_iUnion₂.1 hz
        have h1 := hg 1 (right_mem_Icc.2 zero_le_one)
        rw [← hzh] at h1
        have : z = L[i].point := hinj hzQ (hQ.frontier_subset hq) (by simpa using h1)
        exact hw.2 (hQ.eq_right_of_mem_segment hm (hfr w hw.1) hz (this.symm ▸ hq) ▸ this)
      filter_upwards [hcg.eventually (hK.isOpen_compl.mem_nhds hτK), Ioo_mem_nhds hψ1.1 hψ1.2]
        with u hu hu01 ⟨w, hw, hwu⟩
      by_contra hlt
      have hu' : cond b u (1 - u) ∈ Ioo (0 : ℝ) 1 := by
        cases b
        · exact ⟨sub_pos.2 hu01.2, sub_lt_self _ hu01.1⟩
        · exact hu01
      obtain ⟨z, hz, y, hy, hzy⟩ := hedge e _ (Ioo_subset_Icc_self hu')
        (show G.germ (e, b) u ∈ h '' Q from ⟨w, hw, hwu⟩)
      by_cases hzi : z = L[i].point
      · subst hzi
        obtain ⟨t, ht, rfl⟩ := mem_segment_iff_exists.1 hy
        have h1 : G.germ (e, b) (ψ t) = G.germ (e, b) u := (hg t ht).trans hzy
        have hψt : ψ t ∈ Icc (0 : ℝ) (ψ 1) :=
          ⟨hψ0 ▸ hψ.monotoneOn (left_mem_Icc.2 zero_le_one) ht ht.1,
            hψ.monotoneOn ht (right_mem_Icc.2 zero_le_one) ht.2⟩
        have h2 : cond b (ψ t) (1 - ψ t) ∈ Icc (0 : ℝ) 1 := by
          cases b
          · exact ⟨sub_nonneg.2 (hψt.2.trans hψ1.2.le), sub_le_self _ hψt.1⟩
          · exact ⟨hψt.1, hψt.2.trans hψ1.2.le⟩
        have h3 := (eq_of_edge_eq G hu' h2 h1.symm).2
        refine hlt (le_of_eq_of_le ?_ hψt.2)
        cases b
        · exact (sub_right_inj.1 h3).symm
        · exact h3.symm
      · exact hu ⟨y, mem_biUnion ⟨hz, hzi⟩ hy, hzy⟩
    obtain ⟨hc1, hc2⟩ := Prod.ext_iff.1 hcol
    simp only at hc1 hc2
    refine ⟨e, cond b (ψ 1) (1 - ψ 1), ?_, ?_, hc1, ?_⟩
    · cases b
      · exact ⟨sub_pos.2 hψ1.2, sub_lt_self _ hψ1.1⟩
      · exact hψ1
    · simpa [GraphData.germ] using hg 1 (right_mem_Icc.2 zero_le_one)
    · have hmap : Tendsto (fun t : ℝ => cond b t (1 - t)) (𝓝[≠] (cond b (ψ 1) (1 - ψ 1)))
          (𝓝 (ψ 1)) := by
        cases b
        · exact tendsto_nhdsWithin_of_tendsto_nhds
            ((continuous_const.sub continuous_id).tendsto' _ _ (sub_sub_cancel 1 (ψ 1)))
        · exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      rw [← hc2]
      filter_upwards [hmap.eventually hout, hmap.eventually (eventually_gt_nhds hψ1.1),
        eventually_mem_nhdsWithin] with t h1 h2 h3
      rw [← show G.germ (e, b) (cond b t (1 - t)) = G.edge e t by
        cases b <;> simp [GraphData.germ]]
      refine ⟨fun hmem => ?_, fun hiff => hin _ ⟨h2, ?_⟩⟩
      · have := h1 hmem
        cases b
        · simp only [cond_false] at this ⊢
          simp only [Bool.false_eq_true, iff_false, not_lt]
          linarith
        · simpa using this.lt_of_ne (by simpa using h3)
      · cases b
        · simp only [cond_false, Bool.false_eq_true, iff_false, not_lt] at hiff ⊢
          have : (1 - ψ 1) < t := hiff.lt_of_ne fun e' => h3 e'.symm
          linarith
        · simpa using hiff
  · exact IsCcwList.of_interior (pos := Leg.point) (List.triplewise_map.1 hccw) hQ.convex hm hz hfrL
      hnod
  · rcases hzs with ⟨w, hw⟩ | hzs
    · exact absurd hw (hvert z hz w)
    · obtain ⟨e, t, ht, hzt⟩ := mem_iUnion.1 hzs
      obtain ⟨q, hq, y, hy, hye⟩ := hedge e t ht ⟨z, hQ.frontier_subset hz, hzt.symm⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
      refine ⟨x, hx, ?_⟩
      have := hinj (hQ.segment_subset hm (hfr _ hq) hy) (hQ.frontier_subset hz) (hye.trans hzt)
      subst this
      exact (hQ.eq_right_of_mem_segment hm (hfr _ hq) hy hz).symm

omit [T2Space S] in
/-- The legs of a strand with at most one bend. -/
theorem hasLegs_of_strand (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    {e : Fin G.numEdges} {p m q : ℂ} {φ χ : ℝ → ℝ} (hm : m ∈ interior Q) (hp : p ∈ frontier Q)
    (hq : q ∈ frontier Q) (hj : φ 1 = χ 0) (hφ : StrictMonoOn φ (Icc 0 1))
    (hφc : ContinuousOn φ (Icc 0 1)) (hφI : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hχ : StrictMonoOn χ (Icc 0 1)) (hχc : ContinuousOn χ (Icc 0 1))
    (hχI : MapsTo χ (Icc 0 1) (Icc 0 1))
    (hon : ∀ t ∈ Icc (0 : ℝ) 1, G.edge e (φ t) = h ((1 - t : ℝ) * p + (t : ℝ) * m) ∧
      G.edge e (χ t) = h ((1 - t : ℝ) * m + (t : ℝ) * q))
    (hsub : G.support ∩ h '' Q ⊆ h '' (segment ℝ p m ∪ segment ℝ m q))
    (hdis : Disjoint (range G.vertex) (h '' Q)) :
    HasLegs G.toGraphData h Q [⟨q, (G.colour e, true)⟩, ⟨p, (G.colour e, false)⟩] := by
  have hinj : InjOn h Q := hd.injOn.mono hQ.subset
  have hvert : ∀ z ∈ Q, ∀ v, G.vertex v ≠ h z := fun z hz v hv =>
    disjoint_left.1 hdis ⟨v, rfl⟩ ⟨z, hz, hv.symm⟩
  have hpm : segment ℝ p m ⊆ Q := segment_symm ℝ m p ▸ hQ.segment_subset hm hp
  have hmq : segment ℝ m q ⊆ Q := hQ.segment_subset hm hq
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hφ0 : G.edge e (φ 0) = h p := by simpa using (hon 0 hI0).1
  have hχ1 : G.edge e (χ 1) = h q := by simpa using (hon 1 hI1).2
  have hτp := mem_Ioo_of_edge_eq G (hφI hI0) hφ0 (hvert p (hQ.frontier_subset hp))
  have hτq := mem_Ioo_of_edge_eq G (hχI hI1) hχ1 (hvert q (hQ.frontier_subset hq))
  have hord : φ 0 < χ 0 ∧ χ 0 < χ 1 := ⟨hj ▸ hφ hI0 hI1 one_pos, hχ hI0 hI1 one_pos⟩
  -- the edge is in the piece exactly between the two times
  have hin : ∀ u ∈ Icc (φ 0) (χ 1), G.edge e u ∈ h '' Q := by
    intro u hu
    rcases le_total u (χ 0) with hle | hle
    · obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc zero_le_one hφc
        (show u ∈ Icc (φ 0) (φ 1) from ⟨hu.1, hj ▸ hle⟩)
      exact (hon t ht).1 ▸ mem_image_of_mem h (hpm (mem_segment_iff_exists.2 ⟨t, ht, rfl⟩))
    · obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc zero_le_one hχc
        (show u ∈ Icc (χ 0) (χ 1) from ⟨hle, hu.2⟩)
      exact (hon t ht).2 ▸ mem_image_of_mem h (hmq (mem_segment_iff_exists.2 ⟨t, ht, rfl⟩))
  have hout : ∀ u ∈ Ioo (0 : ℝ) 1, G.edge e u ∈ h '' Q → u ∈ Icc (φ 0) (χ 1) := by
    intro u hu hmem
    obtain ⟨y, hy | hy, hye⟩ := hsub ⟨.inr (mem_iUnion.2 ⟨e, u, Ioo_subset_Icc_self hu, rfl⟩), hmem⟩
    · obtain ⟨t, ht, rfl⟩ := mem_segment_iff_exists.1 hy
      obtain ⟨-, h2⟩ := eq_of_edge_eq G hu (hφI ht) (((hon t ht).1.trans hye).symm)
      exact h2 ▸ ⟨hφ.monotoneOn hI0 ht ht.1,
        (hφ.monotoneOn ht hI1 ht.2).trans (hj.le.trans hord.2.le)⟩
    · obtain ⟨t, ht, rfl⟩ := mem_segment_iff_exists.1 hy
      obtain ⟨-, h2⟩ := eq_of_edge_eq G hu (hχI ht) (((hon t ht).2.trans hye).symm)
      exact h2 ▸ ⟨hord.1.le.trans (hχ.monotoneOn hI0 ht ht.1), hχ.monotoneOn ht hI1 ht.2⟩
  have hpq : p ≠ q := fun hpq => (hord.1.trans hord.2).ne
    (G.edge_injOn e hτp hτq (by rw [hφ0, hχ1, hpq]))
  refine ⟨?_, ?_, by simpa using hpq.symm, fun z _ => ?_, fun z hz hzs => ?_,
    fun z hz => hvert z (hQ.frontier_subset hz)⟩
  · simp [hp, hq]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨e, χ 1, hτq, hχ1, rfl, ?_⟩, ⟨e, φ 0, hτp, hφ0, rfl, ?_⟩⟩
    · filter_upwards [eventually_mem_nhdsWithin,
        (eventually_gt_nhds (hord.1.trans hord.2)).filter_mono nhdsWithin_le_nhds,
        mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hτq.1 hτq.2)] with t h1 h2 h3
      simp only [iff_true]
      exact ⟨fun hmem => (hout t h3 hmem).2.lt_of_ne h1, fun hlt => hin t ⟨h2.le, hlt.le⟩⟩
    · filter_upwards [eventually_mem_nhdsWithin,
        (eventually_lt_nhds (hord.1.trans hord.2)).filter_mono nhdsWithin_le_nhds,
        mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hτp.1 hτp.2)] with t h1 h2 h3
      simp only [Bool.false_eq_true, iff_false, not_lt]
      exact ⟨fun hmem => (hout t h3 hmem).1, fun hle => hin t ⟨hle, h2.le⟩⟩
  · exact .cons (List.pairwise_singleton _ _) (List.triplewise_singleton _ _)
  · obtain ⟨y, hy, hye⟩ := hsub ⟨hzs, mem_image_of_mem h (hQ.frontier_subset hz)⟩
    rcases hy with hy | hy
    · obtain rfl := hinj (hpm hy) (hQ.frontier_subset hz) hye
      exact ⟨⟨p, (G.colour e, false)⟩, by simp,
        (hQ.eq_right_of_mem_segment hm hp (segment_symm ℝ m p ▸ hy) hz).symm⟩
    · obtain rfl := hinj (hmq hy) (hQ.frontier_subset hz) hye
      exact ⟨⟨q, (G.colour e, true)⟩, by simp, (hQ.eq_right_of_mem_segment hm hq hy hz).symm⟩

/-- The legs of the two sides of a cut give those of the piece. -/
theorem hasLegs_of_cut (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    {n : ℂ} {b : ℝ} {V X W L₁ L₂ : List (Leg C)} (h₁ : L₁ = V ++ X)
    (h₂ : L₂ = (X.map fun x => ⟨x.point, opposite x.colour⟩).reverse ++ W) (hn : n ≠ 0)
    (hX : ∀ x ∈ X, x.point ∈ interior Q ∧ (conj n * x.point).re = b)
    (hVW : ∀ x ∈ V ++ W, (conj n * x.point).re ≠ b)
    (hex : ∃ m ∈ interior Q, ∃ s ∈ frontier Q, ∃ t ∈ frontier Q, (conj n * s).re = b ∧
      (conj n * t).re = b ∧ (conj n * t).im < (conj n * s).im ∧
      ((V.map Leg.point ++ t :: W.map Leg.point).map
        fun z => Complex.arg (-((z - m) / (s - m)))).Pairwise (· < ·))
    (H₁ : HasLegs G.toGraphData h (Q ∩ lowerSide n b) L₁)
    (H₂ : HasLegs G.toGraphData h (Q ∩ upperSide n b) L₂) :
    HasLegs G.toGraphData h Q (V ++ W) := by
  subst h₁ h₂
  have hVfr : ∀ x ∈ V, x.point ∈ frontier Q ∧ (conj n * x.point).re < b := fun x hx =>
    have hne := hVW x (List.mem_append_left _ hx)
    have := (mem_frontier_of_frontier_inter_lowerSide hn
      (H₁.mem_frontier x (List.mem_append_left _ hx))).resolve_right hne
    ⟨this.1, this.2.lt_of_ne hne⟩
  have hWfr : ∀ x ∈ W, x.point ∈ frontier Q ∧ b < (conj n * x.point).re := fun x hx =>
    have hne := hVW x (List.mem_append_right _ hx)
    have := (mem_frontier_of_frontier_inter_upperSide hn
      (H₂.mem_frontier x (List.mem_append_right _ hx))).resolve_right hne
    ⟨this.1, this.2.lt_of_ne hne.symm⟩
  have hfr : ∀ x ∈ V ++ W, x.point ∈ frontier Q := fun x hx =>
    (List.mem_append.1 hx).elim (fun h => (hVfr x h).1) fun h => (hWfr x h).1
  have hnod : ((V ++ W).map Leg.point).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨(List.nodup_append.1 (List.map_append ▸ H₁.nodup)).1,
      (List.nodup_append.1 (List.map_append ▸ H₂.nodup)).2.1, ?_⟩
    simp only [List.mem_map]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    exact (lt_trans (hVfr x hx).2 (e ▸ (hWfr y hy).2)).false
  refine ⟨hfr, fun x hx => ?_, hnod, fun z hz => ?_, fun z hz hzs => ?_, fun z hz v => ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact IsLegAt.of_inter G hd hQ (H₁.isLegAt x (List.mem_append_left _ hx))
        (hQ.frontier_subset (hVfr x hx).1)
        (mem_interior_iff_mem_nhds.1 (by rw [interior_lowerSide hn]; exact (hVfr x hx).2))
    · exact IsLegAt.of_inter G hd hQ (H₂.isLegAt x (List.mem_append_right _ hx))
        (hQ.frontier_subset (hWfr x hx).1)
        (mem_interior_iff_mem_nhds.1 (by rw [interior_upperSide hn]; exact (hWfr x hx).2))
  · obtain ⟨m, hm, s, hs, t, ht, hsb, htb, hts, hkeys⟩ := hex
    have hsne : ∀ y ∈ V.map Leg.point ++ t :: W.map Leg.point, y ∈ frontier Q ∧ s ≠ y := by
      intro y hy
      simp only [List.mem_append, List.mem_cons, List.mem_map] at hy
      rcases hy with ⟨x, hx, rfl⟩ | rfl | ⟨x, hx, rfl⟩
      · exact ⟨(hVfr x hx).1, fun e => (hVfr x hx).2.ne (e ▸ hsb)⟩
      · exact ⟨ht, fun e => hts.ne (e ▸ rfl)⟩
      · exact ⟨(hWfr x hx).1, fun e => (hWfr x hx).2.ne' (e ▸ hsb)⟩
    have hlist : IsCcwList m id (s :: (V.map Leg.point ++ t :: W.map Leg.point)) :=
      IsCcwList.of_pairwise ((List.pairwise_map.1 hkeys).imp_of_mem fun {x y} hx hy hxy =>
        (key_lt_iff (not_sameRay hQ.convex hm hs (hsne x hx).1 (hsne x hx).2)
          (not_sameRay hQ.convex hm hs (hsne y hy).1 (hsne y hy).2)).1 hxy)
    have hsub := hlist.sublist (List.Sublist.cons s ((List.Sublist.refl (V.map Leg.point)).append
      (List.sublist_cons_self t (W.map Leg.point))))
    rw [← List.map_append] at hsub
    exact IsCcwList.of_interior (pos := Leg.point) (List.triplewise_map.1 hsub) hQ.convex hm hz
      hfr hnod
  · rcases le_total (conj n * z).re b with hle | hle
    · obtain ⟨x, hx, hxz⟩ := H₁.exists_leg z (mem_frontier_inter hz hQ.isClosed hle) hzs
      rcases List.mem_append.1 hx with hx | hx
      · exact ⟨x, List.mem_append_left _ hx, hxz⟩
      · exact absurd (hxz ▸ (hX x hx).1) hz.2
    · obtain ⟨x, hx, hxz⟩ := H₂.exists_leg z (mem_frontier_inter hz hQ.isClosed hle) hzs
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx)
        exact absurd (hxz ▸ (hX y hy).1) hz.2
      · exact ⟨x, List.mem_append_right _ hx, hxz⟩
  · rcases le_total (conj n * z).re b with hle | hle
    · exact H₁.vertex_ne z (mem_frontier_inter hz hQ.isClosed hle) v
    · exact H₂.vertex_ne z (mem_frontier_inter hz hQ.isClosed hle) v

/-- **The legs of a value** of a coloured graph in a piece of a disc. -/
theorem hasLegs_of_hasValue [PivotalCategoryB C] (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) {L : List (Leg C)} {c : 𝟙_ C ⟶ legsObj L}
    (hv : HasValue G.toGraphData h Q L c) : IsPiece Q → HasLegs G.toGraphData h Q L := by
  induction hv with
  | empty hdis =>
    intro hQ
    refine ⟨by simp, by simp, by simp, fun z _ => .nil, fun z hz hzs => ?_, fun z hz v hv => ?_⟩
    · exact absurd (mem_image_of_mem h (hQ.frontier_subset hz)) (disjoint_left.1 hdis hzs)
    · exact absurd (mem_image_of_mem h (hQ.frontier_subset hz))
        (disjoint_left.1 hdis (hv ▸ .inl ⟨v, rfl⟩))
  | vertex v m he hs => exact fun hQ => hasLegs_of_isStar G hd hQ he hs
  | strand e p m q φ χ hm hp hq hj hφ hφc hφI hχ hχc hχI hon hsub hdis =>
    exact fun hQ => hasLegs_of_strand G hd hQ hm hp hq hj hφ hφc hφI hχ hχc hχI hon hsub hdis
  | @rotate Q a L c _ ih =>
    intro hQ
    have H := ih hQ
    have hp : (L ++ [a]).Perm (a :: L) := List.perm_append_comm
    exact ⟨fun x hx => H.mem_frontier x (hp.mem_iff.1 hx),
      fun x hx => H.isLegAt x (hp.mem_iff.1 hx),
      (hp.map Leg.point).nodup_iff.2 H.nodup,
      fun z hz => IsCcwList.append_comm (U := [a]) (H.isCcw z hz),
      fun z hz hzs => (H.exists_leg z hz hzs).imp fun x hx => ⟨hp.mem_iff.2 hx.1, hx.2⟩,
      H.vertex_ne⟩
  | cut n b h₁ h₂ hn hX hVW _ hex _ _ ih₁ ih₂ =>
    exact fun hQ => hasLegs_of_cut G hd hQ h₁ h₂ hn hX hVW hex (ih₁ (hQ.inter_lowerSide n b))
      (ih₂ (hQ.inter_upperSide n b))

omit [T2Space S] in
/-- **The legs are determined up to a rotation.** -/
theorem HasLegs.isRotated (G : ColouredGraph C σ U') (hQ : (interior Q).Nonempty)
    {L L' : List (Leg C)} (H : HasLegs G.toGraphData h Q L) (H' : HasLegs G.toGraphData h Q L') :
    L ~r L' := by
  obtain ⟨z, hz⟩ := hQ
  refine (H.isCcw z hz).isRotated_of_mem_iff (H'.isCcw z hz) H.nodup.of_map H'.nodup.of_map
    fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨y, hy, hyx⟩ := H'.exists_leg _ (H.mem_frontier x hx)
      (mem_support_of_isLegAt (H.isLegAt x hx))
    exact IsLegAt.colour_eq G (H'.isLegAt y hy) (H.isLegAt x hx) hyx ▸ hy
  · obtain ⟨y, hy, hyx⟩ := H.exists_leg _ (H'.mem_frontier x hx)
      (mem_support_of_isLegAt (H'.isLegAt x hx))
    exact IsLegAt.colour_eq G (H.isLegAt y hy) (H'.isLegAt x hx) hyx ▸ hy

end BordismPresentation.StringNets
