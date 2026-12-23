import Canon.Lemmas.BordismPresentation.StringNet.Value.Straight

/-!
# Locality of values

The value in a piece depends only on the disc over the piece and on the graph over it: graphs
which agree outside a closed set that misses the image of the piece have the same values there.

## Main results

* `BordismPresentation.StringNets.hasValue_congr_map`: dependence on the disc.
* `BordismPresentation.StringNets.hasValue_of_agreeOutside`: dependence on the graph.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} {h : ℂ → S} {Q : Set ℂ} {L : List (Leg C)}
  {c : 𝟙_ C ⟶ legsObj L}

/-- The points of a strand or leg are points of the piece. -/
theorem combination_mem (hQ : Convex ℝ Q) {p q : ℂ} (hp : p ∈ Q) (hq : q ∈ Q) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ((1 - t : ℝ) : ℂ) * p + (t : ℂ) * q ∈ Q :=
  hQ.segment_subset hp hq (mem_segment_iff_exists.2 ⟨t, ht, rfl⟩)

/-- **A value depends on the disc over its piece alone.** -/
theorem hasValue_congr_map {G : GraphData C S} {h' : ℂ → S} (hv : HasValue G h Q L c) :
    IsPiece Q → EqOn h h' Q → HasValue G h' Q L c := by
  induction hv with
  | empty hd => exact fun _ he => .empty (he.image_eq ▸ hd)
  | vertex v m he₀ hs =>
    intro hQ he
    obtain ⟨hm, hq, hl, hv, hlegs, huniq, hedge⟩ := hs
    refine .vertex v m he₀ ⟨hm, hq, hl, hv.trans (he (interior_subset hm)), fun i a z hi hz => ?_,
      he.image_eq ▸ huniq, fun e t ht hmem => ?_⟩
    · obtain ⟨ψ, h0, h1, h2, h3, h4⟩ := hlegs i a z hi hz
      exact ⟨ψ, h0, h1, h2, h3, fun t ht => (h4 t ht).trans (he (combination_mem hQ.convex
        (interior_subset hm) (hQ.frontier_subset (hq z (List.mem_of_getElem? hz))) ht))⟩
    · obtain ⟨z, hz, hmem'⟩ := hedge e t ht (he.image_eq.symm ▸ hmem)
      exact ⟨z, hz, (he.mono (hQ.segment_subset hm (hq z hz))).image_eq ▸ hmem'⟩
  | strand e p m q φ χ hm hp hq hj h1 h2 h3 h4 h5 h6 hon hsub hd =>
    intro hQ he
    have hseg : segment ℝ p m ∪ segment ℝ m q ⊆ _ := union_subset
      (segment_symm ℝ m p ▸ hQ.segment_subset hm hp) (hQ.segment_subset hm hq)
    exact .strand e p m q φ χ hm hp hq hj h1 h2 h3 h4 h5 h6
      (fun t ht => ⟨(hon t ht).1.trans (he (combination_mem hQ.convex (hQ.frontier_subset hp)
        (interior_subset hm) ht)), (hon t ht).2.trans (he (combination_mem hQ.convex
          (interior_subset hm) (hQ.frontier_subset hq) ht))⟩)
      (by rwa [← he.image_eq, ← (he.mono hseg).image_eq]) (he.image_eq ▸ hd)
  | rotate _ ih => exact fun hQ he => (ih hQ he).rotate
  | cut n b h₁ h₂ hn hX hUW hord hex _ _ ih₁ ih₂ =>
    exact fun hQ he => .cut n b h₁ h₂ hn hX hUW hord hex
      (ih₁ (hQ.inter_lowerSide n b) (he.mono inter_subset_left))
      (ih₂ (hQ.inter_upperSide n b) (he.mono inter_subset_left))

variable [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S}
  {G : ColouredGraph C σ U} {G' : ColouredGraph C σ U'} {K : Set S}

omit [PivotalCategoryB C] in
/-- The graph outside a closed set is in a graph in which it occurs. -/
theorem support_sdiff_subset {G' : GraphData C S} (hK : IsClosed K)
    (ho : G.toGraphData.OccursOutside G' K) : G.support \ K ⊆ G'.support := by
  rintro x ⟨⟨v, rfl⟩ | hx, hxK⟩
  · obtain ⟨v', hv', -⟩ := ho.2 v hxK
    exact .inl ⟨v', hv'⟩
  obtain ⟨e, τ, hτ, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((continuousOn_graph_edge G e τ hτ).preimage_mem_nhdsWithin (hK.isOpen_compl.mem_nhds hxK))
  set a := max 0 (τ - δ / 2)
  set b := min 1 (τ + δ / 2)
  have hab : a < b := max_lt (lt_min one_pos (by linarith [hτ.1]))
    (lt_min (by linarith [hτ.2]) (by linarith))
  have hI : τ ∈ Icc a b := ⟨max_le hτ.1 (by linarith), le_min hτ.2 (by linarith)⟩
  have hsub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  obtain ⟨e', ψ, -, -, -, hmaps, heq⟩ := ho.1 e a (hsub (left_mem_Icc.2 hab.le)) b
    (hsub (right_mem_Icc.2 hab.le)) hab fun t ht => hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, le_max_right (0 : ℝ) (τ - δ / 2),
        min_le_right (1 : ℝ) (τ + δ / 2)], hsub ht⟩
  exact .inr (mem_iUnion.2 ⟨e', ψ τ, hmaps hI, heq τ hI⟩)

omit [PivotalCategoryB C] [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- A piece of a half-edge outside the set is the piece of the half-edge that begins like it, in a
graph whose edges meet at their ends only. -/
theorem exists_germ_extension {G G' : GraphData C S}
    (hG' : ∀ {e e' : Fin G'.numEdges} {τ τ' : ℝ}, τ ∈ Ioo (0 : ℝ) 1 → τ' ∈ Icc (0 : ℝ) 1 →
      G'.edge e τ = G'.edge e' τ' → e' = e ∧ τ' = τ) (ho : G.OccursOutside G' K)
    {a : Fin G.numEdges × Bool} {a' : Fin G'.numEdges × Bool} (hside : a'.2 = a.2) {r : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) 1) (hK : ∀ s ∈ Icc 0 r, G.germ a s ∉ K) {ε : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) {ψ : ℝ → ℝ} (h0 : ψ 0 = 0) (hc : ContinuousOn ψ (Icc 0 ε))
    (hmaps : MapsTo ψ (Icc 0 ε) (Icc 0 1))
    (hg : ∀ s ∈ Icc 0 ε, G'.germ a' (ψ s) = G.germ a s) :
    ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ StrictMonoOn φ (Icc 0 r) ∧ ContinuousOn φ (Icc 0 r) ∧
      MapsTo φ (Icc 0 r) (Icc 0 1) ∧ ∀ s ∈ Icc 0 r, G'.germ a' (φ s) = G.germ a s := by
  obtain ⟨e, β⟩ := a
  obtain ⟨e₁, β'⟩ := a'
  obtain rfl : β' = β := hside
  -- the time on the edge at a time on the half-edge
  set τ : ℝ → ℝ := fun s => cond β' s (1 - s) with hτdef
  have hτc : Continuous τ := by cases β' <;> simp only [hτdef, cond_true, cond_false] <;> fun_prop
  have hττ : ∀ s, τ (τ s) = s := fun s => by cases β' <;> simp [hτdef]
  have hgerm : ∀ s, G.germ (e, β') s = G.edge e (τ s) := fun _ => rfl
  have hgerm' : ∀ e' s, G'.germ (e', β') s = G'.edge e' (τ s) := fun _ _ => rfl
  set lo := min (τ 0) (τ r) with hlo
  set hi := max (τ 0) (τ r) with hhi
  have hlohi : lo < hi := by
    refine min_lt_max.2 ?_
    cases β' <;> simp only [hτdef, cond_true, cond_false] <;> intro e <;> linarith [hr.1]
  have hI : ∀ {s}, s ∈ Icc 0 r ↔ τ s ∈ Icc lo hi := fun {s} => by
    cases β' <;> simp only [hτdef, hlo, hhi, cond_true, cond_false, sub_zero]
    · rw [min_eq_right (by linarith [hr.1]), max_eq_left (by linarith [hr.1]), mem_Icc, mem_Icc]
      exact ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩
    · rw [min_eq_left hr.1.le, max_eq_right hr.1.le]
  have hend : ∀ {s}, s ∈ Icc 0 r → τ s ∈ Icc (0 : ℝ) 1 := fun {s} hs => by
    cases β' <;> simp only [hτdef, cond_true, cond_false] <;>
      constructor <;> linarith [hs.1, hs.2, hr.2]
  have hback : ∀ {t}, t ∈ Icc lo hi → τ t ∈ Icc 0 r := fun {t} ht => hI.2 (by rwa [hττ])
  have hsub : Icc lo hi ⊆ Icc (0 : ℝ) 1 := fun t ht => hττ t ▸ hend (hback ht)
  obtain ⟨e', φ, -, hmono, hcont, hmap, heq⟩ := ho.1 e lo (hsub (left_mem_Icc.2 hlohi.le)) hi
    (hsub (right_mem_Icc.2 hlohi.le)) hlohi fun t ht => by
      simpa only [hgerm, hττ] using hK _ (hback ht)
  -- near the vertex it is the given half-edge
  have hnear : ∀ s ∈ Ioo 0 (min r ε), e₁ = e' ∧ τ (ψ s) = φ (τ s) := fun s hs => by
    have hs' : s ∈ Icc 0 r := ⟨hs.1.le, hs.2.le.trans (min_le_left _ _)⟩
    have hsε : s ∈ Icc 0 ε := ⟨hs.1.le, hs.2.le.trans (min_le_right _ _)⟩
    have hst : τ s ∈ Ioo lo hi := by
      have := hs.2.trans_le (min_le_left _ _)
      cases β' <;> simp only [hτdef, hlo, hhi, cond_true, cond_false, sub_zero]
      · rw [min_eq_right (by linarith [hr.1]), max_eq_left (by linarith [hr.1])]
        exact ⟨by linarith, by linarith [hs.1]⟩
      · rw [min_eq_left hr.1.le, max_eq_right hr.1.le]
        exact ⟨hs.1, this⟩
    refine hG'
      ⟨(hmap (left_mem_Icc.2 hlohi.le)).1.trans_lt
          (hmono (left_mem_Icc.2 hlohi.le) (Ioo_subset_Icc_self hst) hst.1),
        (hmono (Ioo_subset_Icc_self hst) (right_mem_Icc.2 hlohi.le) hst.2).trans_le
          (hmap (right_mem_Icc.2 hlohi.le)).2⟩ ?_
      ((heq _ (Ioo_subset_Icc_self hst)).trans ((hg s hsε).symm.trans (hgerm' _ _)))
    have := hmaps hsε
    cases β' <;> simp only [hτdef, cond_true, cond_false] <;>
      constructor <;> linarith [this.1, this.2]
  have hδ : 0 < min r ε := lt_min hr.1 hε.1
  obtain rfl := (hnear (min r ε / 2) ⟨half_pos hδ, half_lt_self hδ⟩).1
  have hcont' : ContinuousOn (fun s => τ (φ (τ s))) (Icc 0 r) :=
    hτc.comp_continuousOn (hcont.comp hτc.continuousOn fun s hs => hI.1 hs)
  have hzero : τ (φ (τ 0)) = 0 := by
    have hl : Tendsto (fun s => τ (φ (τ s))) (𝓝[>] 0) (𝓝 (τ (φ (τ 0)))) :=
      (hcont' 0 (left_mem_Icc.2 hr.1.le)).mono_left (nhdsWithin_le_iff.2
        (Icc_mem_nhdsGT hr.1))
    have hψ : Tendsto ψ (𝓝[>] 0) (𝓝 0) := by
      have := (hc 0 (left_mem_Icc.2 hε.1.le)).mono_left (nhdsWithin_le_iff.2 (Icc_mem_nhdsGT hε.1))
      rwa [h0] at this
    refine tendsto_nhds_unique (hl.congr' ?_) hψ
    filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
    rw [← (hnear s hs).2, hττ]
  refine ⟨fun s => τ (φ (τ s)), hzero, fun x hx y hy hxy => ?_, hcont', fun s hs => ?_,
    fun s hs => ?_⟩
  · cases β' <;> simp only [hτdef, cond_true, cond_false] at hI ⊢
    · have := hmono (hI.1 hy) (hI.1 hx) (by linarith)
      linarith
    · exact hmono (hI.1 hx) (hI.1 hy) hxy
  · have := hmap (hI.1 hs)
    cases β' <;> simp only [hτdef, cond_true, cond_false] at this ⊢ <;>
      constructor <;> linarith [this.1, this.2]
  · rw [hgerm', hgerm, hττ]
    exact heq _ (hI.1 hs)

omit [PivotalCategoryB C] in
/-- In a piece with the same points on both graphs, in which they agree, a star of one graph is a
star of the other. -/
theorem exists_isStar_of_support {G : GraphData C S} (hsub : G'.support ∩ h '' Q ⊆ G.support)
    (ha : G.AgreeOutside G'.toGraphData K) (hQ : IsPiece Q)
    (hdis : Disjoint (h '' Q) K) {v : Fin G.numVertices} {m : ℂ} {q : List ℂ}
    (hs : G.IsStar h Q v m q) :
    ∃ (v' : Fin G'.numVertices) (he : G.ends v = G'.ends v'),
      G.vertexColour v ≫ eqToHom (congrArg lineObj he) = G'.vertexColour v' ∧
      G'.IsStar h Q v' m q := by
  obtain ⟨hm, hq, hl, hv, hlegs, huniq, hedge⟩ := hs
  have hout : ∀ {x}, x ∈ h '' Q → x ∉ K := fun hx => disjoint_left.1 hdis hx
  have hmQ : h m ∈ h '' Q := mem_image_of_mem h (interior_subset hm)
  obtain ⟨v', hv', he, hcol, hgerms⟩ := ha.1.2 v (hout (hv ▸ hmQ))
  have hlen : (G'.halfEdges v').length = (G.halfEdges v).length := by
    simpa [GraphData.ends] using congrArg List.length he.symm
  refine ⟨v', he, hcol, hm, hq, hl.trans hlen.symm, hv'.trans hv, fun i a' z hi hz => ?_,
    fun w hw => ?_, fun e t ht hmem => ?_⟩
  · have hil : i < (G.halfEdges v).length := hlen ▸ (List.getElem?_eq_some_iff.1 hi).1
    obtain ⟨a, hai⟩ : ∃ a, (G.halfEdges v)[i]? = some a := ⟨_, List.getElem?_eq_getElem hil⟩
    obtain ⟨a₀, ha₀, ε, hε, ψ, h0, -, hψc, hψm, hψg⟩ := hgerms i a hai
    obtain rfl : a₀ = a' := Option.some.inj (ha₀.symm.trans hi)
    obtain ⟨χ, χ0, χmono, χc, χmaps, χeq⟩ := hlegs i a z hai hz
    have hside : a₀.2 = a.2 := by
      have := congrArg (fun l => (l[i]?).map Prod.snd) he
      simpa [GraphData.ends, hai, hi] using this.symm
    have hz' := hQ.frontier_subset (hq z (List.mem_of_getElem? hz))
    have hr : χ 1 ∈ Ioc (0 : ℝ) 1 := ⟨χ0 ▸ χmono (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) one_pos, (χmaps (right_mem_Icc.2 zero_le_one)).2⟩
    have hr' : ∀ t ∈ Icc (0 : ℝ) 1, χ t ∈ Icc 0 (χ 1) := fun t ht =>
      ⟨χ0 ▸ χmono.monotoneOn (left_mem_Icc.2 zero_le_one) ht ht.1,
        χmono.monotoneOn ht (right_mem_Icc.2 zero_le_one) ht.2⟩
    obtain ⟨φ, φ0, φmono, φc, φmaps, φeq⟩ := exists_germ_extension (eq_of_edge_eq G') ha.1 hside hr
      (fun s hs => by
        obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc zero_le_one χc
          (show s ∈ Icc (χ 0) (χ 1) by rwa [χ0])
        rw [χeq t ht]
        exact hout (mem_image_of_mem h
          (combination_mem hQ.convex (interior_subset hm) hz' ht)))
      hε h0 hψc hψm hψg
    exact ⟨φ ∘ χ, by simp [χ0, φ0], φmono.comp χmono hr', φc.comp χc hr', φmaps.comp hr',
      fun t ht => (φeq _ (hr' t ht)).trans (χeq t ht)⟩
  · obtain ⟨w₀, hw₀, -⟩ := ha.2.2 w (hout hw)
    obtain rfl := huniq w₀ (hw₀.symm ▸ hw)
    exact G'.vertex_injective (hw₀.symm.trans hv'.symm)
  · rcases hsub ⟨.inr (mem_iUnion.2 ⟨e, t, ht, rfl⟩), hmem⟩ with ⟨u, hu⟩ | hu
    · obtain rfl := huniq u (hu ▸ hmem)
      have het : G'.edge e t = G'.vertex v' := hu.symm.trans hv'.symm
      obtain ⟨a, haa⟩ : ∃ a, a ∈ G'.halfEdges v' := by
        rcases ht.1.eq_or_lt with rfl | h0
        · exact ⟨(e, true), (G'.mem_halfEdges v' _).2
            (G'.vertex_injective ((G'.edge_zero e).symm.trans het))⟩
        rcases ht.2.eq_or_lt with rfl | h1
        · exact ⟨(e, false), (G'.mem_halfEdges v' _).2
            (G'.vertex_injective ((G'.edge_one e).symm.trans het))⟩
        exact absurd ⟨v', het.symm⟩ (G'.edge_mem e t ⟨h0, h1⟩).2
      obtain ⟨z, hz⟩ := List.exists_mem_of_length_pos
        (l := q) (by rw [hl, ← hlen]; exact List.length_pos_of_mem haa)
      exact ⟨z, hz, m, left_mem_segment _ _ _, hv.symm.trans hu⟩
    · obtain ⟨e₀, t₀, ht₀, h₀⟩ := mem_iUnion.1 hu
      obtain ⟨z, hz, hzm⟩ := hedge e₀ t₀ ht₀ (h₀.symm ▸ hmem)
      exact ⟨z, hz, h₀ ▸ hzm⟩

omit [PivotalCategoryB C] in
/-- In a piece that misses the set a star of one graph is a star of the other. -/
theorem exists_isStar_of_agreeOutside (hK : IsClosed K)
    (ha : G.toGraphData.AgreeOutside G'.toGraphData K) (hQ : IsPiece Q)
    (hdis : Disjoint (h '' Q) K) {v : Fin G.numVertices} {m : ℂ} {q : List ℂ}
    (hs : G.IsStar h Q v m q) :
    ∃ (v' : Fin G'.numVertices) (he : G.ends v = G'.ends v'),
      G.vertexColour v ≫ eqToHom (congrArg lineObj he) = G'.vertexColour v' ∧
      G'.IsStar h Q v' m q :=
  exists_isStar_of_support (fun _ hx => support_sdiff_subset hK ha.2
    ⟨hx.1, disjoint_left.1 hdis hx.2⟩) ha hQ hdis hs

/-- Graphs that agree outside a set have the same values in pieces that miss it, when the second has
no other points outside the set. -/
theorem hasValue_of_support {G : GraphData C S} (hsub : G'.support \ K ⊆ G.support)
    (ha : G.AgreeOutside G'.toGraphData K) (hv : HasValue G h Q L c) :
    IsPiece Q → Disjoint (h '' Q) K → HasValue G'.toGraphData h Q L c := by
  induction hv with
  | empty hd =>
    exact fun _ hdis => .empty (disjoint_left.2 fun x hx hxQ => disjoint_left.1 hd
      (hsub ⟨hx, disjoint_left.1 hdis hxQ⟩) hxQ)
  | vertex v m he₀ hs =>
    intro hQ hdis
    obtain ⟨v', he, hcol, hs'⟩ := exists_isStar_of_support
      (fun _ hx => hsub ⟨hx.1, disjoint_left.1 hdis hx.2⟩) ha hQ hdis hs
    have := HasValue.vertex v' m (he.symm.trans he₀) hs'
    rw [← hcol, castLine, Category.assoc, eqToHom_trans] at this
    exact this
  | @strand Q e p m q φ χ hm hp hq hj φmono φc φmaps χmono χc χmaps hon hseg hd =>
    intro hQ hdis
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hφ : ∀ t ∈ Icc (0 : ℝ) 1, φ t ∈ Icc (φ 0) (χ 1) := fun t ht =>
      ⟨φmono.monotoneOn h0 ht ht.1,
        ((φmono.monotoneOn ht h1 ht.2).trans_eq hj).trans (χmono.monotoneOn h0 h1 zero_le_one)⟩
    have hχ : ∀ t ∈ Icc (0 : ℝ) 1, χ t ∈ Icc (φ 0) (χ 1) := fun t ht =>
      ⟨(φmono.monotoneOn h0 h1 zero_le_one).trans (hj.trans_le (χmono.monotoneOn h0 ht ht.1)),
        χmono.monotoneOn ht h1 ht.2⟩
    obtain ⟨e', ψ, hcol, ψmono, ψc, ψmaps, ψeq⟩ := ha.1.1 e _ (φmaps h0) _ (χmaps h1)
      ((φmono h0 h1 one_pos).trans_eq hj |>.trans (χmono h0 h1 one_pos)) fun t ht => by
        rcases le_total t (φ 1) with hle | hle
        · obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc zero_le_one φc
            (show t ∈ Icc (φ 0) (φ 1) from ⟨ht.1, hle⟩)
          rw [(hon s hs).1]
          exact disjoint_left.1 hdis (mem_image_of_mem h
            (combination_mem hQ.convex (hQ.frontier_subset hp) (interior_subset hm) hs))
        · obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc zero_le_one χc
            (show t ∈ Icc (χ 0) (χ 1) from ⟨hj ▸ hle, ht.2⟩)
          rw [(hon s hs).2]
          exact disjoint_left.1 hdis (mem_image_of_mem h
            (combination_mem hQ.convex (interior_subset hm) (hQ.frontier_subset hq) hs))
    rw [← hcol]
    refine .strand e' p m q (ψ ∘ φ) (ψ ∘ χ) hm hp hq (congrArg ψ hj) (ψmono.comp φmono hφ)
      (ψc.comp φc hφ) (ψmaps.comp hφ) (ψmono.comp χmono hχ) (ψc.comp χc hχ) (ψmaps.comp hχ)
      (fun t ht => ⟨(ψeq _ (hφ t ht)).trans (hon t ht).1, (ψeq _ (hχ t ht)).trans (hon t ht).2⟩)
      (fun x hx => hseg ⟨hsub ⟨hx.1, disjoint_left.1 hdis hx.2⟩, hx.2⟩)
      (disjoint_left.2 fun x ⟨u, hu⟩ hxQ => ?_)
    obtain ⟨w, hw, -⟩ := ha.2.2 u (hu ▸ disjoint_left.1 hdis hxQ)
    exact disjoint_left.1 hd ⟨w, hw.trans hu⟩ hxQ
  | rotate _ ih => exact fun hQ hdis => (ih hQ hdis).rotate
  | cut n b h₁ h₂ hn hX hUW hord hex _ _ ih₁ ih₂ =>
    exact fun hQ hdis => .cut n b h₁ h₂ hn hX hUW hord hex
      (ih₁ (hQ.inter_lowerSide n b) (hdis.mono_left (image_mono inter_subset_left)))
      (ih₂ (hQ.inter_upperSide n b) (hdis.mono_left (image_mono inter_subset_left)))

/-- **Graphs that agree outside a closed set have the same values in pieces that miss it.** -/
theorem hasValue_of_agreeOutside (hK : IsClosed K)
    (ha : G.toGraphData.AgreeOutside G'.toGraphData K) (hv : HasValue G.toGraphData h Q L c) :
    IsPiece Q → Disjoint (h '' Q) K → HasValue G'.toGraphData h Q L c :=
  hasValue_of_support (support_sdiff_subset hK ha.2) ha hv

end BordismPresentation.StringNets
