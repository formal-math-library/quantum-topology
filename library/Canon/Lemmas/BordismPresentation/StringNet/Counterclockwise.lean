import Canon.Lemmas.BordismPresentation.StringNet.Cells.ChartDisc
import Canon.Lemmas.BordismPresentation.StringNet.Cells.Germ
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StraightStar

/-!
# The half-edges of a coloured graph are listed counterclockwise

A coloured graph asks for a disc around every vertex in which the half-edges are straight legs in
their order.  In a surface without boundary this says no more than that the half-edges are listed
counterclockwise: read in a positive chart, the directions in which they leave the vertex turn to
the left.  So a coloured graph is a finite graph embedded in the surface, with its edges coloured by
objects and its vertices by morphisms for the counterclockwise order.

## Main definitions and results

* `BordismPresentation.StringNets.IsEmbeddedGraph`: a finite embedded graph.
* `BordismPresentation.StringNets.IsCounterclockwise`: the half-edges at a vertex in order.
* `BordismPresentation.StringNets.exists_colouredGraph_iff`: these are the coloured graphs.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]

/-- A finite graph embedded in the part `U` of a surface: distinct vertices and piecewise-linear
edges in `U`, arcs or loops, which meet one another and the vertices at their ends only; at every
vertex the half-edges there are listed, each once. -/
structure IsEmbeddedGraph (U : Set S) (G : GraphData C S) : Prop where
  vertex_injective : Function.Injective G.vertex
  vertex_mem : ∀ v, G.vertex v ∈ U
  isPLPath : ∀ e, IsPLPath (G.edge e)
  edge_zero : ∀ e, G.edge e 0 = G.vertex (G.source e)
  edge_one : ∀ e, G.edge e 1 = G.vertex (G.target e)
  edge_injOn : ∀ e, InjOn (G.edge e) (Ioo 0 1)
  edge_mem : ∀ e, ∀ t ∈ Ioo (0 : ℝ) 1, G.edge e t ∈ U \ range G.vertex
  edge_disjoint : ∀ e e', e ≠ e' → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Ioo (0 : ℝ) 1,
    G.edge e t ≠ G.edge e' t'
  nodup_halfEdges : ∀ v, (G.halfEdges v).Nodup
  mem_halfEdges : ∀ v a, a ∈ G.halfEdges v ↔ cond a.2 (G.source a.1 = v) (G.target a.1 = v)

/-- The half-edges at the vertex `v` are listed **counterclockwise**: in every positive chart around
`v`, the directions `d` in which they leave `v` follow one another counterclockwise. -/
def IsCounterclockwise (σ : SurfaceOrientation S) (G : GraphData C S) (v : Fin G.numVertices) :
    Prop :=
  ∀ e ∈ σ.charts, G.vertex v ∈ e.source → ∀ d : Fin G.numEdges × Bool → ℂ,
    (∀ a ∈ G.halfEdges v, ∀ᶠ t : ℝ in 𝓝[>] 0, e (G.germ a t) = e (G.vertex v) + t • d a) →
      IsCcwList 0 d (G.halfEdges v)

variable {σ : SurfaceOrientation S} {U : Set S} {L : GraphData C S}

/-- The edges of an embedded graph are paths between their ends. -/
theorem IsEmbeddedGraph.hasPaths (H : IsEmbeddedGraph U L) : HasPaths L where
  vertex_injective := H.vertex_injective
  continuousOn e := continuousOn_iff_continuous_domRestrict.2 (H.isPLPath e).1
  edge_zero := H.edge_zero
  edge_one := H.edge_one
  edge_notMem e t ht := (H.edge_mem e t ht).2
  mem_halfEdges := H.mem_halfEdges

/-- The first halves of two half-edges meet at their start only. -/
theorem IsEmbeddedGraph.germ_inj (H : IsEmbeddedGraph U L) {a b : Fin L.numEdges × Bool} {s t : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) (h : L.germ a s = L.germ b t) :
    a = b ∧ s = t := by
  have hI : ∀ (c : Bool) {x : ℝ}, x ∈ Ioo (0 : ℝ) (1 / 2) → cond c x (1 - x) ∈ Ioo (0 : ℝ) 1 := by
    rintro (_ | _) x ⟨h0, h1⟩ <;> constructor <;> simp only [cond] <;> linarith
  obtain ⟨e, c⟩ := a
  obtain ⟨e', c'⟩ := b
  obtain rfl : e = e' := by
    by_contra hne
    exact H.edge_disjoint e e' hne _ (hI c hs) _ (hI c' ht) h
  have := H.edge_injOn e (hI c hs) (hI c' ht) h
  cases c <;> cases c' <;> simp only [cond] at this
  · exact ⟨rfl, by linarith⟩
  · linarith [hs.2, ht.2]
  · linarith [hs.2, ht.2]
  · exact ⟨rfl, this⟩

/-- A half-edge starts at its vertex. -/
theorem IsEmbeddedGraph.germ_zero (H : IsEmbeddedGraph U L) {v : Fin L.numVertices}
    {a : Fin L.numEdges × Bool} (ha : a ∈ L.halfEdges v) : L.germ a 0 = L.vertex v := by
  obtain ⟨e, c⟩ := a
  have := (H.mem_halfEdges v _).1 ha
  cases c <;> simp only [cond] at this <;> subst this
  · simpa [GraphData.germ] using H.edge_one e
  · simpa [GraphData.germ] using H.edge_zero e

/-- Read in a chart, a half-edge leaves its vertex along a segment. -/
theorem IsEmbeddedGraph.exists_direction (H : IsEmbeddedGraph U L) {v : Fin L.numVertices}
    {e : OpenPartialHomeomorph S ℂ} (he : e ∈ σ.charts) (hv : L.vertex v ∈ e.source)
    {a : Fin L.numEdges × Bool} (ha : a ∈ L.halfEdges v) :
    ∃ u : ℂ, ∃ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ t ∈ Icc (0 : ℝ) δ,
      L.germ a t ∈ e.source ∧ e (L.germ a t) = e (L.vertex v) + t • u := by
  have hp : IsPLPath (L.germ a) := by
    obtain ⟨i, _ | _⟩ := a
    · exact isPLPath_reverse (H.isPLPath i)
    · exact H.isPLPath i
  have h0 := H.germ_zero ha
  obtain ⟨δ, hδ, -, u, hu⟩ := exists_segment_germ hp (σ.subset_maximalAtlas he)
    (t := 0) (by norm_num) (by rwa [h0])
  refine ⟨u, min δ (1 / 4), ⟨lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
    fun t ht => ?_⟩
  simpa [h0] using hu t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩

/-- Around a point of an open part of the surface a positive chart gives a disc, a small square of
the plane. -/
theorem exists_squareDisc (hU : IsOpen U) {e : OpenPartialHomeomorph S ℂ} (he : e ∈ σ.charts)
    {p : S} (hp : p ∈ e.source) (hpU : p ∈ U) : ∃ ρ > (0 : ℝ),
      IsEmbeddedDisc σ U (fun z => e.symm (e p + ρ • (z - squareCentre))) := by
  have hN : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e p) := inter_mem
    (e.open_target.mem_nhds (e.map_source hp))
    ((e.continuousAt_symm (e.map_source hp)) (by
      rw [e.left_inv hp]; exact hU.mem_nhds hpU))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN
  set A : ℂ →ᵃ[ℝ] ℂ := AffineMap.const ℝ ℂ (e p - (δ / 2) • squareCentre) +
    ((δ / 2) • LinearMap.id).toAffineMap with hA
  have hAz : ∀ z, A z = e p + (δ / 2) • (z - squareCentre) := fun z => by
    simp [hA, smul_sub]; ring
  have hsq : ∀ z ∈ unitSquare, A z ∈ e.target ∩ e.symm ⁻¹' U := fun z hz => hball <| by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    have : ‖z - squareCentre‖ ≤ 1 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have h5 : |(z - squareCentre).re| ≤ 1 / 2 := abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
      have h6 : |(z - squareCentre).im| ≤ 1 / 2 := abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
      linarith
    rw [Metric.mem_ball, dist_eq_norm, hAz, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (half_pos hδ)]
    nlinarith
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  have := isEmbeddedDisc_symm_comp (U := U) he A
    (by simp [hA, LinearMap.det_smul]; positivity) (fun z hz => (hsq z hz).1)
    fun z hz => (hsq z hz).2
  exact (funext fun z => congrArg e.symm (hAz z) :
    e.symm ∘ A = fun z => e.symm (e p + (δ / 2) • (z - squareCentre))) ▸ this

/-- **Half-edges in counterclockwise order have a star disc.** -/
theorem IsEmbeddedGraph.exists_isStar (hU : IsOpen U) (H : IsEmbeddedGraph U L)
    {v : Fin L.numVertices} (hc : IsCounterclockwise σ L v) :
    ∃ h : ℂ → S, IsEmbeddedDisc σ U h ∧ L.IsStar h unitSquare v squareCentre
      ((List.range (L.halfEdges v).length).map fun i => bottomPoint (L.halfEdges v).length i) := by
  have := σ.t2Space
  obtain ⟨e, he, hv⟩ := σ.exists_chart (L.vertex v)
  choose! d δ hδ hd using fun a (ha : a ∈ L.halfEdges v) => H.exists_direction he hv ha
  have hccw := hc e he hv d fun a ha => mem_of_superset (Ioc_mem_nhdsGT (hδ a ha).1)
    fun t ht => (hd a ha t (Ioc_subset_Icc_self ht)).2
  obtain ⟨ρ, hρ, hdisc⟩ := exists_squareDisc (σ := σ) hU he hv (H.vertex_mem v)
  have hne : ∀ a ∈ L.halfEdges v, d a ≠ 0 := fun a ha h0 => by
    obtain ⟨h1, h2⟩ := hδ a ha
    have hs : δ a / 2 ∈ Icc 0 (δ a) := ⟨by linarith, by linarith⟩
    have e1 := hd a ha _ hs
    have e2 := hd a ha _ (right_mem_Icc.2 h1.le)
    rw [h0, smul_zero] at e1 e2
    have := (H.germ_inj ⟨by linarith, by linarith⟩ ⟨h1, h2⟩
      (e.injOn e1.1 e2.1 (e1.2.trans e2.2.symm))).2
    linarith
  have hray : ∀ a ∈ L.halfEdges v, ∀ b ∈ L.halfEdges v, a ≠ b → ¬ SameRay ℝ (d a) (d b) := by
    intro a ha b hb hab h
    obtain ⟨r, s, hr, hs, hrs⟩ := h.exists_pos (hne a ha) (hne b hb)
    obtain ⟨x, hx, hxa, hxb⟩ : ∃ x > 0, x * r < δ a ∧ x * s < δ b := by
      have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x * r < δ a :=
        nhdsWithin_le_nhds ((continuous_mul_const r).tendsto' 0 0 (zero_mul r)
          |>.eventually (eventually_lt_nhds (hδ a ha).1))
      have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x * s < δ b :=
        nhdsWithin_le_nhds ((continuous_mul_const s).tendsto' 0 0 (zero_mul s)
          |>.eventually (eventually_lt_nhds (hδ b hb).1))
      obtain ⟨x, ⟨h3, h4⟩, h5⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
      exact ⟨x, h5, h3, h4⟩
    have hxr := mul_pos hx hr
    have hxs := mul_pos hx hs
    have e1 := hd a ha _ ⟨hxr.le, hxa.le⟩
    have e2 := hd b hb _ ⟨hxs.le, hxb.le⟩
    refine hab (H.germ_inj ⟨hxr, hxa.trans (hδ a ha).2⟩ ⟨hxs, hxb.trans (hδ b hb).2⟩
      (e.injOn e1.1 e2.1 ?_)).1
    rw [e1.2, e2.2, mul_smul, mul_smul, hrs]
  obtain ⟨ε, hε, hεd⟩ : ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ a ∈ L.halfEdges v,
      ε ≤ δ a ∧ ε * ‖ρ⁻¹ • d a‖ ≤ 1 / 2 := by
    have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a ∈ (L.halfEdges v).toFinset,
        ε ≤ δ a ∧ ε * ‖ρ⁻¹ • d a‖ ≤ 1 / 2 := (Finset.eventually_all _).2 fun a ha =>
      Filter.Eventually.and
        (mem_of_superset (Ioc_mem_nhdsGT (hδ a (List.mem_toFinset.1 ha)).1) fun ε h => h.2)
        (nhdsWithin_le_nhds ((continuous_mul_const _).tendsto' 0 0 (zero_mul _)
          |>.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))))
    obtain ⟨ε, h1, h2⟩ := (h.and (Ioc_mem_nhdsGT one_pos)).exists
    exact ⟨ε, h2, fun a ha => h1 a (List.mem_toFinset.2 ha)⟩
  refine H.hasPaths.exists_isStar hdisc (m := squareCentre) ⟨?_, ?_⟩ (by simp [e.left_inv hv])
    (w := (L.halfEdges v).map fun a => ρ⁻¹ • d a) (by simp) hε (fun i a z hi hz t ht => ?_) ?_ ?_ ?_
  · norm_num
  · norm_num
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans hz)
    obtain rfl := Option.some.inj (hi.symm.trans hb)
    have ha := List.mem_of_getElem? hi
    obtain ⟨h1, h2⟩ := hεd a ha
    have hn : ‖t • ρ⁻¹ • d a‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans h2
    have hr := abs_le.1 ((Complex.abs_re_le_norm _).trans hn)
    have hi := abs_le.1 ((Complex.abs_im_le_norm _).trans hn)
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · rw [Complex.add_re]; linarith
    · rw [Complex.add_re]; linarith
    · rw [Complex.add_im]; linarith
    · rw [Complex.add_im]; linarith
    · obtain ⟨h3, h4⟩ := hd a ha t ⟨ht.1, ht.2.trans h1⟩
      rw [add_sub_cancel_left, smul_comm t, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, ← h4,
        e.left_inv h3]
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
    exact smul_ne_zero (inv_ne_zero hρ.ne') (hne a ha)
  · refine List.pairwise_map.2 ((H.nodup_halfEdges v).imp_of_mem fun {a b} ha hb hab h => ?_)
    have h' := h.map (LinearMap.lsmul ℝ ℂ ρ)
    rw [LinearMap.lsmul_apply, LinearMap.lsmul_apply, smul_inv_smul₀ hρ.ne',
      smul_inv_smul₀ hρ.ne'] at h'
    exact hray a ha b hb hab h'
  · refine List.triplewise_map.2 (hccw.imp fun {a b c} h => ?_)
    exact (ccwVec_smul_iff (inv_pos.2 hρ) (inv_pos.2 hρ) (inv_pos.2 hρ)).2 (by simpa [Ccw] using h)

/-- **The half-edges of a coloured graph are listed counterclockwise.** -/
theorem isCounterclockwise (G : ColouredGraph C σ U) (v : Fin G.numVertices) :
    IsCounterclockwise σ G.toGraphData v := by
  intro e he hev d hd
  obtain ⟨h, hh, hst⟩ := G.star v
  simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map,
    Function.comp_def] at hst
  obtain ⟨-, -, -, hv, hleg, -, -⟩ := hst
  have hc : squareCentre ∈ openUnitSquare := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num
  obtain ⟨ε, F, hε, -, hhom, hF, -, hccw⟩ := exists_discRayMap hh hc he (hv ▸ hev)
  have hdir : ∀ (i : ℕ) (hi : i < (G.halfEdges v).length), ∃ r : ℝ, 0 < r ∧
      d (G.halfEdges v)[i] = r • F (bottomPoint (G.halfEdges v).length i - squareCentre) := by
    intro i hi
    set z := bottomPoint (G.halfEdges v).length i
    obtain ⟨ψ, hψ0, hψm, hψc, hψI, hψ⟩ := hleg i _ z (List.getElem?_eq_getElem hi)
      (by simp [List.getElem?_range hi, z])
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have hlim : Tendsto ψ (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (hψc 0 h0).tendsto.mono_left
          (nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT one_pos) Ioc_subset_Icc_self))
        rwa [hψ0] at this
      · filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht
        exact hψ0 ▸ hψm h0 (Ioc_subset_Icc_self ht) ht.1
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * ‖z - squareCentre‖ < ε :=
      nhdsWithin_le_nhds ((continuous_mul_const _).tendsto' 0 0 (zero_mul _)
        |>.eventually (eventually_lt_nhds hε))
    obtain ⟨t, ⟨⟨h1, h2⟩, h3⟩, ht⟩ := (((hlim.eventually (hd _ (List.getElem_mem hi))).and
      (hlim.eventually self_mem_nhdsWithin)).and hsmall |>.and
        (Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1))).exists
    have key := congrArg e (hψ t (Ioc_subset_Icc_self ht))
    rw [h1, show ((1 - t : ℝ) : ℂ) * ⟨1 / 2, 1 / 2⟩ + (t : ℂ) * z =
        squareCentre + t • (z - squareCentre) by rw [Complex.real_smul]; push_cast; ring,
      hF _ (by rwa [norm_smul, Real.norm_of_nonneg ht.1.le]), ← hv, hhom _ _ ht.1,
      add_right_inj] at key
    have h4 : 0 < ψ t := h2
    exact ⟨t / ψ t, div_pos ht.1 h4, by
      rw [div_eq_inv_mul, mul_smul, ← key, smul_smul, inv_mul_cancel₀ h4.ne', one_smul]⟩
  refine List.triplewise_iff_getElem.2 fun i j k hij hjk hk => ?_
  obtain ⟨ri, hri, ei⟩ := hdir i (hij.trans (hjk.trans hk))
  obtain ⟨rj, hrj, ej⟩ := hdir j (hjk.trans hk)
  obtain ⟨rk, hrk, ek⟩ := hdir k hk
  have hb := List.triplewise_iff_getElem.1 (isCcwList_bottom (G.halfEdges v).length) i j k hij hjk
    (by simpa using hk)
  simp only [List.getElem_map, List.getElem_range, id] at hb
  rw [Ccw, sub_zero, sub_zero, sub_zero, ei, ej, ek, ccwVec_smul_iff hri hrj hrk]
  exact hccw _ _ _ hb

/-- **Coloured graphs are embedded graphs with their half-edges listed counterclockwise**, as
Definition 2.1 of Kirillov's paper has them; the discs around the vertices ask for no more. -/
theorem exists_colouredGraph_iff (hU : IsOpen U) {L : GraphData C S} :
    (∃ G : ColouredGraph C σ U, G.toGraphData = L) ↔
      IsEmbeddedGraph U L ∧ ∀ v, IsCounterclockwise σ L v := by
  refine ⟨?_, fun ⟨H, hc⟩ => ⟨{ H with
    toGraphData := L
    star := fun v => ?_ }, rfl⟩⟩
  · rintro ⟨G, rfl⟩
    exact ⟨{ G with }, isCounterclockwise G⟩
  · simpa only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map,
      Function.comp_def] using H.exists_isStar hU (hc v)

end BordismPresentation.StringNets
