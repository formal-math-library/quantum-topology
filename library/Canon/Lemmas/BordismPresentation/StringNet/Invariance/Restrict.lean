import Canon.Lemmas.BordismPresentation.StringNet.Setting.Map
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarShrink
import Canon.Lemmas.BordismPresentation.StringNet.Local.DiscInverse

/-!
# Graphs that avoid finitely many points

A coloured graph that passes through none of finitely many points is a coloured graph off those
points: the disc of a star is shrunk towards its vertex until it misses them.

## Main results

* `BordismPresentation.StringNets.IsStar.shrink`: a star in the shrunk disc.
* `BordismPresentation.StringNets.exists_graph_compl`: the graph off the points.
* `BordismPresentation.StringNets.interior_preimage_support_eq_empty`: graphs are thin.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- A star is a star in the disc shrunk towards its centre. -/
theorem IsStar.shrink {G : GraphData C S} (hinj : InjOn h unitSquare) {v : Fin G.numVertices}
    {q : List ℂ} (hs : G.IsStar h unitSquare v squareCentre q)
    (hq : ∀ z ∈ q, z ∈ unitSquare) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    G.IsStar (fun w => h (squareCentre + r • (w - squareCentre))) unitSquare v squareCentre q := by
  obtain ⟨hm, hfr, hl, hv, hlegs, huniq, hedge⟩ := hs
  let f : ℂ → ℂ := fun w => squareCentre + r • (w - squareCentre)
  change G.IsStar (h ∘ f) unitSquare v squareCentre q
  have hmap : MapsTo f unitSquare unitSquare := fun w hw =>
    isPiece_unitSquare.convex.add_smul_sub_mem (interior_subset hm) hw (Ioc_subset_Icc_self hr)
  have hfix : f squareCentre = squareCentre := by simp [f]
  have hcomb : ∀ (t : ℝ) (z : ℂ), f ((1 - t : ℝ) * squareCentre + (t : ℝ) * z) =
      ((1 - r * t : ℝ) : ℂ) * squareCentre + ((r * t : ℝ) : ℂ) * z := by
    intro t z
    simp only [f, Complex.real_smul]
    push_cast
    ring
  refine ⟨hm, hfr, hl, by rw [Function.comp_apply, hfix, hv], fun i a z hi hz => ?_,
    fun w hw => huniq w ?_, fun e t ht he => ?_⟩
  · obtain ⟨ψ, h0, hmono, hc, hmaps, hgerm⟩ := hlegs i a z hi hz
    have hin : MapsTo (fun t => r * t) (Icc (0 : ℝ) 1) (Icc 0 1) := fun t ht =>
      ⟨mul_nonneg hr.1.le ht.1, mul_le_one₀ hr.2 ht.1 ht.2⟩
    refine ⟨fun t => ψ (r * t), by simp [h0],
      fun x hx y hy hxy => hmono (hin hx) (hin hy) (mul_lt_mul_of_pos_left hxy hr.1),
      hc.comp (by fun_prop) hin, hmaps.comp hin, fun t ht => ?_⟩
    rw [hgerm _ (hin ht), Function.comp_apply, hcomb]
  · rw [image_comp] at hw
    exact image_mono hmap.image_subset hw
  · rw [image_comp] at he
    obtain ⟨_, ⟨y, hy, rfl⟩, heq⟩ := he
    obtain ⟨z, hz, hmem⟩ := hedge e t ht (by rw [← heq]; exact mem_image_of_mem h (hmap hy))
    obtain ⟨w, hw, hwe⟩ := hmem
    have hzc : segment ℝ squareCentre z ⊆ unitSquare :=
      isPiece_unitSquare.convex.segment_subset
        (by constructor <;> constructor <;> norm_num) (hq z hz)
    have hyw : f y = w := hinj (hmap hy) (hzc hw) (heq.trans hwe.symm)
    obtain ⟨t', ht', hwt⟩ : ∃ t' ∈ Icc (0 : ℝ) 1, squareCentre + t' • (z - squareCentre) = w := by
      rw [segment_eq_image'] at hw
      exact hw
    have hy' : y = squareCentre + (t' / r) • (z - squareCentre) := by
      simp only [f] at hyw
      rw [← hwt, add_right_inj] at hyw
      rw [div_eq_inv_mul, mul_smul, ← hyw, smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul,
        add_sub_cancel]
    have hle : t' / r ≤ 1 := by
      -- the ray to a frontier point leaves the square there
      by_contra hgt
      push Not at hgt
      refine (hfr z hz).2 ?_
      have htr : r < t' := by rwa [one_lt_div hr.1] at hgt
      have ht0 : 0 < t' := hr.1.trans htr
      have : z ∈ openSegment ℝ squareCentre y := by
        rw [openSegment_eq_image']
        refine ⟨r / t', ⟨div_pos hr.1 ht0, (div_lt_one ht0).2 htr⟩, ?_⟩
        dsimp only
        rw [hy', add_sub_cancel_left, smul_smul, div_mul_div_comm, mul_comm r t',
          div_self (mul_ne_zero ht0.ne' hr.1.ne'), one_smul, add_sub_cancel]
      exact isPiece_unitSquare.convex.openSegment_interior_self_subset_interior hm hy this
    refine ⟨z, hz, ?_⟩
    rw [← heq, image_comp]
    refine mem_image_of_mem h (mem_image_of_mem _ ?_)
    rw [hy', segment_eq_image']
    exact ⟨t' / r, ⟨div_nonneg ht'.1 hr.1.le, hle⟩, rfl⟩

/-- **A graph that misses finitely many points** is a graph off them. -/
theorem exists_graph_compl [T2Space S] (G : ColouredGraph C σ U) {P : Set S} (hP : P.Finite)
    (hGP : Disjoint G.support P) :
    ∃ G' : ColouredGraph C σ Pᶜ, G'.toGraphData = G.toGraphData := by
  have hv : ∀ v, G.vertex v ∈ Pᶜ := fun v hvP =>
    hGP.le_bot ⟨Or.inl (mem_range_self v), hvP⟩
  have he : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, G.edge e t ∈ Pᶜ := fun e t ht hP' =>
    hGP.le_bot ⟨Or.inr (mem_iUnion.2 ⟨e, mem_image_of_mem _ ht⟩), hP'⟩
  refine ⟨{ toGraphData := G.toGraphData
            vertex_injective := G.vertex_injective
            vertex_mem := hv
            isPLPath := G.isPLPath
            edge_zero := G.edge_zero
            edge_one := G.edge_one
            edge_injOn := G.edge_injOn
            edge_mem := fun e t ht => ⟨he e t (Ioo_subset_Icc_self ht), (G.edge_mem e t ht).2⟩
            edge_disjoint := G.edge_disjoint
            nodup_halfEdges := G.nodup_halfEdges
            mem_halfEdges := G.mem_halfEdges
            star := fun v => ?_ }, rfl⟩
  obtain ⟨g, hg, hs⟩ := G.star v
  obtain ⟨r, hr, hgr, hsmall⟩ := exists_isEmbeddedDisc_homothety hg
    (hP.isClosed.isOpen_compl.mem_nhds (hs.2.2.2.1 ▸ hv v : g squareCentre ∈ Pᶜ))
  exact ⟨_, ⟨hgr.isPLMap, hgr.injOn, fun z hz => (hsmall z hz).2, hgr.positive⟩,
    IsStar.shrink hg.injOn hs (fun z hz => isPiece_unitSquare.frontier_subset (hs.2.1 z hz)) hr⟩

omit [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- The inverse of a continuous injection of a compact set into a Hausdorff space is continuous on
the image. -/
theorem continuousOn_invFunOn_of_isCompact [T2Space S] {K : Set ℝ} {f : ℝ → S} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hi : InjOn f K) : ContinuousOn (invFunOn f K) (f '' K) := by
  refine continuousOn_iff_isClosed.2 fun t ht => ⟨f '' (K ∩ t), ((hK.inter_right
    ht).image_of_continuousOn (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext x
  constructor
  · rintro ⟨hxt, z, hz, rfl⟩
    rw [mem_preimage, hi.leftInvOn_invFunOn hz] at hxt
    exact ⟨mem_image_of_mem f ⟨hz, hxt⟩, mem_image_of_mem f hz⟩
  · rintro ⟨⟨z, hz, rfl⟩, -⟩
    exact ⟨by rw [mem_preimage, hi.leftInvOn_invFunOn hz.1]; exact hz.2, mem_image_of_mem f hz.1⟩

/-- A continuous injective map of a closed triangle into the line does not exist. -/
theorem not_injOn_of_triangle {g : ℂ → ℝ} {x y z : ℂ} (hxy : y ∉ segment ℝ x z)
    (hyz : z ∉ segment ℝ x y) (hzx : x ∉ segment ℝ y z)
    (hc : ContinuousOn g (convexHull ℝ {x, y, z})) :
    ¬ InjOn g (convexHull ℝ {x, y, z}) := by
  have hx : x ∈ convexHull ℝ {x, y, z} := subset_convexHull ℝ _ (by simp)
  have hy : y ∈ convexHull ℝ {x, y, z} := subset_convexHull ℝ _ (by simp)
  have hz : z ∈ convexHull ℝ {x, y, z} := subset_convexHull ℝ _ (by simp)
  intro hinj
  have key : ∀ a b m, a ∈ convexHull ℝ {x, y, z} → b ∈ convexHull ℝ {x, y, z} →
      m ∈ convexHull ℝ {x, y, z} → g a ≤ g m → g m ≤ g b → m ∈ segment ℝ a b := by
    intro a b m ha hb hm h1 h2
    have hsub := (convex_convexHull ℝ _).segment_subset ha hb
    obtain ⟨w, hw, hwm⟩ := (convex_segment a b).isPreconnected.intermediate_value
      (left_mem_segment ℝ a b) (right_mem_segment ℝ a b) (hc.mono hsub) ⟨h1, h2⟩
    exact hinj (hsub hw) hm hwm ▸ hw
  rcases le_total (g x) (g y) with h1 | h1 <;> rcases le_total (g y) (g z) with h2 | h2 <;>
    rcases le_total (g z) (g x) with h3 | h3
  all_goals first
    | exact hxy (key _ _ _ hx hz hy h1 h2)
    | exact hxy (segment_symm ℝ z x ▸ key _ _ _ hz hx hy h2 h1)
    | exact hyz (key _ _ _ hx hy hz h3 h2)
    | exact hyz (segment_symm ℝ y x ▸ key _ _ _ hy hx hz h2 h3)
    | exact hzx (key _ _ _ hy hz hx h1 h3)
    | exact hzx (segment_symm ℝ z y ▸ key _ _ _ hz hy hx h3 h1)

/-- Read in a disc, a graph has no interior. -/
theorem interior_preimage_support_eq_empty [T2Space S] (G : ColouredGraph C σ U) {U' : Set S}
    (hd : IsEmbeddedDisc σ U' h) :
    interior (unitSquare ∩ h ⁻¹' G.support) = ∅ := by
  classical
  by_contra hne
  obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
  -- some edge fills a part
  let K : Option (Fin G.numEdges) → Set ℂ := fun o => o.elim (unitSquare ∩ h ⁻¹' range G.vertex)
    fun e => unitSquare ∩ h ⁻¹' (G.edge e '' Icc (0 : ℝ) 1)
  have hKc : ∀ o, IsClosed (K o) := by
    intro o
    rcases o with _ | e
    · exact (continuousOn_disc hd).preimage_isClosed_of_isClosed isCompact_unitSquare.isClosed
        (finite_range _).isClosed
    · exact (continuousOn_disc hd).preimage_isClosed_of_isClosed isCompact_unitSquare.isClosed
        ((isCompact_Icc.image_of_continuousOn
          (continuousOn_iff_continuous_domRestrict.2 (G.isPLPath e).1)).isClosed)
  have hcover : Metric.ball z ε ⊆ ⋃ o, K o := fun w hw => by
    obtain ⟨hws, hw'⟩ := hball hw
    rcases hw' with hv | he
    · exact mem_iUnion.2 ⟨none, hws, hv⟩
    · obtain ⟨e, he⟩ := mem_iUnion.1 he
      exact mem_iUnion.2 ⟨some e, hws, he⟩
  obtain ⟨o, z', hz'⟩ : ∃ o, (interior (K o)).Nonempty := by
    by_contra hcon
    push Not at hcon
    have : interior (⋃ o, K o) = ∅ := by
      have : ∀ T : Finset (Option (Fin G.numEdges)), interior (⋃ o ∈ T, K o) = ∅ := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert o T _ ih =>
          rw [Finset.set_biUnion_insert, interior_union_isClosed_of_interior_empty (hKc o) ih,
            hcon o]
      simpa using this Finset.univ
    exact ((Metric.nonempty_ball.2 hε).mono
      (interior_maximal hcover Metric.isOpen_ball)).ne_empty this
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz')
  have hvfin : (unitSquare ∩ h ⁻¹' range G.vertex).Finite := by
    refine ((finite_range G.vertex).image (invFunOn h unitSquare)).subset fun x hx => ?_
    exact ⟨h x, hx.2, invFunOn_disc_eq hd hx.1⟩
  rcases o with _ | e
  · exact infinite_of_mem_nhds z' (Metric.ball_mem_nhds z' hδ) (hvfin.subset hsub)
  -- a point of the part inside the edge
  obtain ⟨w, hwb, hwv⟩ :=
      ((infinite_of_mem_nhds z' (Metric.ball_mem_nhds z' hδ)).sdiff hvfin).nonempty
  obtain ⟨hws, t₀, ht₀, hte⟩ := hsub hwb
  have hv : ∀ x ∈ Metric.ball z' δ, ∀ i, G.vertex i = h x →
      x ∈ unitSquare ∩ h ⁻¹' range G.vertex :=
    fun x hx i e' => ⟨(hsub hx).1, i, e'⟩
  have ht₀' : t₀ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨ht₀.1.lt_of_ne' ?_, ht₀.2.lt_of_ne ?_⟩ <;> rintro rfl
    · exact hwv (hv w hwb _ ((G.edge_zero e).symm.trans hte))
    · exact hwv (hv w hwb _ ((G.edge_one e).symm.trans hte))
  set J := Icc (0 : ℝ) (t₀ / 2) ∪ Icc ((t₀ + 1) / 2) 1
  set M := Icc (t₀ / 2) ((t₀ + 1) / 2)
  have hedge := continuousOn_iff_continuous_domRestrict.2 (G.isPLPath e).1
  have hJ : J ⊆ Icc 0 1 := union_subset (Icc_subset_Icc le_rfl (by linarith [ht₀'.2]))
    (Icc_subset_Icc (by linarith [ht₀'.1]) le_rfl)
  have hM : M ⊆ Ioo 0 1 := fun t ht =>
    ⟨by linarith [ht.1, ht₀'.1], by linarith [ht.2, ht₀'.2]⟩
  have hwJ : h w ∉ G.edge e '' J := by
    rintro ⟨t, ht, hte'⟩
    rcases eq_or_lt_of_le (hJ ht).1 with rfl | h0
    · exact hwv (hv w hwb _ ((G.edge_zero e).symm.trans hte'))
    rcases eq_or_lt_of_le (hJ ht).2 with rfl | h1
    · exact hwv (hv w hwb _ ((G.edge_one e).symm.trans hte'))
    obtain rfl := G.edge_injOn e ⟨h0, h1⟩ ht₀' (hte'.trans hte.symm)
    rcases ht with ht | ht
    · linarith [ht.2, ht₀'.1]
    · linarith [ht.1, ht₀'.2]
  obtain ⟨d, hd0, hdB⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    (Metric.isOpen_ball.mem_nhds hwb)
    (((continuousOn_disc hd).continuousAt (Filter.mem_of_superset
      (Metric.isOpen_ball.mem_nhds hwb) fun x hx => (hsub hx).1)).preimage_mem_nhds
      (((isCompact_Icc.union isCompact_Icc).image_of_continuousOn
        (hedge.mono hJ)).isClosed.isOpen_compl.mem_nhds hwJ)))
  set a : ℂ := w + (d / 3 : ℝ) with ha
  set b : ℂ := w + (d / 3 : ℝ) * Complex.I with hb
  have htri : convexHull ℝ {w, a, b} ⊆ Metric.ball z' δ ∩ h ⁻¹' (G.edge e '' J)ᶜ :=
    (convexHull_min (by
      simp only [insert_subset_iff, singleton_subset_iff, Metric.mem_ball, dist_eq_norm, ha, hb]
      simp [abs_of_pos, hd0]
      linarith) (convex_ball w d)).trans hdB
  have himg : MapsTo h (convexHull ℝ {w, a, b}) (G.edge e '' M) := fun x hx => by
    obtain ⟨hxs, t, ht, hte'⟩ := hsub (htri hx).1
    refine ⟨t, ?_, hte'⟩
    by_contra hn
    exact (htri hx).2 ⟨t, by
      rcases not_and_or.1 hn with h1 | h1
      · exact Or.inl ⟨ht.1, (not_le.1 h1).le⟩
      · exact Or.inr ⟨(not_le.1 h1).le, ht.2⟩, hte'⟩
  have hsq' : convexHull ℝ {w, a, b} ⊆ unitSquare := fun x hx => (hsub (htri hx).1).1
  have hcont : ContinuousOn (invFunOn (G.edge e) M ∘ h) (convexHull ℝ {w, a, b}) :=
    (continuousOn_invFunOn_of_isCompact isCompact_Icc
      (hedge.mono (hM.trans Ioo_subset_Icc_self)) ((G.edge_injOn e).mono hM)).comp
      ((continuousOn_disc hd).mono hsq') himg
  have hinj : InjOn (invFunOn (G.edge e) M ∘ h) (convexHull ℝ {w, a, b}) := fun x hx y hy hxy => by
    have := congrArg (G.edge e) hxy
    rw [Function.comp_apply, Function.comp_apply, invFunOn_eq (himg hx),
      invFunOn_eq (himg hy)] at this
    exact hd.injOn (hsq' hx) (hsq' hy) this
  refine not_injOn_of_triangle ?_ ?_ ?_ hcont hinj <;> rw [segment_eq_image'] <;>
    rintro ⟨t, ht, hte⟩ <;> have hre := congrArg Complex.re hte <;>
    have him := congrArg Complex.im hte <;> simp [ha, hb] at hre him <;>
      first
        | nlinarith [ht.1, ht.2]
        | (rcases him with rfl | rfl <;> nlinarith)

end BordismPresentation.StringNets
