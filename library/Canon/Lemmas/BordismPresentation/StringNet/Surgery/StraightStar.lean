import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Link
import Canon.Lemmas.BordismPresentation.StringNet.Local.RayMap
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarShrink

/-!
# Star discs from straight half-edges

When the half-edges at a vertex begin straight in a disc, in counterclockwise directions, then the
vertex has a star disc.

## Main definitions and results

* `BordismPresentation.StringNets.HasPaths`: the edges are paths between their ends.
* `BordismPresentation.StringNets.HasPaths.exists_rest`: the graph away from a vertex.
* `BordismPresentation.StringNets.HasPaths.exists_isStar`: the star disc.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S]

/-- The edges of the graph are continuous paths between their ends, which meet the vertices there
only. -/
structure HasPaths (L : GraphData C S) : Prop where
  vertex_injective : Function.Injective L.vertex
  continuousOn : ∀ e, ContinuousOn (L.edge e) (Icc 0 1)
  edge_zero : ∀ e, L.edge e 0 = L.vertex (L.source e)
  edge_one : ∀ e, L.edge e 1 = L.vertex (L.target e)
  edge_notMem : ∀ e, ∀ t ∈ Ioo (0 : ℝ) 1, L.edge e t ∉ range L.vertex
  mem_halfEdges : ∀ v a, a ∈ L.halfEdges v ↔ cond a.2 (L.source a.1 = v) (L.target a.1 = v)

variable {L : GraphData C S} {v : Fin L.numVertices}

/-- **The graph away from a vertex** is a closed set off the vertex. -/
theorem HasPaths.exists_rest [T2Space S] (H : HasPaths L) (v : Fin L.numVertices) {ε : ℝ}
    (hε : 0 < ε) : ∃ K, IsClosed K ∧ L.vertex v ∉ K ∧ (∀ v', L.vertex v' ∉ K → v' = v) ∧
      ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, L.edge e t ∉ K →
        ∃ a ∈ L.halfEdges v, ∃ s ∈ Icc 0 ε, L.edge e t = L.germ a s := by
  let J : Fin L.numEdges → Set ℝ := fun e =>
    {t | ((e, true) ∈ L.halfEdges v → ε ≤ t) ∧ ((e, false) ∈ L.halfEdges v → t ≤ 1 - ε)}
  have hJ : ∀ e, IsClosed (J e) := fun e => by
    by_cases ht : (e, true) ∈ L.halfEdges v <;> by_cases hf : (e, false) ∈ L.halfEdges v <;>
      simp only [J, ht, hf, true_implies, false_implies, true_and, and_true, ofPred_true]
    exacts [(isClosed_le continuous_const continuous_id).inter
      (isClosed_le continuous_id continuous_const), isClosed_le continuous_const continuous_id,
      isClosed_le continuous_id continuous_const, isClosed_univ]
  refine ⟨L.vertex '' {v}ᶜ ∪ ⋃ e, L.edge e '' (Icc 0 1 ∩ J e), (toFinite _).isClosed.union
    (isClosed_iUnion_of_finite fun e => ((isCompact_Icc.inter_right (hJ e)).image_of_continuousOn
      ((H.continuousOn e).mono inter_subset_left)).isClosed), ?_, fun v' hv' => ?_,
    fun e t ht hn => ?_⟩
  · rintro (⟨v', hv', e⟩ | hx)
    · exact hv' (H.vertex_injective e)
    · obtain ⟨e, t, ⟨ht, ht₁, ht₂⟩, he⟩ := mem_iUnion.1 hx
      rcases ht.1.eq_or_lt with rfl | h3
      · exact (ht₁ ((H.mem_halfEdges v (e, true)).2 (H.vertex_injective
          ((H.edge_zero e).symm.trans he)))).not_gt hε
      rcases ht.2.eq_or_lt with rfl | h4
      · linarith [ht₂ ((H.mem_halfEdges v (e, false)).2 (H.vertex_injective
          ((H.edge_one e).symm.trans he)))]
      · exact H.edge_notMem e t ⟨h3, h4⟩ ⟨v, he.symm⟩
  · by_contra hne
    exact hv' (.inl ⟨v', hne, rfl⟩)
  · by_cases hJt : t ∈ J e
    · exact absurd (.inr (mem_iUnion.2 ⟨e, t, ⟨ht, hJt⟩, rfl⟩)) hn
    · simp only [J, mem_ofPred_eq, not_and_or, Classical.not_imp, not_le] at hJt
      rcases hJt with ⟨ha, hlt⟩ | ⟨ha, hlt⟩
      · exact ⟨_, ha, t, ⟨ht.1, hlt.le⟩, rfl⟩
      · exact ⟨_, ha, 1 - t, ⟨by linarith [ht.2], by linarith⟩, by simp [GraphData.germ]⟩

variable [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {U : Set S} {g : ℂ → S}

/-- The edges of a coloured graph are paths between their ends. -/
theorem hasPaths (G : ColouredGraph C σ U) : HasPaths G.toGraphData where
  vertex_injective := G.vertex_injective
  continuousOn e := continuousOn_iff_continuous_domRestrict.2 (G.isPLPath e).1
  edge_zero := G.edge_zero
  edge_one := G.edge_one
  edge_notMem e t ht := (G.edge_mem e t ht).2
  mem_halfEdges := G.mem_halfEdges

/-- **A star disc from straight half-edges.** -/
theorem HasPaths.exists_isStar [T2Space S] (H : HasPaths L) (hd : IsEmbeddedDisc σ U g) {m : ℂ}
    (hm : m ∈ openUnitSquare) (hv : L.vertex v = g m) {w : List ℂ}
    (hlen : w.length = (L.halfEdges v).length) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    (hw : ∀ (i : ℕ) a z, (L.halfEdges v)[i]? = some a → w[i]? = some z →
      ∀ t ∈ Icc 0 ε, m + t • z ∈ unitSquare ∧ L.germ a t = g (m + t • z))
    (hne : ∀ z ∈ w, z ≠ 0) (hray : w.Pairwise fun z z' => ¬ SameRay ℝ z z')
    (hccw : w.Triplewise CcwVec) :
    ∃ g' : ℂ → S, IsEmbeddedDisc σ U g' ∧ L.IsStar g' unitSquare v squareCentre
      ((List.range (L.halfEdges v).length).map fun i => bottomPoint (L.halfEdges v).length i) := by
  obtain ⟨K, hK, hmK, hVK, hrest⟩ := H.exists_rest v hε.1
  -- a small round piece which meets the graph in the legs only
  obtain ⟨r, hr, hball, hrw⟩ : ∃ r : ℝ, 0 < r ∧
      Metric.closedBall m r ⊆ openUnitSquare ∩ g ⁻¹' Kᶜ ∧ ∀ z ∈ w, r ≤ ε * ‖z‖ := by
    have hN : openUnitSquare ∩ g ⁻¹' Kᶜ ∈ 𝓝 m := inter_mem (isOpen_openUnitSquare.mem_nhds hm)
      (((continuousOn_disc hd).continuousAt (mem_of_superset (isOpen_openUnitSquare.mem_nhds hm)
        openUnitSquare_subset)).preimage_mem_nhds (hK.isOpen_compl.mem_nhds (hv ▸ hmK)))
    obtain ⟨r₀, hr₀, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hN
    have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ w.toFinset, r ≤ ε * ‖z‖ :=
      (Finset.eventually_all _).2 fun z hz => mem_of_superset (Ioc_mem_nhdsGT (mul_pos hε.1
        (norm_pos_iff.2 (hne z (List.mem_toFinset.1 hz))))) fun r hr => hr.2
    obtain ⟨r, ⟨hr, hr'⟩, hrw⟩ := ((eventually_mem_set.2 (Ioc_mem_nhdsGT hr₀)).and h2).exists
    exact ⟨r, hr, (Metric.closedBall_subset_closedBall hr').trans hb,
      fun z hz => hrw z (List.mem_toFinset.2 hz)⟩
  set Q := Metric.closedBall m r with hQdef
  have hQ : IsPiece Q := ⟨Metric.isClosed_closedBall, convex_closedBall _ _,
    fun z hz => openUnitSquare_subset (hball hz).1⟩
  have hpos : ∀ {z}, z ∈ w → 0 < r / ‖z‖ ∧ r / ‖z‖ ≤ ε := fun {z} hz =>
    have hz0 := norm_pos_iff.2 (hne z hz)
    ⟨div_pos hr hz0, (div_le_iff₀ hz0).2 (hrw z hz)⟩
  have hstar : L.IsStar g Q v m (w.map fun z => m + (r / ‖z‖) • z) := by
    refine ⟨Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr), ?_, by simp [hlen],
      hv, fun i a x hi hx => ?_, fun v' ⟨z, hz, e⟩ => ?_, fun e t ht ⟨z, hz, het⟩ => ?_⟩
    · simp only [List.mem_map, hQdef, frontier_closedBall m hr.ne', mem_sphere_iff_norm]
      rintro _ ⟨z, hz, rfl⟩
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hpos hz).1.le,
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 (hne z hz))]
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans hx)
      obtain ⟨hp, hpε⟩ := hpos (List.mem_of_getElem? hz)
      have hI : MapsTo (fun t => r / ‖z‖ * t) (Icc 0 1) (Icc 0 ε) := fun t ht =>
        ⟨mul_nonneg hp.le ht.1, (mul_le_of_le_one_right hp.le ht.2).trans hpε⟩
      refine ⟨fun t => r / ‖z‖ * t, mul_zero _, (strictMono_mul_left_of_pos hp).strictMonoOn _,
        by fun_prop, fun t ht => ⟨(hI ht).1, (hI ht).2.trans hε.2⟩, fun t ht => ?_⟩
      rw [(hw i a z hi hz _ (hI ht)).2]
      congr 1
      simp only [Complex.real_smul]
      push_cast
      ring
    · exact hVK v' (e ▸ (hball hz).2)
    · obtain ⟨a, ha, s, hs, hes⟩ := hrest e t ht (het ▸ (hball hz).2)
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
      obtain ⟨hil, -⟩ := List.getElem?_eq_some_iff.1 hi
      have hwi : w[i]? = some (w[i]'(hlen ▸ hil)) := List.getElem?_eq_getElem _
      set x := w[i]'(hlen ▸ hil)
      have hxw := List.mem_of_getElem? hwi
      obtain ⟨hsq, hgs⟩ := hw i a x hi hwi s hs
      obtain rfl := hd.injOn (hQ.subset hz) hsq (het.trans (hes.trans hgs))
      refine ⟨m + (r / ‖x‖) • x, List.mem_map_of_mem hxw, m + s • x, ?_, het⟩
      rw [hQdef, mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
        at hz
      have hs' : s ≤ r / ‖x‖ := (le_div_iff₀ (norm_pos_iff.2 (hne x hxw))).2 hz
      rw [segment_eq_image']
      have hp := (hpos hxw).1
      refine ⟨s / (r / ‖x‖), ⟨div_nonneg hs.1 hp.le, (div_le_one hp).2 hs'⟩, ?_⟩
      show m + (s / (r / ‖x‖)) • (m + (r / ‖x‖) • x - m) = m + s • x
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hp.ne']
  refine exists_isStar_disc hd hQ hstar ?_ ?_
  · rw [List.Nodup, List.pairwise_map]
    refine (List.pairwise_iff_forall_sublist.2 fun {a b} hab => ?_)
    have ha : a ∈ w := hab.subset (by simp)
    have hb : b ∈ w := hab.subset (by simp)
    intro e
    refine (List.pairwise_iff_forall_sublist.1 hray hab) ?_
    have e' := add_left_cancel e
    exact (SameRay.sameRay_pos_smul_right a (hpos ha).1).trans
      (e' ▸ SameRay.sameRay_pos_smul_left b (hpos hb).1) fun h =>
        absurd ((smul_eq_zero.1 h).resolve_left (hpos ha).1.ne') (hne a ha)
  · refine List.triplewise_map.2 (List.triplewise_iff_getElem.2 fun i j k hij hjk hk => ?_)
    simp only [Ccw, id, add_sub_cancel_left]
    exact (ccwVec_smul_iff (hpos (List.getElem_mem _)).1 (hpos (List.getElem_mem _)).1
      (hpos (List.getElem_mem _)).1).2 (List.triplewise_iff_getElem.1 hccw i j k hij hjk hk)

end BordismPresentation.StringNets
