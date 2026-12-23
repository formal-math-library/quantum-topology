/-
The closed polygons of a PLCW decomposition cover the surface.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Restrict
import Canon.Lemmas.BordismPresentation.StringNet.PLCW.Polygons

/-!
# The closed polygons cover the surface

An open edge has no inner points in the surface, so the closed polygons of a PLCW decomposition
cover the surface, and the points close to a point come from polygons close to its preimages.

## Main results

* `BordismPresentation.StringNets.Polygons.exists_map_eq`: the closed polygons cover the surface.
* `BordismPresentation.StringNets.Polygons.iUnion_image_mem_nhds`: neighbourhoods of a point.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [T2Space S] {σ : SurfaceOrientation S} {P : Set S}
  {𝒜 𝒞 : Set (Set S)}

/-- An open edge is not a neighbourhood of a point. -/
theorem IsEdgePath.notMem_nhds {a : Set S} {γ : ℝ → S} (hγ : IsEdgePath P a γ)
    (hPa : Disjoint P a) (x : S) : a ∉ 𝓝 x := by
  intro ha
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have h1 : ∀ᶠ w in 𝓝 (e x), w ∈ e.target ∧ e.symm w ∈ a :=
    inter_mem (e.open_target.mem_nhds (e.map_source hx))
      (e.continuousAt_symm (e.map_source hx) (by rwa [e.left_inv hx]))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h1
  have h2 : ∀ w ∈ Metric.ball (e x) r, ∃ t ∈ Ioo (0 : ℝ) 1, γ t = e.symm w := fun w hw => by
    have := (hball hw).2
    rwa [← hγ.image_eq] at this
  choose! τ hτ hτe using h2
  have hc : ContinuousOn τ (Metric.ball (e x) r) := fun w hw => by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨N, hN, h⟩ := hγ.exists_nhds hPa (hτ w hw) hε
    rw [hτe w hw] at hN
    filter_upwards [(e.continuousAt_symm (hball hw).1).continuousWithinAt hN, self_mem_nhdsWithin]
      with v hv hv'
    exact h _ (Ioo_subset_Icc_self (hτ v hv')) ((hτe v hv').symm ▸ hv)
  have hi : InjOn τ (Metric.ball (e x) r) := fun v hv w hw h => e.symm.injOn (hball hv).1
    (hball hw).1 (by rw [← hτe v hv, ← hτe w hw, h])
  have htri : convexHull ℝ {e x, e x + (r / 3 : ℝ), e x + (r / 3 : ℝ) * Complex.I} ⊆
      Metric.ball (e x) r := convexHull_min (by
    simp only [insert_subset_iff, singleton_subset_iff, Metric.mem_ball, dist_eq_norm]
    simp [abs_of_pos, hr]
    linarith) (convex_ball _ r)
  refine not_injOn_of_triangle ?_ ?_ ?_ (hc.mono htri) (hi.mono htri) <;> rw [segment_eq_image'] <;>
    rintro ⟨t, ht, hte⟩ <;> have hre := congrArg Complex.re hte <;>
    have him := congrArg Complex.im hte <;> simp at hre him <;>
      first
        | nlinarith [ht.1, ht.2]
        | (rcases him with rfl | rfl <;> nlinarith)

/-- An open edge together with the vertices is closed. -/
theorem IsPLCWDecomposition.isClosed_union_edge (h : IsPLCWDecomposition P 𝒜 𝒞) {a : Set S}
    (ha : a ∈ 𝒜) : IsClosed (P ∪ a) := by
  obtain ⟨γ, hγ⟩ := h.exists_path a ha
  have : P ∪ a = P ∪ γ '' Icc 0 1 := by
    rw [← Ioo_union_both zero_le_one, image_union, image_pair, hγ.image_eq, union_comm a,
      ← union_assoc, union_eq_self_of_subset_right (insert_subset hγ.zero_mem
        (singleton_subset_iff.2 hγ.one_mem))]
  rw [this]
  exact h.finite_vertices.isClosed.union
    (isCompact_Icc.image_of_continuousOn hγ.continuousOn).isClosed

namespace Polygons

variable (K : Polygons σ P 𝒜 𝒞)

/-- **The closed polygons cover the surface.** -/
theorem exists_map_eq (x : S) : ∃ c, ∃ z ∈ unitSquare, K.map c z = x := by
  by_contra hx
  have hc : IsClosed (⋃ c, K.map c '' unitSquare) :=
    haveI := K.isPLCW.finite_cells.to_subtype
    isClosed_iUnion_of_finite fun c =>
      (isCompact_unitSquare.image_of_continuousOn (K.continuousOn_map c)).isClosed
  have hmem : ∀ y, y ∉ ⋃ c, K.map c '' unitSquare → y ∈ P ∨ ∃ a ∈ 𝒜, y ∈ a := fun y hy => by
    rcases K.isPLCW.mem_or y with h | h | ⟨c, hc, h⟩
    · exact .inl h
    · exact .inr h
    · obtain ⟨z, hz, rfl⟩ : y ∈ K.map ⟨c, hc⟩ '' openUnitSquare :=
        (K.isCellMap ⟨c, hc⟩).image_eq ▸ h
      exact (hy (mem_iUnion.2 ⟨⟨c, hc⟩, z, openUnitSquare_subset hz, rfl⟩)).elim
  by_cases h : ∃ y ∉ ⋃ c, K.map c '' unitSquare, y ∉ P
  · obtain ⟨y, hy, hyP⟩ := h
    obtain ⟨a, ha, hya⟩ := (hmem y hy).resolve_left hyP
    obtain ⟨γ, hγ⟩ := K.isPLCW.exists_path a ha
    refine hγ.notMem_nhds (K.isPLCW.disjoint_edge ha) y ?_
    have hN : IsClosed (⋃ b ∈ 𝒜 \ {a}, (P ∪ b)) := (K.isPLCW.finite_edges.subset
      sdiff_subset).isClosed_biUnion fun b hb => K.isPLCW.isClosed_union_edge hb.1
    refine mem_of_superset (inter_mem (hc.isOpen_compl.mem_nhds hy) (inter_mem
      (K.isPLCW.finite_vertices.isClosed.isOpen_compl.mem_nhds hyP)
      (hN.isOpen_compl.mem_nhds ?_))) ?_
    · intro h
      obtain ⟨b, hb, h | h⟩ := mem_iUnion₂.1 h
      · exact hyP h
      · exact hb.2 (K.isPLCW.edge_eq hb.1 ha h hya)
    · rintro w ⟨h1, h2, h3⟩
      obtain ⟨b, hb, hwb⟩ := (hmem w h1).resolve_left h2
      by_contra hwa
      exact h3 (mem_biUnion ⟨hb, fun e => hwa (e ▸ hwb)⟩ (.inr hwb))
  · push Not at h
    have hx' : x ∉ ⋃ c, K.map c '' unitSquare := fun h => by
      obtain ⟨c, z, hz, e⟩ := mem_iUnion.1 h
      exact hx ⟨c, z, hz, e⟩
    exact infinite_of_mem_nhds _ ((chartAt ℂ x).image_mem_nhds (mem_chart_source ℂ x)
      (hc.isOpen_compl.mem_nhds hx')) ((K.isPLCW.finite_vertices.subset h).image _)

/-- Points close to a point come from polygons close to its preimages. -/
theorem iUnion_image_mem_nhds {x : S} {W : 𝒞 → Set ℂ}
    (hW : ∀ c, ∀ z ∈ unitSquare, K.map c z = x → W c ∈ 𝓝 z) :
    (⋃ c, K.map c '' (W c ∩ unitSquare)) ∈ 𝓝 x := by
  have hc : IsClosed (⋃ c, K.map c '' (unitSquare \ interior (W c))) :=
    haveI := K.isPLCW.finite_cells.to_subtype
    isClosed_iUnion_of_finite fun c => ((isCompact_unitSquare.diff
      isOpen_interior).image_of_continuousOn ((K.continuousOn_map c).mono sdiff_subset)).isClosed
  refine mem_of_superset (hc.isOpen_compl.mem_nhds fun h => ?_) fun y hy => ?_
  · obtain ⟨c, z, hz, e⟩ := mem_iUnion.1 h
    exact hz.2 (mem_interior_iff_mem_nhds.2 (hW c z hz.1 e))
  · obtain ⟨c, z, hz, rfl⟩ := K.exists_map_eq y
    refine mem_iUnion.2 ⟨c, mem_image_of_mem _ ⟨?_, hz⟩⟩
    by_contra hn
    exact hy (mem_iUnion.2 ⟨c, mem_image_of_mem _ ⟨hz, fun h => hn (interior_subset h)⟩⟩)

/-- Every edge has a side. -/
theorem exists_edge_eq (a : 𝒜) : ∃ s, K.edge s = a := by
  obtain ⟨γ, hγ⟩ := K.isPLCW.exists_path a a.2
  obtain ⟨c, z, hz, h⟩ := K.exists_map_eq (γ (1 / 2))
  obtain ⟨j, hj, -⟩ := K.exists_side_of_map_mem (a := a) hz
    (h ▸ hγ.image_eq ▸ mem_image_of_mem γ (by norm_num))
  exact ⟨_, hj⟩

end Polygons

end BordismPresentation.StringNets
