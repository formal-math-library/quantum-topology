import Canon.Lemmas.BordismPresentation.StringNet.Moves.EdgePlaces
import Canon.Lemmas.BordismPresentation.StringNet.Moves.Refine

/-!
# The square across an erased edge in the coarser decomposition

The square across an erased edge misses the skeleton of the decomposition without that edge, and
its middle lies in the merged polygon.

## Main results

* `BordismPresentation.StringNets.IsEdgePlaces.notMem_skeleton`: the square misses the skeleton.
* `BordismPresentation.StringNets.IsEdgePlaces.centre_mem_merged`: its middle is in the polygon.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s t

variable {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {Δ : CellDecomposition σ M base} {Δ' : CellDecomposition σ M' base'} {ι : D' → D} {d : D}

omit [T2Space S] in
/-- The inside of an erased edge is off the skeleton of the coarser decomposition. -/
theorem arc_notMem_skeleton_of_edgeErasure (hM : M.IsEdgeErasure M' ι d)
    (hE : Extends Δ' Δ ι) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : Δ.arc d t ∉ Δ'.skeleton := by
  rintro (h | h)
  · rw [range_point_of_edgeErasure hM hE] at h
    exact Δ.arc_notMem d t ht h
  obtain ⟨x, hx⟩ := mem_iUnion.1 h
  obtain ⟨φ, hφ0, hφ1, -, hφc, -, hφ⟩ := exists_param_of_edgeErasure hM hE x
  obtain ⟨r, hr, he⟩ := arc_image_subset hφ0 hφ1 hφc hφ hx
  rcases eq_or_lt_of_le hr.1 with rfl | h0
  · exact Δ.arc_notMem d t ht ⟨_, (Δ.arc_zero _).symm.trans he⟩
  rcases eq_or_lt_of_le hr.2 with rfl | h1
  · exact Δ.arc_notMem d t ht ⟨_, (arc_one Δ _).symm.trans he⟩
  refine Δ.arc_disjoint (ι x) d (fun hed => ?_) r ⟨h0, h1⟩ t ht he
  rcases (M.edge_eq_iff _ _).1 hed with h2 | h2
  · exact hM.ne_left x h2.symm
  · exact hM.ne_right x (by rw [h2, M.flip_flip])

variable {P : DualPlaces M} {h : ℂ → S} {Lp Lm : ℂ →ᵃ[ℝ] ℂ} (H : IsEdgePlaces Δ d P h Lp Lm)
include H

omit [T2Space S] in
/-- **The square misses the coarser skeleton.** -/
theorem IsEdgePlaces.notMem_skeleton (hM : M.IsEdgeErasure M' ι d) (hE : Extends Δ' Δ ι) {z : ℂ}
    (hz : z ∈ unitSquare) : h z ∉ Δ'.skeleton := fun hk => by
  obtain ⟨-, t, ht, he⟩ := H.mem_skeleton hz (skeleton_subset_of_edgeErasure hM hE hk)
  exact arc_notMem_skeleton_of_edgeErasure hM hE ht (he ▸ hk)

/-- **The middle of the square lies in the merged polygon.** -/
theorem IsEdgePlaces.centre_mem_merged (hM : M.IsEdgeErasure M' ι d) (hE : Extends Δ' Δ ι) {x : D'}
    (hx : ι x = (M.rot⁻¹ * M.flip) d) :
    h ⟨1 / 2, 1 / 2⟩ ∈ Δ'.cell (M'.face x) '' openUnitSquare := by
  have hface : M.face ((M.rot⁻¹ * M.flip) d) = M.face d :=
    ((M.face_eq_iff _ _).2 ⟨1, by simp⟩).symm
  obtain ⟨φ, hφ0, -, hφm, hφc, hφI, hφ⟩ := exists_param_of_edgeErasure hM hE x
  have hsub := cell_image_subset (skeleton_subset_of_edgeErasure hM hE) hφ0 hφm hφc hφI hφ
  rw [hx, hface] at hsub
  obtain ⟨hpu, -, -, -, hcu, -⟩ := isPiece_halves
  have hc : (⟨1 / 2, 1 / 2⟩ : ℂ) ∈ unitSquare := (hpu.frontier_subset hcu).1
  have hcl : h ⟨1 / 2, 1 / 2⟩ ∈ closure (Δ'.cell (M'.face x) '' openUnitSquare) := by
    refine closure_mono ?_ (ContinuousWithinAt.mem_closure_image
      (f := h) (s := openUnitSquare ∩ {z | 1 / 2 < z.im}) (x := ⟨1 / 2, 1 / 2⟩) ?_ ?_)
    · rintro _ ⟨z, ⟨hz, hzi⟩, rfl⟩
      obtain ⟨-, ho, he⟩ := H.left z (openUnitSquare_subset hz) hzi.le
      exact hsub (he ▸ mem_image_of_mem _ (ho hzi))
    · exact (((continuousOn_disc H.disc).continuousWithinAt hc).mono
        fun z hz => openUnitSquare_subset hz.1)
    · refine mem_closure_of_tendsto (f := fun r : ℝ => (⟨1 / 2, 1 / 2 + r⟩ : ℂ)) (b := 𝓝[>] 0) ?_ ?_
      · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
        refine (Continuous.tendsto' ?_ _ _ (by simp))
        exact Complex.equivRealProdCLM.symm.continuous.comp
          (continuous_const.prodMk (continuous_const.add continuous_id))
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with r hr
        exact ⟨⟨⟨by norm_num, by norm_num⟩, by simp; linarith [hr.1], by simp; linarith [hr.2]⟩,
          by simpa using hr.1⟩
  rcases Δ'.cover (h ⟨1 / 2, 1 / 2⟩) with hk | hg
  · exact absurd hk (H.notMem_skeleton hM hE hc)
  obtain ⟨g, hg⟩ := mem_iUnion.1 hg
  suffices hgx : g = M'.face x by rwa [hgx] at hg
  by_contra hne
  obtain ⟨_, ⟨z₁, hz₁, he₁⟩, z₂, hz₂, he₂⟩ :=
    mem_closure_iff.1 hcl _ (isPlaneChart_cell Δ' g).isOpen_image hg
  exact Δ'.cell_disjoint g _ hne z₁ hz₁ z₂ hz₂ (he₁.trans he₂.symm)

end BordismPresentation.StringNets
