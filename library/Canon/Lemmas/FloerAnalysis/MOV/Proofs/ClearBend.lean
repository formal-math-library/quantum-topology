/-
A bend of a side is moved, keeping the knot, into a chart off the circles of a placed diagram.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotBends

/-!
# Bends clear of the circles of a diagram

A diagram placed at a side relative to a knot leaves points of the frontier of the side off the
knot and off its circles: the basepoint is off the circles and a surface has no isolated points.
A bend off the knot is moved, keeping the knot and the side, to such a point next to the basepoint
and shrunk there, so that its chart misses the knot and all circles and its centre lies in the
region of the basepoint.

## Main results

* `FloerAnalysis.MOV.exists_clearBend`.
-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.MOV

open Canon Canon.BirthModel Bridge.Stable

variable {M : ClosedOrientedManifold 3} {K : Circle → M.carrier} {U V : Set M.carrier}

/-- A bend off a knot of a side with a placed diagram is moved, keeping the knot, to one whose
chart misses the knot and the circles of the diagram. -/
theorem exists_clearBend {P : PointedDiagram} {y : Set P.Surface} {e : P.Surface → M.carrier}
    (hK : Topology.IsEmbedding K) (hU : IsKnotSide K U) (hb : IsBendOff (range K) U V)
    (hP : IsKnotPlaced P y K U e) :
    ∃ (V' : Set M.carrier) (ψ : OpenPartialHomeomorph M.carrier Space),
      IsBendChart (range K) U V' ψ ∧ (∀ i, Disjoint ψ.source (range (e ∘ P.lower i))) ∧
        (∀ j, Disjoint ψ.source (range (e ∘ P.upper j))) ∧
          IsFlowMovableKeeping (range K) V' V ∧
          ∃ x m, e x = ψ.symm 0 ∧
            x ∈ connectedComponentIn (⋃ j, range (P.lower j) ∪ range (P.upper j))ᶜ (P.w m) := by
  classical
  obtain ⟨ψ₁, hψ₁⟩ := isBendOff_iff_exists_isBendChart.1 hb
  obtain ⟨hflat, hfin, -⟩ := hU.isFlatSide
  -- a point of the surface off the circles, the basepoints and the second mark
  set A : Set P.Surface := (⋃ i, range (P.lower i)) ∪ ⋃ j, range (P.upper j)
  have hA : IsCompact A :=
    (isCompact_iUnion fun i => isCompact_range (P.lower_isSmoothEmbedding i).isEmbedding.continuous
      ).union (isCompact_iUnion fun j =>
        isCompact_range (P.upper_isSmoothEmbedding j).isEmbedding.continuous)
  obtain ⟨m⟩ : Nonempty (Fin P.k) := ⟨⟨0, by rw [hP.k_eq_one]; norm_num⟩⟩
  set c := chartAt ℂ (P.w m)
  have hF : (range P.w ∪ y).Finite := (finite_range P.w).union hP.subsingleton.finite
  have hAu : (⋃ j, range (P.lower j) ∪ range (P.upper j)) = A := iUnion_union_distrib ..
  -- the region of the basepoint
  set R : Set P.Surface := connectedComponentIn Aᶜ (P.w m)
  have : LocallyConnectedSpace P.Surface := ChartedSpace.locallyConnectedSpace ℂ P.Surface
  have hR : IsOpen R := hA.isClosed.isOpen_compl.connectedComponentIn
  have hwR : P.w m ∈ R := mem_connectedComponentIn (P.w_notMem m)
  obtain ⟨x, hxR, hxF⟩ : ∃ x, x ∈ R ∧ x ∉ range P.w ∪ y := by
    have hn : c '' (c.source ∩ R) ∈ 𝓝 (c (P.w m)) :=
      (c.isOpen_image_of_subset_source (c.open_source.inter hR) inter_subset_left).mem_nhds
        ⟨_, ⟨mem_chart_source ℂ _, hwR⟩, rfl⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, hne⟩ :=
      ((infinite_of_mem_nhds _ hn).sdiff (hF.image c)).nonempty
    exact ⟨x, hx.2, fun h => hne ⟨x, h, rfl⟩⟩
  have hxA : x ∉ A := connectedComponentIn_subset _ _ hxR
  obtain ⟨O, hO, hOR⟩ := hP.isEmbedding.isInducing.isOpen_iff.1 hR
  set C : Set M.carrier := e '' A
  have hC : IsCompact C := hA.image hP.isEmbedding.continuous
  have hCc : IsOpen Cᶜ := hC.isClosed.isOpen_compl
  have hq : e x ∈ frontier U \ range K := by
    refine ⟨hP.range_eq ▸ mem_range_self x, fun h => hxF ?_⟩
    obtain ⟨z, hz, hzx⟩ := (hP.inter_eq ▸ ⟨h, hP.range_eq ▸ mem_range_self x⟩ :
      e x ∈ e '' (range P.w ∪ y))
    exact hP.isEmbedding.injective hzx ▸ hz
  -- the centre of the bend is moved there
  have h0 : (0 : Space) ∈ ψ₁.target := hψ₁.2.1 (mem_closedBall_self (by norm_num))
  have hp : ψ₁.symm 0 ∈ frontier U \ range K :=
    ⟨(mem_frontier_iff_flat hψ₁.1 (fun z hz => (hψ₁.2.2.1 z hz).1) (ψ₁.map_target h0)).2
      (by rw [ψ₁.right_inv h0]; simp [flat]),
      disjoint_left.1 hψ₁.2.2.2.2 (ψ₁.map_target h0)⟩
  obtain ⟨g, hg, hgx⟩ :=
    exists_isMoveKeeping_apply_eq (isCompact_range hK.continuous).isClosed hflat hfin hp hq
  have h₂ := hψ₁.image g hg.image_eq
  rw [hg.1] at h₂
  set ψ₂ := g.symm.toHomeomorph.toOpenPartialHomeomorph.trans ψ₁
  have hc : ψ₂.symm 0 = e x := hgx
  -- and shrunk off the circles
  obtain ⟨k, hk, hkC, -⟩ := exists_isMoveKeeping_shrink h₂.1 h₂.2.2.2.2
    (by norm_num : (0 : ℝ) ≤ 128) h₂.2.1 (fun z hz => (h₂.2.2.1 z hz).1)
    (N := Cᶜ ∩ O) ((hCc.inter hO).mem_nhds (by
      rw [hc]
      refine ⟨?_, show x ∈ e ⁻¹' O from hOR.symm ▸ hxR⟩
      rintro ⟨z, hz, hzx⟩
      exact hxA (hP.isEmbedding.injective hzx ▸ hz)))
  have h₃ := h₂.image k hk.image_eq
  rw [hk.1] at h₃
  have h₄ := h₃.restrOpen hCc (by
    rintro _ ⟨z, hz, rfl⟩
    exact (hkC ⟨ψ₂.symm z, ⟨z, hz, rfl⟩, rfl⟩).1)
  refine ⟨_, _, h₄, fun i => ?_, fun j => ?_, ((hg.2 V).trans (hk.2 _)).symm, ?_⟩
  · rw [range_comp]
    exact disjoint_left.2 fun z hz hzc =>
      hz.2 (image_mono (subset_union_of_subset_left (subset_iUnion _ i) _) hzc)
  · rw [range_comp]
    exact disjoint_left.2 fun z hz hzc =>
      hz.2 (image_mono (subset_union_of_subset_right (subset_iUnion _ j) _) hzc)
  · have h0₄ := h₄.2.1 (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 128))
    obtain ⟨z, hz⟩ := hP.range_eq.symm ▸ (mem_frontier_iff_flat h₄.1
      (fun z hz => (h₄.2.2.1 z hz).1) (OpenPartialHomeomorph.map_target _ h0₄)).2
        (by rw [OpenPartialHomeomorph.right_inv _ h0₄]; simp [flat])
    refine ⟨z, m, hz, ?_⟩
    rw [hAu]
    change z ∈ R
    rw [← hOR, mem_preimage, hz]
    exact (hkC ⟨ψ₂.symm 0, ⟨0, mem_closedBall_self (by norm_num), rfl⟩, rfl⟩).2

end FloerAnalysis.MOV

end
