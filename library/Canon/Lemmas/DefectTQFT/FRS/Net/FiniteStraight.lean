/-
A net is straight off finitely many points.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.StarStraight
import Canon.Lemmas.DefectTQFT.FRS.Net.Local

/-!
# Nets off finitely many points

A net in a compact surface is straight off finitely many of its points, which may be taken to
meet every part of the net and every circle of the boundary.

## Main results

* `DefectTQFT.Net.IsNet.exists_finite_straight`.
-/

open Set Filter Metric Topology
open scoped Manifold ContDiff

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- A disc meets the boundary in a connected set. -/
theorem Disc.isPreconnected_boundary_inter (D : Disc X) :
    _root_.IsPreconnected ((𝓡∂ 2).boundary X ∩ D.carrier) := by
  have heq : (𝓡∂ 2).boundary X ∩ D.carrier =
      D.coord.symm '' (closedBall D.centre D.radius ∩ {z : Plane | z 0 = 0}) := by
    ext x
    constructor
    · rintro ⟨hb, hx⟩
      exact ⟨D.coord x, ⟨hx.2, (isBoundaryPoint_iff_zero D.chart hx.1).1 hb⟩,
        D.coord.left_inv (by rw [D.coord_source]; exact hx.1)⟩
    · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
      have ht := D.mem_target hz (show 0 ≤ z 0 from (hz0 : z 0 = 0).ge)
      have hs : D.coord.symm z ∈ D.chart.source := D.coord_source ▸ D.coord.map_target ht
      refine ⟨(isBoundaryPoint_iff_zero D.chart hs).2 ?_, hs, ?_⟩
      · show D.coord (D.coord.symm z) 0 = 0
        rw [D.coord.right_inv ht]; exact hz0
      · rw [mem_preimage, D.coord.right_inv ht]; exact hz
  rw [heq]
  refine (((convex_closedBall _ _).inter ?_).isPreconnected).image _
    (D.continuousOn_coord_symm.mono (inter_subset_inter_right _ fun z hz =>
      show 0 ≤ z 0 from (hz : z 0 = 0).ge))
  exact (convex_singleton (0 : ℝ)).linear_preimage
    (EuclideanSpace.proj (0 : Fin 2)).toLinearMap

/-- **A net is straight off finitely many points**, which meet its parts and the circles of the
boundary. -/
theorem IsNet.exists_finite_straight [IsManifold (𝓡∂ 2) ∞ X] [T2Space X] [CompactSpace X]
    {G : Set X} (hG : IsNet G) :
    ∃ F : Set X, F.Finite ∧ F ⊆ G ∧
      (∀ x ∈ G \ F, ∃ (W : Disc X) (t : ℝ), W.centrePt = x ∧
        IsStar G W ![fun _ => t, fun _ => t + Real.pi]) ∧
      (∀ x ∈ G, (connectedComponentIn G x ∩ F).Nonempty) ∧
      ∀ x ∈ (𝓡∂ 2).boundary X, (connectedComponentIn ((𝓡∂ 2).boundary X) x ∩ F).Nonempty := by
  choose W n θ hc hs using fun x (hx : x ∈ G) => hG.hasStar x hx
  have hmem : ∀ x hx, x ∈ (W x hx).openPart := fun x hx => by
    simpa [hc x hx] using (W x hx).centrePt_mem_openPart
  obtain ⟨I, hI⟩ := hG.isClosed.isCompact.elim_finite_subcover
    (fun y : G => (W y y.2).openPart) (fun y => (W y y.2).isOpen_openPart)
    fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hmem y hy⟩
  refine ⟨Subtype.val '' (I : Set G), I.finite_toSet.image _, Subtype.coe_image_subset _ _,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨⟨y, hy⟩, hyI, hxy⟩ := mem_iUnion₂.1 (hI hx.1)
    refine (hs y hy).exists_straight hG.boundary_subset ⟨hx.1, hxy⟩ fun he =>
      hx.2 ⟨⟨y, hy⟩, hyI, ?_⟩
    exact (((W y hy).coord.injOn (by rw [Disc.coord_source]; exact hxy.1)
      (by rw [Disc.coord_source]; exact (W y hy).centrePt_mem_source)
      (he.trans (W y hy).coord_centrePt.symm)).trans (hc y hy)).symm
  · obtain ⟨⟨y, hy⟩, hyI, hxy⟩ := mem_iUnion₂.1 (hI hx)
    refine ⟨y, ?_, ⟨y, hy⟩, hyI, rfl⟩
    exact (hs y hy).isConnected_inter_carrier.isPreconnected.subset_connectedComponentIn
      ⟨hx, (W y hy).openPart_subset_carrier hxy⟩ inter_subset_left
      ⟨hy, (W y hy).openPart_subset_carrier (hmem y hy)⟩
  · obtain ⟨⟨y, hy⟩, hyI, hxy⟩ := mem_iUnion₂.1 (hI (hG.boundary_subset hx))
    have hxc := (W y hy).openPart_subset_carrier hxy
    have h0 : (W y hy).centre 0 = 0 := (W y hy).centred.resolve_right fun h =>
      (W y hy).not_isBoundaryPoint h hxc hx
    have hyb : y ∈ (𝓡∂ 2).boundary X := by
      rw [← hc y hy]; exact (W y hy).isBoundaryPoint_centrePt_iff.2 h0
    refine ⟨y, ?_, ⟨y, hy⟩, hyI, rfl⟩
    exact ((W y hy).isPreconnected_boundary_inter).subset_connectedComponentIn
      ⟨hx, hxc⟩ inter_subset_left ⟨hyb, (W y hy).openPart_subset_carrier (hmem y hy)⟩

end

end DefectTQFT.Net
