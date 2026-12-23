import Canon.Bridge.Proofs.ShadowStateSum.Rows.EdgeSlots
import Canon.Lemmas.HandleCalculus.LineField.Proofs.CutSurface
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Frame.Regions
import Canon.Topology.PiecewiseLinear.Shadow.StateSum

/-!
# The region map of a triangulated shadow

A map that sends each triangle to the region of its barycentre sends two triangles to one region
exactly when steps across edges that are not singular lead from one to the other, and every region
is the value at some triangle.

## Main results

* `Canon.ShadowRow.regionAt_eq_of_mem`: the points of a triangle off the singular set.
* `Canon.ShadowRow.region_eq_of_regularEdge`, `Canon.ShadowRow.linked_of_region_eq`: the classes.
* `Canon.ShadowRow.exists_triangle_of_region`: the map is onto.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon.GluingSpines HandleCalculus.LineField Canon.Ends

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] {T : SimplicialComplex ℝ E}

/-- The region of a point of a triangle off the singular set is that of its barycentre. -/
theorem regionAt_eq_of_mem (hT : T.faces.Finite) (hX : IsClosedPLSimplePolyhedron T.space)
    {t : Finset E} (ht : t ∈ T.faces) (h3 : t.card = 3) {z : E}
    (hz : z ∈ discPoints T.space) (hzt : z ∈ convexHull ℝ (t : Set E)) :
    regionAt T.space z = regionAt T.space ((3 : ℝ)⁻¹ • ∑ y ∈ t, y) := by
  have hS := isSpineComplex hT hX
  have hopen : (3 : ℝ)⁻¹ • ∑ y ∈ t, y ∈ openFace t :=
    ⟨fun _ ↦ (3 : ℝ)⁻¹, fun _ _ ↦ by norm_num, by simp [h3], by rw [Finset.smul_sum]⟩
  simp only [regionAt, discPoints_eq hT hX]
  rw [connectedComponentIn_diff_singularSet hS ht h3 ⟨hzt, ((discPoints_eq hT hX).subset hz).2⟩,
    connectedComponentIn_diff_singularSet hS ht h3
      ⟨openFace_subset_convexHull t hopen, notMem_singularSet_of_mem_triangle hS ht h3 hopen⟩]

omit [FiniteDimensional ℝ E] in
/-- The two thirds of an edge that is not singular give triangles beside each other. -/
theorem beside_of_regularEdge (hS : IsSpineComplex T) {v y a b : E} (h : IsRegularEdge T v y)
    (ha : T.IsOrderedFace ![v, y, a]) (hb : T.IsOrderedFace ![v, y, b]) :
    Beside hS {v, y, a} {v, y, b} := by
  obtain ⟨hvy, he, hns⟩ := h
  have hcard : (trianglesAt hS.finite ({v, y} : Finset E)).card = 2 := by
    rcases hS.card_trianglesAt hS.finite he (Finset.card_pair hvy) with hc | hc
    · exact hc
    · refine absurd ⟨hvy, ?_⟩ hns
      rw [trianglesAt_pair_eq hS.finite, Set.encard_coe_eq_coe_finsetCard, hc]
      norm_num
  refine ⟨_, he, Finset.card_pair hvy, hcard, ?_, ?_⟩ <;> rw [mem_trianglesAt]
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := isOrderedFace_triple.1 ha
    exact ⟨⟨h₄, Finset.card_eq_three.2 ⟨_, _, _, h₁, h₂, h₃, rfl⟩⟩, by simp [Finset.subset_iff]⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := isOrderedFace_triple.1 hb
    exact ⟨⟨h₄, Finset.card_eq_three.2 ⟨_, _, _, h₁, h₂, h₃, rfl⟩⟩, by simp [Finset.subset_iff]⟩

variable (hT : T.faces.Finite) (hX : IsClosedPLSimplePolyhedron T.space)
  {region : Finset E → Regions T.space}
  (hreg : ∀ t ∈ T.faces, t.card = 3 →
    (region t).1 = regionAt T.space ((3 : ℝ)⁻¹ • ∑ y ∈ t, y))

include hT hX hreg

/-- Triangles across an edge that is not singular have one region. -/
theorem region_eq_of_regularEdge {v y a b : E} (h : IsRegularEdge T v y)
    (ha : T.IsOrderedFace ![v, y, a]) (hb : T.IsOrderedFace ![v, y, b]) :
    region {v, y, a} = region {v, y, b} := by
  have hS := isSpineComplex hT hX
  obtain ⟨e, he, hec, hd, h₁, h₂⟩ := beside_of_regularEdge hS h ha hb
  obtain ⟨⟨hta, hca⟩, hea⟩ := (mem_trianglesAt _).1 h₁
  obtain ⟨⟨htb, hcb⟩, heb⟩ := (mem_trianglesAt _).1 h₂
  obtain ⟨z, hz⟩ := openFace_nonempty (T.nonempty_of_mem_faces he)
  have hzd : z ∈ discPoints T.space := (discPoints_eq hT hX).superset
    ⟨openFace_subset_space he hz, notMem_singularSet_of_mem_edge hS he hec hd hz⟩
  refine Subtype.ext ((hreg _ hta hca).trans ?_)
  rw [← regionAt_eq_of_mem hT hX hta hca hzd
      (convexHull_mono (Finset.coe_subset.2 hea) (openFace_subset_convexHull e hz)),
    regionAt_eq_of_mem hT hX htb hcb hzd
      (convexHull_mono (Finset.coe_subset.2 heb) (openFace_subset_convexHull e hz)),
    ← hreg _ htb hcb]

/-- Triangles of one region are linked across edges that are not singular. -/
theorem linked_of_region_eq {s t : Finset E} (hs : s ∈ T.faces) (hs3 : s.card = 3)
    (ht : t ∈ T.faces) (ht3 : t.card = 3) (h : region s = region t) :
    Linked (isSpineComplex hT hX) s t := by
  have hS := isSpineComplex hT hX
  have hopen : ∀ u : Finset E, u.card = 3 → (3 : ℝ)⁻¹ • ∑ y ∈ u, y ∈ openFace u := fun u hu ↦
    ⟨fun _ ↦ (3 : ℝ)⁻¹, fun _ _ ↦ by norm_num, by simp [hu], by rw [Finset.smul_sum]⟩
  have hns := notMem_singularSet_of_mem_triangle hS ht ht3 (hopen t ht3)
  have hin : (3 : ℝ)⁻¹ • ∑ y ∈ t, y ∈ regionAt T.space ((3 : ℝ)⁻¹ • ∑ y ∈ s, y) := by
    rw [← hreg s hs hs3, h, hreg t ht ht3]
    exact mem_connectedComponentIn (centroid_mem_discPoints hT hX ht ht3)
  rw [regionAt, discPoints_eq hT hX, connectedComponentIn_diff_singularSet hS hs hs3
    ⟨openFace_subset_convexHull s (hopen s hs3),
      notMem_singularSet_of_mem_triangle hS hs hs3 (hopen s hs3)⟩] at hin
  obtain ⟨u, hu, hzu, -⟩ := mem_iUnion₂.1 hin
  obtain ⟨⟨huf, hu3⟩, hlink⟩ := mem_sheet.1 hu
  exact hlink.trans (linked_of_mem hS huf hu3 ht ht3 hzu
    (openFace_subset_convexHull t (hopen t ht3)) hns)

/-- Every region is that of a triangle. -/
theorem exists_triangle_of_region (Y : Regions T.space) :
    ∃ Δ : Triangle T, region Δ.1 = Y := by
  obtain ⟨D, x, hx, rfl⟩ := Y
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx.1
  obtain ⟨t, ht, hst, h3⟩ := (isSpineComplex hT hX).exists_triangle s hs
  exact ⟨⟨t, ht, h3⟩, Subtype.ext ((hreg t ht h3).trans
    (regionAt_eq_of_mem hT hX ht h3 hx (convexHull_mono (Finset.coe_subset.2 hst) hxs)).symm)⟩

end Canon.ShadowRow

end
