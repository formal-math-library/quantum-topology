/-
Round discs in the charts of a surface with boundary.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.DefectTQFT.FRS.Net.Polar
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Round discs in a surface

A disc of a surface is a round closed disc of a chart, either centred on the boundary line (a half
disc) or off it.

## Main definitions

* `DefectTQFT.Net.Disc X`: discs, with `carrier`, `openPart`, `rim` and `shrink`.
-/

open Set Metric Topology
open scoped Manifold ContDiff

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The closed half plane in which charts take their values. -/
def upper : Set Plane := {z | 0 ≤ z 0}

/-- The half plane is the range of the model. -/
theorem range_model : range (𝓡∂ 2) = upper := range_modelWithCornersEuclideanHalfSpace 2

/-- The half plane is closed. -/
theorem isClosed_upper : IsClosed upper := isClosed_le continuous_const (by fun_prop)

omit [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- Values of extended charts lie in the half plane. -/
theorem extend_target_subset (φ : OpenPartialHomeomorph X (EuclideanHalfSpace 2)) :
    (φ.extend (𝓡∂ 2)).target ⊆ upper := by
  rw [φ.extend_target, ← range_model]
  exact inter_subset_right

/-- A point of a chart is on the boundary exactly when its first coordinate vanishes. -/
theorem isBoundaryPoint_iff_zero (φ : OpenPartialHomeomorph X (EuclideanHalfSpace 2)) {x : X}
    (hx : x ∈ φ.source) :
    (𝓡∂ 2).IsBoundaryPoint x ↔ φ.extend (𝓡∂ 2) x 0 = 0 := by
  rw [Brouwer.isBoundaryPoint_iff_of_mem_source (𝓡∂ 2) φ hx,
    frontier_range_modelWithCornersEuclideanHalfSpace]
  exact eq_comm

variable (X) in
/-- A round closed disc of a chart, centred on the boundary line or disjoint from it. -/
structure Disc where
  /-- The chart. -/
  chart : OpenPartialHomeomorph X (EuclideanHalfSpace 2)
  chart_mem : chart ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X
  /-- The centre, in coordinates. -/
  centre : Plane
  centre_mem : 0 ≤ centre 0
  /-- The radius. -/
  radius : ℝ
  radius_pos : 0 < radius
  subset_target : closedBall centre radius ∩ upper ⊆ (chart.extend (𝓡∂ 2)).target
  centred : centre 0 = 0 ∨ radius < centre 0

namespace Disc

variable (D : Disc X)

/-- The coordinates of the disc. -/
def coord : PartialEquiv X Plane := D.chart.extend (𝓡∂ 2)

/-- The closed disc. -/
def carrier : Set X := D.chart.source ∩ D.coord ⁻¹' closedBall D.centre D.radius

/-- The open disc. -/
def openPart : Set X := D.chart.source ∩ D.coord ⁻¹' ball D.centre D.radius

/-- The circle of the disc, without the part of the boundary line. -/
def rim : Set X := D.chart.source ∩ D.coord ⁻¹' sphere D.centre D.radius

/-- The centre, as a point of the surface. -/
def centrePt : X := D.coord.symm D.centre

/-- The coordinates are defined on the source of the chart. -/
theorem coord_source : D.coord.source = D.chart.source := D.chart.extend_source

/-- Coordinates lie in the half plane. -/
theorem coord_nonneg {x : X} (hx : x ∈ D.chart.source) : D.coord x ∈ upper :=
  extend_target_subset D.chart (D.coord.map_source (by rwa [D.coord_source]))

/-- A point of the plane in the disc and the half plane is the coordinate of a point. -/
theorem mem_target {z : Plane} (hz : z ∈ closedBall D.centre D.radius) (h : z ∈ upper) :
    z ∈ D.coord.target :=
  D.subset_target ⟨hz, h⟩

/-- The centre is a coordinate. -/
theorem centre_mem_target : D.centre ∈ D.coord.target :=
  D.mem_target (mem_closedBall_self D.radius_pos.le) D.centre_mem

/-- The coordinates of the centre. -/
theorem coord_centrePt : D.coord D.centrePt = D.centre := D.coord.right_inv D.centre_mem_target

/-- The centre lies in the chart. -/
theorem centrePt_mem_source : D.centrePt ∈ D.chart.source := by
  rw [← D.coord_source]
  exact D.coord.map_target D.centre_mem_target

/-- The centre lies in the open disc. -/
theorem centrePt_mem_openPart : D.centrePt ∈ D.openPart :=
  ⟨D.centrePt_mem_source, by simp [coord_centrePt, D.radius_pos]⟩

/-- The open disc lies in the closed one. -/
theorem openPart_subset_carrier : D.openPart ⊆ D.carrier :=
  inter_subset_inter_right _ (preimage_mono ball_subset_closedBall)

/-- The circle lies in the closed disc. -/
theorem rim_subset_carrier : D.rim ⊆ D.carrier :=
  inter_subset_inter_right _ (preimage_mono sphere_subset_closedBall)

/-- The closed disc is the open one with the circle. -/
theorem openPart_union_rim : D.openPart ∪ D.rim = D.carrier := by
  rw [openPart, rim, carrier, ← inter_union_distrib_left, ← preimage_union,
    ball_union_sphere]

/-- The open disc is open. -/
theorem isOpen_openPart : IsOpen D.openPart := by
  rw [openPart, ← D.chart.extend_source (I := 𝓡∂ 2)]
  exact D.chart.continuousOn_extend.isOpen_inter_preimage
    D.chart.isOpen_extend_source isOpen_ball

/-- The image of the closed disc. -/
theorem coord_image_carrier :
    D.coord '' D.carrier = closedBall D.centre D.radius ∩ upper := by
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx.2, D.coord_nonneg hx.1⟩
  · refine ⟨D.coord.symm z, ⟨?_, ?_⟩, D.coord.right_inv (D.subset_target hz)⟩
    · rw [← D.coord_source]
      exact D.coord.map_target (D.subset_target hz)
    · rw [mem_preimage, D.coord.right_inv (D.subset_target hz)]
      exact hz.1

/-- The disc is the image of its coordinates. -/
theorem carrier_eq_image :
    D.carrier = D.coord.symm '' (closedBall D.centre D.radius ∩ upper) := by
  rw [← D.coord_image_carrier, image_image]
  refine ((image_congr fun x hx => ?_).trans (image_id' D.carrier)).symm
  exact D.coord.left_inv (by rw [D.coord_source]; exact hx.1)

/-- The inverse coordinates are continuous on the disc. -/
theorem continuousOn_coord_symm :
    ContinuousOn D.coord.symm (closedBall D.centre D.radius ∩ upper) :=
  D.chart.continuousOn_extend_symm.mono D.subset_target

/-- The coordinates are continuous on the disc. -/
theorem continuousOn_coord : ContinuousOn D.coord D.carrier :=
  D.chart.continuousOn_extend.mono fun _ hx => by
    rw [D.chart.extend_source]; exact hx.1

/-- The closed disc is compact. -/
theorem isCompact_carrier : IsCompact D.carrier := by
  rw [D.carrier_eq_image]
  exact ((isCompact_closedBall _ _).inter_right isClosed_upper).image_of_continuousOn
    D.continuousOn_coord_symm

/-- The closed disc is closed in a Hausdorff surface. -/
theorem isClosed_carrier [T2Space X] : IsClosed D.carrier := D.isCompact_carrier.isClosed

/-- The circle is closed in a Hausdorff surface. -/
theorem isClosed_rim [T2Space X] : IsClosed D.rim := by
  have : D.rim = D.carrier \ D.openPart := by
    ext x
    simp only [rim, carrier, openPart, Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_sphere,
      mem_closedBall, mem_ball, not_and, not_lt]
    exact ⟨fun h => ⟨⟨h.1, h.2.le⟩, fun _ => h.2.ge⟩,
      fun h => ⟨h.1.1, le_antisymm h.1.2 (h.2 h.1.1)⟩⟩
  rw [this]
  exact D.isClosed_carrier.sdiff D.isOpen_openPart

/-- The closure of the open disc lies in the closed one. -/
theorem closure_openPart_subset [T2Space X] : closure D.openPart ⊆ D.carrier :=
  closure_minimal D.openPart_subset_carrier D.isClosed_carrier

/-- In a disc off the boundary line there are no boundary points. -/
theorem not_isBoundaryPoint (h : D.radius < D.centre 0) {x : X} (hx : x ∈ D.carrier) :
    ¬(𝓡∂ 2).IsBoundaryPoint x := by
  rw [isBoundaryPoint_iff_zero D.chart hx.1]
  intro h0
  have hd : |D.coord x 0 - D.centre 0| ≤ dist (D.coord x) D.centre := by
    rw [← Real.dist_eq]
    exact PiLp.dist_apply_le (p := 2) (D.coord x) D.centre 0
  have h0' : D.coord x 0 = 0 := h0
  rw [h0', zero_sub, abs_neg] at hd
  have := mem_closedBall.1 hx.2
  linarith [le_abs_self (D.centre 0)]

/-- The concentric disc of a smaller radius. -/
def shrink (r : ℝ) (hr : 0 < r) (hle : r ≤ D.radius) : Disc X where
  chart := D.chart
  chart_mem := D.chart_mem
  centre := D.centre
  centre_mem := D.centre_mem
  radius := r
  radius_pos := hr
  subset_target := (inter_subset_inter_left _ (closedBall_subset_closedBall hle)).trans
    D.subset_target
  centred := D.centred.imp id hle.trans_lt

/-- A smaller disc lies in the larger one. -/
theorem carrier_shrink_subset {r : ℝ} (hr : 0 < r) (hle : r ≤ D.radius) :
    (D.shrink r hr hle).carrier ⊆ D.carrier :=
  inter_subset_inter_right _ (preimage_mono (closedBall_subset_closedBall hle))

/-- A small disc lies in any neighbourhood of the centre. -/
theorem exists_shrink_subset {U : Set X} (hU : U ∈ 𝓝 D.centrePt) :
    ∃ r₀, 0 < r₀ ∧ r₀ ≤ D.radius ∧
      ∀ r (hr : 0 < r) (hle : r ≤ D.radius), r ≤ r₀ → (D.shrink r hr hle).carrier ⊆ U := by
  have hc : ContinuousWithinAt D.coord.symm (closedBall D.centre D.radius ∩ upper) D.centre :=
    D.continuousOn_coord_symm _ ⟨mem_closedBall_self D.radius_pos.le, D.centre_mem⟩
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hc hU)
  refine ⟨min (ε / 2) D.radius, by have := D.radius_pos; positivity, min_le_right _ _,
    fun r hr hle hr₀ => ?_⟩
  rw [carrier_eq_image]
  rintro _ ⟨z, hz, rfl⟩
  refine hsub ⟨?_, ⟨closedBall_subset_closedBall hle hz.1, hz.2⟩⟩
  have := mem_closedBall.1 hz.1
  have : r ≤ ε / 2 := hr₀.trans (min_le_left _ _)
  simp only [mem_ball]
  change dist z D.centre < ε
  have h' : dist z D.centre ≤ r := mem_closedBall.1 hz.1
  linarith

/-- Every point of a chart is the centre of a disc in it. -/
theorem exists_centred {φ : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X) {x : X} (hx : x ∈ φ.source) :
    ∃ D : Disc X, D.chart = φ ∧ D.centre = φ.extend (𝓡∂ 2) x ∧ D.centrePt = x := by
  set c := φ.extend (𝓡∂ 2) x with hc
  have hct : c ∈ (φ.extend (𝓡∂ 2)).target := (φ.extend (𝓡∂ 2)).map_source (by
    rwa [φ.extend_source])
  have hc0 : 0 ≤ c 0 := extend_target_subset φ hct
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 (φ.open_target.preimage (𝓡∂ 2).continuous_symm) c
    (by rw [φ.extend_target] at hct; exact hct.1)
  set R := if c 0 = 0 then ε / 2 else min (ε / 2) (c 0 / 2) with hR
  have hR0 : 0 < R := by
    rw [hR]
    split_ifs with h
    · positivity
    · have : 0 < c 0 := lt_of_le_of_ne hc0 (Ne.symm h)
      positivity
  have hRε : R < ε := by
    rw [hR]
    split_ifs
    · linarith
    · exact (min_le_left _ _).trans_lt (by linarith)
  refine ⟨⟨φ, hφ, c, hc0, R, hR0, ?_, ?_⟩, rfl, rfl, ?_⟩
  · rintro z ⟨hz, hzu⟩
    rw [φ.extend_target, range_model]
    exact ⟨hεs (closedBall_subset_ball hRε hz), hzu⟩
  · rw [hR]
    split_ifs with h
    · exact Or.inl h
    · exact Or.inr ((min_le_right _ _).trans_lt (by
        have : 0 < c 0 := lt_of_le_of_ne hc0 (Ne.symm h)
        linarith))
  · exact φ.extend_left_inv hx

/-- The centre of a disc centred on the line is a boundary point, of any other disc an interior
point. -/
theorem isBoundaryPoint_centrePt_iff :
    (𝓡∂ 2).IsBoundaryPoint D.centrePt ↔ D.centre 0 = 0 := by
  rw [isBoundaryPoint_iff_zero D.chart D.centrePt_mem_source]
  exact Iff.of_eq (congrArg (fun v : Plane => v 0 = 0) D.coord_centrePt)

end Disc

end

end DefectTQFT.Net
