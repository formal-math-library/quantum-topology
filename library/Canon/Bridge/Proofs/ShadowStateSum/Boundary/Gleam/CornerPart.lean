/-
The part of a region near one of its corners.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.CornerPlane

/-!
# The part near a corner

The points of a region cut open whose coordinate at a corner is at least `η > 0` form a compact
part of the chart of the corner, star-shaped about the corner in the plane.  It contains the small
triangles at the corner once `η` is small.

## Main definitions

* `Canon.ShadowRow.cornerPart`: the part.

## Main results

* `Canon.ShadowRow.IsSetting.starConvex_cornerMap_image`: it is star-shaped in the plane.
* `Canon.ShadowRow.IsSetting.cornerMap_lineMap`: segments in a copy go to segments.
-/

open Set Metric Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Topology
open HandleCalculus HandleCalculus.LineField

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {oW : W.Orientation 4} {X : Set E}
  {T K : SimplicialComplex ℝ E} {g : E → (Fin 4 → ℝ) → E}
  {κ : Fin 3} {A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ} {v : E} {t₀ t₁ t : Finset E}
  {hS : IsSpineComplex (restrict K X)} {i₀ : Fin (sheetCorners hS t₀).card} {η : ℝ}
  {y : SheetSpace hS t₀}

/-- The points whose `i`-th coordinate is at least `η`. -/
def cornerPart (hS : IsSpineComplex (restrict K X)) (t₀ : Finset E)
    (i : Fin (sheetCorners hS t₀).card) (η : ℝ) : Set (SheetSpace hS t₀) :=
  (sheetSurface hS t₀).space ∩ {y | η ≤ y i}

/-- It is compact. -/
theorem isCompact_cornerPart : IsCompact (cornerPart hS t₀ i₀ η) :=
  (finite_sheetSurface.isCompact_biUnion fun s _ =>
    s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).inter_right
      (isClosed_le continuous_const (continuous_apply i₀))

/-- Where the coordinate is positive, one is in the star of the corner. -/
theorem mem_starOpen_of_pos (hy : 0 < y i₀) :
    y ∈ starOpen (sheetSurface hS t₀) (Pi.single i₀ 1) := fun hm => by
  obtain ⟨s, ⟨hs, hi⟩, hys⟩ := mem_iUnion₂.1 hm
  exact hy.ne' (apply_eq_zero_of_mem_hull hs hi hys)

variable (ht₁ : t₁ ∈ sheet hS t₀) (hv : v ∈ t₁)
  (hi₀ : cornerLift hS t₀ t₁ v = Pi.single i₀ 1) (hη : 0 < η)

include ht₁ hv hi₀ hη

omit ht₁ hv in
/-- The part lies in the chart of the corner. -/
theorem cornerPart_subset_star : cornerPart hS t₀ i₀ η ⊆
    (sheetSurface hS t₀).space ∩ starOpen (sheetSurface hS t₀) (cornerLift hS t₀ t₁ v) :=
  fun _ hy => ⟨hy.1, hi₀ ▸ mem_starOpen_of_pos (hη.trans_le hy.2)⟩

/-- It consists of points of the triangles at the corner. -/
theorem exists_cornerTriangle (hy : y ∈ cornerPart hS t₀ i₀ η) :
    ∃ t ∈ cornerTriangles hS t₀ t₁ v,
      y ∈ convexHull ℝ ((t.image (cornerLift hS t₀ t) : Finset (SheetSpace hS t₀)) : Set _) := by
  obtain ⟨t, ht, u, hu, -, hvt, harc, -, hyu, -, -⟩ :=
    exists_of_mem_starOpen ht₁ hv (cornerPart_subset_star hi₀ hη hy).2 hy.1
  obtain ⟨⟨htf, ht3⟩, -⟩ := mem_sheet.1 ht
  exact ⟨t, mem_cornerTriangles.2 ⟨ht, hvt, ((cornerLift_eq_iff ht₁ hv ht hvt).2
    ((corner_eq_iff htf ht3 hvt).2 harc)).symm⟩,
    convexHull_mono (Finset.coe_subset.2 (Finset.image_subset_image hu))
      (openFace_subset_convexHull _ hyu)⟩

omit ht₁ hv hi₀ hη in
/-- The corner of a triangle at it. -/
theorem cornerLift_mem_hull (ht : t ∈ cornerTriangles hS t₀ t₁ v) :
    cornerLift hS t₀ t₁ v ∈
      convexHull ℝ ((t.image (cornerLift hS t₀ t) : Finset (SheetSpace hS t₀)) : Set _) := by
  obtain ⟨-, hvt, he⟩ := mem_cornerTriangles.1 ht
  exact subset_convexHull ℝ _ (Finset.mem_coe.2 (he ▸ Finset.mem_image_of_mem _ hvt))

omit ht₁ hv hi₀ hη in
/-- The copy of a triangle is in the surface. -/
theorem hull_subset_space (ht : t ∈ cornerTriangles hS t₀ t₁ v) :
    convexHull ℝ ((t.image (cornerLift hS t₀ t) : Finset (SheetSpace hS t₀)) : Set _) ⊆
      (sheetSurface hS t₀).space := fun _ hy => by
  obtain ⟨hts, hvt, -⟩ := mem_cornerTriangles.1 ht
  exact mem_space_iff.2 ⟨_, mem_sheetSurface.2 ⟨t, hts, t, subset_rfl, ⟨v, hvt⟩, rfl⟩, hy⟩

omit ht₁ hv hi₀ hη in
/-- Within a copy the part is convex. -/
theorem segment_subset_cornerPart (ht : t ∈ cornerTriangles hS t₀ t₁ v) {z : SheetSpace hS t₀}
    (hy : y ∈ convexHull ℝ ((t.image (cornerLift hS t₀ t) : Finset (SheetSpace hS t₀)) : Set _))
    (hz : z ∈ convexHull ℝ ((t.image (cornerLift hS t₀ t) : Finset (SheetSpace hS t₀)) : Set _))
    (hyη : η ≤ y i₀) (hzη : η ≤ z i₀) : segment ℝ y z ⊆ cornerPart hS t₀ i₀ η := fun w hw =>
  ⟨hull_subset_space ht ((convex_convexHull ℝ _).segment_subset hy hz hw),
    (((convex_Ici η).linear_preimage (LinearMap.proj i₀ : SheetSpace hS t₀ →ₗ[ℝ] ℝ)).segment_subset
      hyη hzη hw : w ∈ (LinearMap.proj i₀ : SheetSpace hS t₀ →ₗ[ℝ] ℝ) ⁻¹' Ici η)⟩

variable [FiniteDimensional ℝ E]

omit ht₁ hv hi₀ hη in
/-- **Segments in a copy go to segments.** -/
theorem IsSetting.cornerMap_lineMap (h : IsSetting oW X T K g)
    (ht : t ∈ cornerTriangles hS t₀ t₁ v) {z : SheetSpace hS t₀}
    (hy : y ∈ convexHull ℝ ((t.image (cornerLift hS t₀ t) : Finset (SheetSpace hS t₀)) : Set _))
    (hz : z ∈ convexHull ℝ ((t.image (cornerLift hS t₀ t) : Finset (SheetSpace hS t₀)) : Set _))
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    cornerMap hS t₀ A (g v) (AffineMap.lineMap y z θ) =
      AffineMap.lineMap (cornerMap hS t₀ A (g v) y) (cornerMap hS t₀ A (g v) z) θ := by
  obtain ⟨ψ, hψ⟩ := h.exists_affine_cornerMap (A := A) ht
  rw [hψ ((convex_convexHull ℝ _).lineMap_mem hy hz hθ), hψ hy, hψ hz, AffineMap.apply_lineMap]

variable (h : IsSetting oW X T K g) (hA : IsSheetFrame X (g v) κ A)

include h hA

omit [FiniteDimensional ℝ E] in
/-- In the chart it is the coordinate of the chart. -/
theorem IsSetting.eqOn_cornerMap :
    EqOn (cornerMap hS t₀ A (g v)) (sheetParam (frameCube (g v) A) (sheetProj hS t₀))
      (cornerPart hS t₀ i₀ η) := fun _ hy =>
  (h.sheetParam_frameCube hA ht₁ hv (cornerPart_subset_star hi₀ hη hy)).symm

omit hA in
/-- **The part is star-shaped about the corner in the plane.** -/
theorem IsSetting.starConvex_cornerMap_image (hη1 : η ≤ 1) :
    cornerMap hS t₀ A (g v) (cornerLift hS t₀ t₁ v) ∈
        cornerMap hS t₀ A (g v) '' cornerPart hS t₀ i₀ η ∧
      StarConvex ℝ (cornerMap hS t₀ A (g v) (cornerLift hS t₀ t₁ v))
        (cornerMap hS t₀ A (g v) '' cornerPart hS t₀ i₀ η) := by
  have hη' : η ≤ cornerLift hS t₀ t₁ v i₀ := by rw [hi₀]; simpa using hη1
  refine ⟨mem_image_of_mem _ ⟨?_, hη'⟩, ?_⟩
  · exact mem_space_iff.2 ⟨_, mem_sheetSurface.2
      ⟨t₁, ht₁, {v}, Finset.singleton_subset_iff.2 hv, Finset.singleton_nonempty v, rfl⟩,
      subset_convexHull ℝ _ (by simp)⟩
  · rintro _ ⟨y, hy, rfl⟩ a b ha hb hab
    obtain ⟨t, ht, hyt⟩ := exists_cornerTriangle ht₁ hv hi₀ hη hy
    refine ⟨AffineMap.lineMap (cornerLift hS t₀ t₁ v) y b, segment_subset_cornerPart ht
      (cornerLift_mem_hull ht) hyt hη' hy.2 ?_, ?_⟩
    · rw [segment_eq_image_lineMap]
      exact mem_image_of_mem _ ⟨hb, by linarith⟩
    · rw [h.cornerMap_lineMap ht (cornerLift_mem_hull ht) hyt ⟨hb, by linarith⟩,
        AffineMap.lineMap_apply_module, show 1 - b = a by linarith]

end Canon.ShadowRow

end
