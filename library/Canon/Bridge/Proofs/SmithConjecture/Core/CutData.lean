/-
An invariant surface, an invariant disc on one side of it and the band of the disc.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.Band
import Canon.Other.Proofs.Lemmas.Manifold.PL.CutAlongDisc

/-!
# The data of a cut

An invariant surface `S` has a band; the complement `W` of its open band holds an invariant disc
`D` with essential rim in the rim `t` of the band, which is the level zero of invariant values at
the vertices of a complex on `W` and meets the axis in one inner point. The complement of the open
band of the disc in `W` is the exterior of the cut, and what it exposes on the side `t` is the cut
surface.

## Main definitions

* `SmithConjecture.outerPart`, `bandRim`, `exterior`, `cutSurface`: the sets.
* `SmithConjecture.IsCutData`: the data.

## Main results

* `SmithConjecture.IsCutData.levelFlow_mem_rim_iff`: the flow across the disc keeps the rim.
* `SmithConjecture.IsCutData.mem_rim_of_mem_boundary`: the band of the disc meets the boundary in
  the rim.
* `SmithConjecture.IsCutData.apply_eq_iff_levelFlow_eq`: the axis in the band of the disc.
* `SmithConjecture.IsCutData.not_mem_band_of_apply_eq`: the axis in the rim misses that band.
-/

open Set Function Topology Geometry
open scoped Classical

noncomputable section

namespace SmithConjecture

open Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The space without the open band of width `r`. -/
def outerPart (K : SimplicialComplex ℝ E) (P : E → ℝ) (η r : ℝ) (S : Set E) : Set E :=
  K.space \ {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| < r}

/-- The level `t` of the band. -/
def bandRim (K : SimplicialComplex ℝ E) (P : E → ℝ) (η t : ℝ) (S : Set E) : Set E :=
  {x | x ∈ levelBand K P η S ∧ vertexMap K P x = t}

/-- The closed band of width `r`. -/
def closedBand (K : SimplicialComplex ℝ E) (P : E → ℝ) (η r : ℝ) (S : Set E) : Set E :=
  {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| ≤ r}

/-- An invariant surface `S` with a width `r` and a side `t`, and an invariant disc `j` there with
the complex `L₂` on the complement of the open band, the values `h` which cut it out and the width
`r₂` of its band. -/
structure IsCutData (K : SimplicialComplex ℝ E) (g : E ≃L[ℝ] E) (p : ℕ) (P : E → ℝ) (S : Set E)
    (η r t : ℝ) (K₂ L₂ : SimplicialComplex ℝ E) (h : E → ℝ) (j : (Fin 2 → ℝ) → E) (q : E)
    (η₂ r₂ : ℝ) : Prop where
  surface : IsInvariantSurface K g p P S
  isConnected : _root_.IsConnected S
  le_abs : ∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |P v|
  pos : 0 < r
  lt : r < η
  side : t = r ∨ t = -r
  periodic : IsPeriodicPolyhedron K₂ g p
  isSubdivision : IsSubdivision K₂ K
  subset : L₂.faces ⊆ K₂.faces
  space_eq : L₂.space = outerPart K P η r S
  image_mem : ∀ s ∈ L₂.faces, s.image g ∈ L₂.faces
  manifold : IsPLManifoldSet 3 L₂.space
  boundary_eq : plBoundary 3 (outerPart K P η r S) =
    {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| = r}
  map_eq : ∀ v, {v} ∈ L₂.faces → h (g v) = h v
  le_abs₂ : ∀ s ∈ L₂.faces, ∀ v ∈ s, η₂ ≤ |h v|
  disc : IsPLDiscIn L₂.space (bandRim K P η t S) j
  essential : IsEssential (bandRim K P η t S) (ContinuousMap.id _) (j '' plSphere 1)
  image_eq : g '' (j '' plBall 2) = j '' plBall 2
  exists_isOpen : ∃ U, IsOpen U ∧
    j '' plBall 2 = U ∩ {x | x ∈ L₂.space ∧ vertexMap L₂ h x = 0}
  inter_axis : j '' plBall 2 ∩ axis K.space g = {q}
  not_mem_rim : q ∉ j '' plSphere 1
  pos₂ : 0 < r₂
  lt₂ : r₂ < η₂
  exterior_manifold : IsPLManifoldSet 3 (outerPart L₂ h η₂ r₂ (j '' plBall 2))
  exterior_boundary : plBoundary 3 (outerPart L₂ h η₂ r₂ (j '' plBall 2)) =
    {x | x ∈ levelBand L₂ h η₂ (j '' plBall 2) ∧ |vertexMap L₂ h x| = r₂} ∪
      plBoundary 3 L₂.space \
        {x | x ∈ levelBand L₂ h η₂ (j '' plBall 2) ∧ |vertexMap L₂ h x| < r₂}
  exists_cells : ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ IsSubdivision L L₂ ∧
    (∀ s : ℝ, s = r₂ ∨ s = -r₂ → IsCellUnion L (bandRim L₂ h η₂ s (j '' plBall 2))) ∧
    IsCellUnion L (closedBand L₂ h η₂ r₂ (j '' plBall 2)) ∧
    IsCellUnion L (outerPart L₂ h η₂ r₂ (j '' plBall 2))

variable {K : SimplicialComplex ℝ E} {g : E ≃L[ℝ] E} {p : ℕ} {P : E → ℝ} {S : Set E} {η r t : ℝ}
  {K₂ L₂ : SimplicialComplex ℝ E} {h : E → ℝ} {j : (Fin 2 → ℝ) → E} {q : E} {η₂ r₂ : ℝ}

/-- The space exposed by the cut on the side of the disc. -/
def cutSurface (K : SimplicialComplex ℝ E) (P : E → ℝ) (S : Set E) (η t : ℝ)
    (L₂ : SimplicialComplex ℝ E) (h : E → ℝ) (j : (Fin 2 → ℝ) → E) (η₂ r₂ : ℝ) : Set E :=
  outerPart L₂ h η₂ r₂ (j '' plBall 2) ∩
    (bandRim K P η t S ∪ closedBand L₂ h η₂ r₂ (j '' plBall 2))

namespace IsCutData

variable (hC : IsCutData K g p P S η r t K₂ L₂ h j q η₂ r₂)
include hC

/-- The complexes are finite. -/
theorem finite₂ : L₂.faces.Finite := hC.periodic.finite.subset hC.subset

/-- The subdivided polyhedron has the space of the given one. -/
theorem space_subset : L₂.space ⊆ K.space := hC.space_eq ▸ sdiff_subset

/-- The points of the surface are in the level zero. -/
theorem mem_level {y : E} (hy : y ∈ S) : y ∈ K.space ∧ vertexMap K P y = 0 := by
  obtain ⟨U, -, hU⟩ := hC.surface.exists_isOpen
  exact (hU.subset hy).2

/-- The points of the disc are in the level zero. -/
theorem mem_level₂ {y : E} (hy : y ∈ j '' plBall 2) : y ∈ L₂.space ∧ vertexMap L₂ h y = 0 := by
  obtain ⟨U, -, hU⟩ := hC.exists_isOpen
  exact (hU.subset hy).2

/-- The absolute value of the side. -/
theorem abs_side : |t| = r := abs_rimLevel hC.pos hC.side

/-- The side is within the band. -/
theorem abs_side_lt : |t| < η := hC.abs_side ▸ hC.lt

/-- The width of the band of the surface is positive. -/
theorem eta_pos : 0 < η := hC.pos.trans hC.lt

/-- The width of the band of the disc is positive. -/
theorem eta₂_pos : 0 < η₂ := hC.pos₂.trans hC.lt₂

/-- The disc is compact. -/
theorem isCompact_disc : IsCompact (j '' plBall 2) :=
  (isCompact_plBall 2).image_of_continuousOn hC.disc.isPiecewiseAffineOn.1

/-- The disc is connected. -/
theorem isConnected_disc : _root_.IsConnected (j '' plBall 2) :=
  ((convex_plBall 2).isConnected ⟨0, by simp [plBall]⟩).image j hC.disc.isPiecewiseAffineOn.1

/-- The centre is in the disc and fixed. -/
theorem centre_spec : q ∈ j '' plBall 2 ∧ g q = q :=
  ⟨(hC.inter_axis.superset rfl).1, (hC.inter_axis.superset rfl).2.2⟩

/-- The rim of the band lies in the boundary of the complement. -/
theorem rim_subset_plBoundary : bandRim K P η t S ⊆ plBoundary 3 L₂.space := fun x hx ↦ by
  rw [hC.space_eq, hC.boundary_eq]
  exact ⟨hx.1, hx.2 ▸ hC.abs_side⟩

variable [FiniteDimensional ℝ E]

/-- The rim of the band is compact. -/
theorem isCompact_rim : IsCompact (bandRim K P η t S) :=
  isCompact_bandLevel hC.surface.polyhedron.finite hC.le_abs (fun _ hy ↦ hC.mem_level hy)
    hC.surface.isCompact hC.abs_side_lt

/-- The rim of the band is connected. -/
theorem isConnected_rim : _root_.IsConnected (bandRim K P η t S) :=
  isConnected_bandLevel hC.surface.polyhedron.finite hC.le_abs (fun _ hy ↦ hC.mem_level hy)
    hC.isConnected hC.abs_side_lt

/-- The rim of the band is open in the boundary of the complement. -/
theorem exists_isOpen_rim :
    ∃ U, IsOpen U ∧ bandRim K P η t S = U ∩ plBoundary 3 L₂.space := by
  have hb : plBoundary 3 (K.space \ {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| < r}) =
      {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| = r} ∪
        plBoundary 3 K.space \ {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| < r} := by
    rw [hC.surface.polyhedron.boundary_eq, empty_sdiff, union_empty]
    exact hC.boundary_eq
  rw [hC.space_eq]
  exact exists_isOpen_bandLevel hC.pos hC.side hb hC.surface.polyhedron.finite hC.le_abs
    (fun _ hy ↦ hC.mem_level hy) hC.surface.isCompact hC.lt hC.surface.polyhedron.boundary_eq

/-- The rim of the band is a union of cells of the complex on the complement. -/
theorem isCellUnion_rim : IsCellUnion L₂ (bandRim K P η t S) :=
  (isCellUnion_plBoundary hC.finite₂ hC.manifold).of_clopen hC.rim_subset_plBoundary
    hC.isCompact_rim.isClosed hC.exists_isOpen_rim

/-- The flow across the disc keeps the rim and its complement. -/
theorem levelFlow_mem_rim_iff {x : E} (hx : x ∈ levelBand L₂ h η₂ (j '' plBall 2)) {s : ℝ}
    (hs : |s| < η₂) : levelFlow L₂ h x s ∈ bandRim K P η t S ↔ x ∈ bandRim K P η t S := by
  obtain ⟨u, hu, hxu⟩ := exists_face_mem_openFace L₂ hx.1
  have hmem := (levelFlow_spec hC.le_abs₂ hx.1 hx.2.1 hs).1 u hu hxu
  exact ⟨fun hr ↦ hC.isCellUnion_rim.openFace_subset hu hmem hr hxu,
    fun hr ↦ hC.isCellUnion_rim.openFace_subset hu hxu hr hmem⟩

/-- The band of the disc meets the boundary of the complement in the rim of the band. -/
theorem mem_rim_of_mem_boundary {x : E} (hx : x ∈ levelBand L₂ h η₂ (j '' plBall 2))
    (hb : x ∈ plBoundary 3 L₂.space) : x ∈ bandRim K P η t S := by
  have h0 : |(0 : ℝ)| < η₂ := by simpa using hC.eta₂_pos
  refine (hC.levelFlow_mem_rim_iff hx h0).1 (hC.disc.rim_subset ?_)
  rw [← hC.disc.inter_plBoundary]
  obtain ⟨u, hu, hxu⟩ := exists_face_mem_openFace L₂ hx.1
  exact ⟨hx.2.2, (isCellUnion_plBoundary hC.finite₂ hC.manifold).openFace_subset hu hxu hb
    ((levelFlow_spec hC.le_abs₂ hx.1 hx.2.1 h0).1 u hu hxu)⟩

omit [FiniteDimensional ℝ E] in
/-- In the band of the disc the axis is what slides into the centre. -/
theorem apply_eq_iff_levelFlow_eq {x : E} (hx : x ∈ levelBand L₂ h η₂ (j '' plBall 2)) :
    g x = x ↔ levelFlow L₂ h x 0 = q := by
  have h0 : |(0 : ℝ)| < η₂ := by simpa using hC.eta₂_pos
  rw [← hC.periodic.apply_levelFlow_eq_iff hC.subset hC.le_abs₂ hx.1 hx.2.1 h0]
  refine ⟨fun e ↦ hC.inter_axis.subset ⟨hx.2.2, ?_, e⟩, fun e ↦ e ▸ hC.centre_spec.2⟩
  exact hC.space_subset (levelFlow_mem hC.le_abs₂ hx.1 hx.2.1 h0)

/-- Fixed points of the rim of the band are outside the band of the disc. -/
theorem not_mem_band_of_apply_eq {x : E} (hx : x ∈ bandRim K P η t S) (hgx : g x = x) :
    x ∉ levelBand L₂ h η₂ (j '' plBall 2) := fun hxb ↦ by
  have h0 : |(0 : ℝ)| < η₂ := by simpa using hC.eta₂_pos
  have he := (hC.apply_eq_iff_levelFlow_eq hxb).1 hgx
  refine hC.not_mem_rim (hC.disc.inter_plBoundary ▸ ⟨hC.centre_spec.1, ?_⟩)
  exact hC.rim_subset_plBoundary (he ▸ (hC.levelFlow_mem_rim_iff hxb h0).2 hx)

omit [FiniteDimensional ℝ E] in
/-- The band of the disc and the values on it are invariant. -/
theorem mapsTo_band {x : E} (hx : x ∈ levelBand L₂ h η₂ (j '' plBall 2)) :
    g x ∈ levelBand L₂ h η₂ (j '' plBall 2) ∧ vertexMap L₂ h (g x) = vertexMap L₂ h x := by
  refine mapsTo_levelBand hC.image_mem hC.map_eq (mapsTo_iff_image_subset.2 hC.image_eq.subset)
    (fun y hy ↦ ?_) hx
  obtain ⟨u, hu, hyu⟩ := exists_face_mem_openFace L₂ hy
  exact openFace_subset_space (hC.image_mem u hu) (apply_mem_openFace hyu)

omit [FiniteDimensional ℝ E] in
/-- The band of the surface and the values on it are invariant. -/
theorem mapsTo_band₀ {x : E} (hx : x ∈ levelBand K P η S) :
    g x ∈ levelBand K P η S ∧ vertexMap K P (g x) = vertexMap K P x :=
  mapsTo_levelBand hC.surface.polyhedron.image_mem hC.surface.map_eq
    (mapsTo_iff_image_subset.2 hC.surface.image_eq.subset) hC.surface.polyhedron.mapsTo hx

end IsCutData

end SmithConjecture
