/-
The Euler characteristic of the cut-open surface of a region, read from the triangulation.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.CutSurface
import Canon.Lemmas.HandleCalculus.LineField.Proofs.PullBack
import Canon.Lemmas.Port.Manifold.EulerCharacteristic
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.RegionEuler.SheetCount
import Canon.Topology.PiecewiseLinear.Shadow.StateSum

/-!
# The Euler characteristic of a region

Any cut-open surface of a region is the region's sheet cut open, up to homeomorphism, so its
Euler characteristic is the number of triangles of the region less its edges off the singular
graph plus its vertices off it.

## Main results

* `HandleCalculus.LineField.eulerChar_surface_eq_ncard`
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines

namespace HandleCalculus.LineField

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} {hS : IsSpineComplex T} {t₀ : Finset E}

/-- The points of a sheet off the singular set. -/
abbrev sheetRegion (hS : IsSpineComplex T) (t₀ : Finset E) : Set E :=
  ⋃ u ∈ sheet hS t₀, convexHull ℝ (u : Set E) \ singularSet hS.finite

/-- The triangles of a sheet are those whose open faces are in its region. -/
theorem mem_sheet_iff_openFace_subset {t : Finset E} :
    t ∈ sheet hS t₀ ↔ t ∈ T.faces ∧ t.card = 3 ∧ openFace t ⊆ sheetRegion hS t₀ := by
  refine ⟨fun ht => ?_, fun ⟨htf, h3, hsub⟩ => ?_⟩
  · obtain ⟨⟨htf, h3⟩, -⟩ := mem_sheet.1 ht
    exact ⟨htf, h3, fun z hz => mem_biUnion ht
      ⟨openFace_subset_convexHull t hz, notMem_singularSet_of_mem_triangle hS htf h3 hz⟩⟩
  · obtain ⟨z, hz⟩ := openFace_nonempty (T.nonempty_of_mem_faces htf)
    obtain ⟨u, hu, hzu, hns⟩ := mem_iUnion₂.1 (hsub hz)
    obtain ⟨⟨huf, hu3⟩, -⟩ := mem_sheet.1 hu
    exact mem_sheet_of_linked hu
      (linked_of_mem hS huf hu3 htf h3 hzu (openFace_subset_convexHull t hz) hns) htf h3

/-- The edges of a sheet in two triangles are those whose open faces are in its region. -/
theorem mem_sheetEdges_iff_openFace_subset {e : Finset E} :
    e ∈ sheetEdges hS t₀ ↔ e ∈ T.faces ∧ e.card = 2 ∧ openFace e ⊆ sheetRegion hS t₀ := by
  rw [mem_sheetEdges]
  refine ⟨fun ⟨⟨t, ht, het⟩, hc, hd⟩ => ?_, fun ⟨hef, hc, hsub⟩ => ?_⟩
  · have hef := T.down_closed (mem_sheet.1 ht).1.1 het (Finset.card_pos.1 (by omega))
    exact ⟨hef, hc, fun z hz => mem_biUnion ht ⟨convexHull_mono (Finset.coe_subset.2 het)
      (openFace_subset_convexHull e hz), notMem_singularSet_of_mem_edge hS hef hc hd hz⟩⟩
  · obtain ⟨z, hz⟩ := openFace_nonempty (T.nonempty_of_mem_faces hef)
    obtain ⟨u, hu, hzu, hns⟩ := mem_iUnion₂.1 (hsub hz)
    refine ⟨⟨u, hu, face_subset_of_mem hef (mem_sheet.1 hu).1.1 hz hzu⟩, hc,
      (IsSpineComplex.card_trianglesAt hS.finite hS hef hc).resolve_right fun h3 => hns ?_⟩
    exact (mem_singularSet_openFace_iff hS.finite hef hz).2 ⟨e, hef, hc, h3, subset_rfl⟩

/-- The inner vertices of a sheet are its vertices in its region. -/
theorem mem_sheetInner_iff {v : E} :
    v ∈ sheetInner hS t₀ ↔ ({v} : Finset E) ∈ T.faces ∧ v ∈ sheetRegion hS t₀ := by
  rw [mem_sheetInner]
  refine ⟨fun ⟨⟨t, ht, hvt⟩, hns⟩ => ?_, fun ⟨hvf, hv⟩ => ?_⟩
  · exact ⟨T.down_closed (mem_sheet.1 ht).1.1 (Finset.singleton_subset_iff.2 hvt)
      (Finset.singleton_nonempty v), mem_biUnion ht ⟨subset_convexHull ℝ _ hvt, hns⟩⟩
  · obtain ⟨u, hu, hvu, hns⟩ := mem_iUnion₂.1 hv
    exact ⟨⟨u, hu, face_subset_of_mem hvf (mem_sheet.1 hu).1.1
      (show v ∈ openFace {v} by rw [openFace_singleton]; rfl) hvu (Finset.mem_singleton_self v)⟩,
      hns⟩

variable [FiniteDimensional ℝ E]

/-- **The Euler characteristic of a region**: any cut-open surface carrying a line field has
triangles less edges plus vertices of the region off the singular graph. -/
theorem eulerChar_surface_eq_ncard {W : SimplicialComplex ℝ E} {ω : W.Orientation 4}
    (hT : T.faces.Finite) (hX : IsClosedPLSimplePolyhedron T.space) (Y : Regions T.space)
    (L : RegionLineField ω T.space Y.1) :
    L.surface.eulerChar =
      ({t : Finset E | t ∈ T.faces ∧ t.card = 3 ∧ openFace t ⊆ Y.1}.ncard : ℤ)
        - {e : Finset E | e ∈ T.faces ∧ e.card = 2 ∧ openFace e ⊆ Y.1}.ncard
        + {v : E | ({v} : Finset E) ∈ T.faces ∧ v ∈ Y.1}.ncard := by
  classical
  obtain ⟨D, x, hx, rfl⟩ := Y
  have hS := isSpineComplex hT hX
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx.1
  obtain ⟨t₀, ht₀, hst, h3⟩ := hS.exists_triangle s hs
  have hxt : x ∈ convexHull ℝ (t₀ : Set E) := convexHull_mono (Finset.coe_subset.2 hst) hxs
  obtain ⟨φ, ψ, hφ, hψ, hinv, hm, hm', -, -⟩ :=
    (isCutSurface L).exists_map_over (isCutSurface_sheetSurface hT hX hx ht₀ h3 hxt)
      (connectedComponentIn_subset _ _)
  let e : L.surface.space ≃ₜ (sheetSurface hS t₀).space :=
    { toFun := fun y => ⟨φ y, hm y.2⟩
      invFun := fun y => ⟨ψ y, hm' y.2⟩
      left_inv := fun y => Subtype.ext (hinv.1 y.2)
      right_inv := fun y => Subtype.ext (hinv.2 y.2)
      continuous_toFun := hφ.domRestrict.subtype_mk _
      continuous_invFun := hψ.domRestrict.subtype_mk _ }
  have hreg : regionAt T.space x = sheetRegion hS t₀ := by
    show connectedComponentIn (discPoints T.space) x = _
    rw [discPoints_eq hT hX]
    exact connectedComponentIn_diff_singularSet hS ht₀ h3
      ⟨hxt, ((discPoints_eq hT hX).subset hx).2⟩
  dsimp only
  rw [eulerChar_eq_eulerCharacteristic_space _ L.surface_manifold.1,
    AlgebraicTopology.eulerCharacteristic_eq_of_homotopyEquiv e.toHomotopyEquiv,
    ← eulerChar_eq_eulerCharacteristic_space _ finite_sheetSurface,
    eulerChar_sheetSurface, hreg, ← ncard_coe_finset, ← ncard_coe_finset, ← ncard_coe_finset]
  simp only [← mem_sheet_iff_openFace_subset, ← mem_sheetEdges_iff_openFace_subset,
    ← mem_sheetInner_iff]
  rfl

end HandleCalculus.LineField

end
