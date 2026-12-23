import Canon.Bridge.Proofs.PiecewiseLinear.Ends.NormalSides
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.TetrahedronSide

/-!
# The inner part of one tetrahedron

With one crossing on each segment and a disc of level over each triangle of the base, the part of
the inner side in each tetrahedron from the vertex is a ball, bounded by the level and by the inner
parts of the three triangles from the vertex.

* `Canon.Ends.IsSignedSubdivision.isPLCell_innerTetrahedron`: the ball.
-/

noncomputable section

open Set Geometry

namespace Canon.Ends

open TriangleSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [LinearOrder E] {K₀ K : SimplicialComplex ℝ E} {v : E} {P : E → ℝ} {pos : Prop}
  {t : Finset E}

/-- The inner part of a tetrahedron from the vertex is a ball. -/
theorem IsSignedSubdivision.isPLCell_innerTetrahedron (hK₀ : IsConeOnSurface K₀ v)
    (h : IsSignedSubdivision K₀ K v P pos) (hpos : pos)
    (ht : t ∈ baseTriangles K₀ v hK₀.finite) (hD : IsDisc (pieceSurface h.finite P v t)) :
    IsPLCell 2 (nonposSet K P ∩ convexHull ℝ ((insert v t : Finset E) : Set E))
      ((levelSet K P ∩ convexHull ℝ ((insert v t : Finset E) : Set E)) ∪
        (nonposSet K P ∩ sideUnion v t)) := by
  obtain ⟨hs, hsc, hvt, htc⟩ := hK₀.tetrahedron ht
  obtain ⟨Kt, hKt, hspace, hmem, -, -⟩ := h.exists_pieceComplex hK₀ ht
  obtain ⟨hbd, -, -⟩ := plBoundary_convexHull (K₀.indep hs) hsc
  obtain ⟨hA, hB⟩ := h.isPLCell_boundaryParts hK₀ hpos ht hD
  set H := convexHull ℝ ((insert v t : Finset E) : Set E)
  have hbd' : plBoundary 3 H = convexHull ℝ (t : Set E) ∪ sideUnion v t := by
    rw [hbd, Finset.set_biUnion_insert, Finset.erase_insert hvt]
    congr 1
    refine iUnion₂_congr fun j hj ↦ ?_
    rw [Finset.erase_insert_of_ne fun h' : v = j ↦ hvt (h' ▸ hj)]
  have hbase : ∀ y ∈ convexHull ℝ (t : Set E), 0 < vertexMap K P y := fun y hy ↦
    h.vertexMap_pos_of_mem hpos (K₀.down_closed hs (Finset.subset_insert v t)
      (Finset.card_pos.1 (by rw [htc]; norm_num))) hvt hy
  have hin : ∀ r : ℝ → Prop, {y | y ∈ Kt.space ∧ r (vertexMap Kt P y)} =
      {y | y ∈ K.space ∧ r (vertexMap K P y)} ∩ H := fun r ↦ by
    have hKK : ∀ y ∈ H, y ∈ K.space ∧ vertexMap Kt P y = vertexMap K P y := fun y hy ↦
      ⟨h.subdivision.space_eq ▸ K₀.convexHull_subset_space hs hy,
        vertexMap_eq_of_subset (fun d hd ↦ ((hmem d).1 hd).1) (hspace ▸ hy)⟩
    ext y
    simp only [hspace, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hy ↦ ⟨⟨(hKK y hy.1).1, (hKK y hy.1).2 ▸ hy.2⟩, hy.1⟩,
      fun hy ↦ ⟨hy.2, (hKK y hy.2).2.symm ▸ hy.1.2⟩⟩
  have hnonpos : nonposSet Kt P = nonposSet K P ∩ H := hin (· ≤ 0)
  have hlevel : levelSet Kt P = levelSet K P ∩ H := hin (· = 0)
  have hnonneg : nonnegSet Kt P = nonnegSet K P ∩ H := hin (0 ≤ ·)
  have hsub : sideUnion v t ⊆ H := sideUnion_subset v t
  have hneg : nonposSet Kt P ∩ plBoundary 3 H = nonposSet K P ∩ sideUnion v t := by
    rw [hnonpos, hbd']
    refine Subset.antisymm ?_ fun y hy ↦ ⟨⟨hy.1, hsub hy.2⟩, .inr hy.2⟩
    rintro y ⟨⟨hy, -⟩, hyt | hys⟩
    · exact absurd hy.2 (not_le.2 (hbase y hyt))
    · exact ⟨hy, hys⟩
  have key := isPLCell_nonposSet_tetrahedron (R := levelSet K P ∩ sideUnion v t) hKt (K₀.indep hs)
    hsc hspace (fun d hd ↦ h.ne_zero d ((hmem d).1 hd).1)
    (by rw [hlevel]; exact h.isPLCell_pieceLevel hK₀ ht hD)
    (by
      rintro y ⟨hy, hyb⟩
      rw [hlevel] at hy
      rw [hspace, hbd'] at hyb
      exact ⟨hy.1, hyb.resolve_left fun hyt ↦ (hbase y hyt).ne' hy.1.2⟩)
    (by rw [hspace, hneg]; exact hA)
    (by
      rw [hspace, hnonneg, inter_assoc, inter_eq_self_of_subset_right
        (show plBoundary 3 H ⊆ H from fun _ hy ↦ hy.1)]
      exact hB)
  rwa [hspace, hneg, hnonpos, hlevel] at key

end Canon.Ends
