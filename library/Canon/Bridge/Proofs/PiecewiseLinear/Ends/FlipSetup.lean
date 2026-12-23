import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Complex
import Canon.Other.Proofs.Lemmas.Manifold.PL.CellUnion
import Canon.Other.Proofs.Lemmas.Manifold.PL.Superlevel
import Canon.Other.Proofs.Lemmas.Manifold.PL.ThreeManifoldComplex

/-!
# The sides of the level of a signed subdivision

The vertex and the base of the cone are off the level of a signed subdivision, and each side of
the level is the space of a finite complex in whose boundary the level lies.

* `Canon.Ends.IsSignedSubdivision.notMem_levelSet`: the level avoids the vertex and the base.
* `Canon.Ends.IsSignedSubdivision.exists_complex`: the sides as complexes.
-/

noncomputable section

open Set Geometry

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K₀ K : SimplicialComplex ℝ E} {v x : E} {P : E → ℝ} {pos : Prop}

/-- The base is a union of cells of the cone. -/
theorem isCellUnion_baseSet : IsCellUnion K₀ (baseSet K₀ v) := by
  refine ⟨iUnion₂_subset fun s hs ↦ K₀.convexHull_subset_space hs.1, ?_⟩
  rintro s hs ⟨y, hys, hy⟩
  obtain ⟨t, ⟨ht, hvt⟩, hyt⟩ := mem_iUnion₂.1 hy
  have hst : s ⊆ t := face_subset_of_mem hs ht hys hyt
  exact fun z hz ↦ mem_biUnion (show t ∈ {s ∈ K₀.faces | v ∉ s} from ⟨ht, hvt⟩)
    (convexHull_mono (Finset.coe_subset.2 hst) hz)

variable [DecidableEq E]

variable (h : IsSignedSubdivision K₀ K v P pos)
include h

omit [DecidableEq E] in
/-- The level avoids the vertex and the base. -/
theorem IsSignedSubdivision.notMem_levelSet (hv : ({v} : Finset E) ∈ K₀.faces) :
    v ∉ levelSet K P ∧ ∀ y ∈ baseSet K₀ v, y ∉ levelSet K P := by
  constructor
  · rintro ⟨-, h0⟩
    have hvf := singleton_mem_of_isSubdivision h.subdivision hv
    rw [vertexMap_vertex hvf (Finset.mem_singleton_self v)] at h0
    exact h.vertex_neg.ne h0
  · rintro y hy ⟨hyK, h0⟩
    obtain ⟨s, hs, hys⟩ := exists_face_mem_openFace K hyK
    have hsub := (isCellUnion_baseSet.of_isSubdivision h.subdivision).convexHull_subset s hs
      ⟨y, hys, hy⟩
    obtain ⟨hnn, -, h1, -⟩ := bary_spec hs (openFace_subset_convexHull s hys)
    rw [vertexMap_eq_sum hs (openFace_subset_convexHull s hys)] at h0
    have hpos : ∀ w ∈ s, 0 < bary K w y := fun w hw ↦ (bary_pos_iff hs hys w).2 hw
    have hne := K.nonempty_of_mem_faces hs
    by_cases hp : pos
    · refine (Finset.sum_pos (fun w hw ↦ ?_) hne).ne' h0
      exact smul_pos (hpos w hw) ((h.base_sign s hs w hw
        (hsub (subset_convexHull ℝ _ hw))).2 hp)
    · refine (Finset.sum_neg (fun w hw ↦ ?_) hne).ne h0
      exact smul_neg_of_pos_of_neg (hpos w hw) (lt_of_le_of_ne (not_lt.1 fun hlt ↦ hp
        ((h.base_sign s hs w hw (hsub (subset_convexHull ℝ _ hw))).1 hlt)) (h.ne_zero s hs w hw))

/-- Each side of the level is the space of a finite complex with the level in its boundary. -/
theorem IsSignedSubdivision.exists_complex [FiniteDimensional ℝ E]
    (hK₀ : IsConeOnSurface K₀ v) :
    (∃ K₁ : SimplicialComplex ℝ E, K₁.faces.Finite ∧ K₁.space = nonnegSet K P ∧
      levelSet K P ⊆ plBoundary 3 K₁.space) ∧
    ∃ K₁ : SimplicialComplex ℝ E, K₁.faces.Finite ∧ K₁.space = nonposSet K P ∧
      levelSet K P ⊆ plBoundary 3 K₁.space := by
  have hneg : ∀ y, vertexMap K (fun w ↦ -P w) y = -vertexMap K P y := fun y ↦ by
    simp only [vertexMap, smul_neg, finsum_neg_distrib]
  have key : ∀ Q : E → ℝ, (∀ s ∈ K.faces, ∀ w ∈ s, Q w ≠ 0) →
      ∃ K₁ : SimplicialComplex ℝ E, K₁.faces.Finite ∧ K₁.space = nonnegSet K Q ∧
        ∀ y ∈ levelSet K Q, y ≠ v → y ∈ plBoundary 3 K₁.space := fun Q hQ ↦ by
    obtain ⟨K₁, hfin, hsp, -, -⟩ :=
      exists_triangulation_superlevel h.finite Q 0 (S := ∅) finite_empty
    refine ⟨K₁, hfin, hsp, fun y hy hyv ↦ ?_⟩
    obtain ⟨U, f, hf, hyU⟩ := hK₀.exists_chart y (h.subdivision.space_eq ▸ hy.1) hyv
    rw [← h.subdivision.space_eq] at hf
    rw [hsp]
    exact exists_chart_level h.finite hQ hy.1 hy.2 hf hyU
  have hvn := (h.notMem_levelSet hK₀.vertex_mem).1
  obtain ⟨K₁, hf₁, hs₁, hb₁⟩ := key P h.ne_zero
  obtain ⟨K₂, hf₂, hs₂, hb₂⟩ := key (fun w ↦ -P w) fun s hs w hw ↦ neg_ne_zero.2 (h.ne_zero s hs w hw)
  refine ⟨⟨K₁, hf₁, hs₁, fun y hy ↦ hb₁ y hy fun he ↦ hvn (he ▸ hy)⟩,
    ⟨K₂, hf₂, ?_, fun y hy ↦ hb₂ y ⟨hy.1, by rw [hneg, hy.2, neg_zero]⟩ fun he ↦ hvn (he ▸ hy)⟩⟩
  rw [hs₂]
  ext y
  simp [nonnegSet, nonposSet, hneg]

end Canon.Ends
