/-
A triangulation of class `C¹` by a finite complex as a complex of class `C¹`.
-/
import Canon.Topology.ThreeManifold.Moise.Proofs.Whitehead.Triangulation

/-!
# A subdivision on whose faces a triangulation is regular

A finite complex in a space of finite dimension which triangulates a space with class `C¹` has a
finite subdivision regular on every face.

## Main results

* `Canon.IsC1Triangulation.exists_isC1Complex`
-/

open Set Geometry
open scoped Topology

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {M : Type*} [TopologicalSpace M]
  {𝔄 : Set (OpenPartialHomeomorph M F)} {K : SimplicialComplex ℝ E} {f : E → M}

/-- **A regular subdivision.**  A triangulation of class `C¹` by a finite complex is of class
`C¹` face by face on a finite subdivision. -/
theorem IsC1Triangulation.exists_isC1Complex (hf : IsC1Triangulation 𝔄 K f) (hK : K.faces.Finite) :
    ∃ R : SimplicialComplex ℝ E, IsSubdivision R K ∧ IsC1Complex 𝔄 R f := by
  classical
  choose P hPfin hPcov hPreg using fun t : K.faces => hf.regular t t.2
  have := hK.to_subtype
  obtain ⟨R, hR, hsub, -, hRP⟩ := exists_subdivision hK ∅ (finite_iUnion fun t => hPfin t)
  refine ⟨R, hsub, hR, hsub.space_eq ▸ hf.bijOn.injOn, ?_, fun φ hφ u hu x hx hxφ => ?_⟩
  · rw [hsub.space_eq]
    refine ((locallyFinite_of_finite fun s : K.faces =>
      convexHull ℝ ((s : Finset E) : Set E)).continuousOn_iUnion
        (fun s => (s : Finset E).finite_toSet.isClosed_convexHull ℝ)
        fun s => hf.continuousOn s s.2).mono fun x hx => ?_
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact mem_iUnion.2 ⟨⟨s, hs⟩, hxs⟩
  obtain ⟨y, hy⟩ := openFace_nonempty (SimplicialComplex.nonempty_of_mem_faces hu)
  obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.1
    (hsub.space_eq ▸ openFace_subset_space hu hy : y ∈ K.space)
  obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.1 (hPcov ⟨t, ht⟩ hyt)
  have huv := hRP {v} (singleton_subset_iff.2 (mem_iUnion.2 ⟨⟨t, ht⟩, hv⟩)) u hu
    (Or.inr ⟨y, hy, by simpa using hyv⟩)
  exact ((hPreg ⟨t, ht⟩ v hv).2.mono fun z hz => by
    simpa only [mem_singleton_iff, iUnion_iUnion_eq_left] using
      huv (subset_convexHull ℝ _ hz)) φ hφ x hx hxφ

end Canon
