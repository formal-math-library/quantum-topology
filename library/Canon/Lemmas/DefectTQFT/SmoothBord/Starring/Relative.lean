/-
Triangulations of manifolds as complexes with a boundary.
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Subdivision
import Canon.Lemmas.Triangulation.RidgeCofaces

/-!
# Triangulations of manifolds as complexes with a boundary

The simplices of a triangulation of class `C¹` of a manifold form a complex of the dimension of the
manifold.  Those with all vertices in a given set are a full subcomplex.  It contains the boundary
if the other simplices lie inside the manifold.

## Main results

* `TriangulationB.IsOfClass.isRelative`
-/

open Set Module AbstractSimplicialComplex DefectTQFT.Linear
open scoped Manifold

noncomputable section

/-- The coefficients of the boundary of a complex count simplices. -/
theorem DefectTQFT.Linear.bd_sum_simplex_apply {V : Type*} [DecidableEq V] (K : Finset (Finset V))
    (s : Finset V) : bd (∑ c ∈ K, simplex c) s = {c ∈ K | ∃ v ∈ c, c.erase v = s}.card := by
  simp only [map_sum, Finsupp.finsetSum_apply, bd_simplex_apply]
  exact Finset.sum_boole _ _

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {T : TriangulationB M}

open Classical in
/-- The simplices with all vertices in `V₀` are a full subcomplex, and it contains those in the
boundary when the other simplices lie inside the manifold. -/
theorem IsOfClass.isRelative [Nonempty M] (hT : T.IsOfClass I 1) {V₀ : Set (Fin T.numVertices)}
    (hV₀ : ∀ c ∈ T.faces, ¬(c : Set (Fin T.numVertices)) ⊆ V₀ → T.simplex c ⊆ I.interior M) :
    IsRelative (finrank ℝ E) (Finset.univ.filter fun c => c = ∅ ∨ c ∈ T.faces)
      (Finset.univ.filter fun c => (c = ∅ ∨ c ∈ T.faces) ∧ (c : Set (Fin T.numVertices)) ⊆ V₀) := by
  have hlow {c d : Finset (Fin T.numVertices)} (h : d ⊆ c) (hc : c = ∅ ∨ c ∈ T.faces) :
      d = ∅ ∨ d ∈ T.faces := by
    obtain rfl | hd := d.eq_empty_or_nonempty
    · exact .inl rfl
    · obtain rfl | hc := hc
      · exact absurd (Finset.subset_empty.1 h) hd.ne_empty
      · exact .inr ((T.complex.isRelLowerSet_faces hc).2 h hd)
  refine ⟨fun c d h hc => ?_, fun c d h hc => ?_, fun c hc => ?_, by simp, fun c hc => ?_,
    fun c hc h => ?_, fun s hs => ?_⟩
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hc ⊢
    exact hlow h hc
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hc ⊢
    exact ⟨hlow h hc.1, (Finset.coe_subset.2 h).trans hc.2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact hc.1
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    obtain ⟨d, hd, hcd⟩ : ∃ d ∈ T.complex.faces, c ⊆ d := by
      obtain rfl | hc := hc
      · obtain ⟨p⟩ := ‹Nonempty M›
        obtain ⟨d, hd, -⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm p).2
        exact ⟨d, hd, Finset.empty_subset d⟩
      · exact ⟨c, hc, Finset.Subset.refl c⟩
    obtain ⟨t, ht, htc, hdt⟩ := hT.exists_top_containing hd
    exact ⟨t, .inr ht, hcd.trans hdt, htc⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc h ⊢
    exact ⟨hc, fun v hv => (h v hv).2 (by simp)⟩
  · rw [Finsupp.mem_support_iff, bd_sum_simplex_apply] at hs
    obtain ⟨c, hc⟩ := Finset.card_ne_zero.1
      (ne_of_apply_ne (Nat.cast : ℕ → ZMod 2) (hs.trans_eq Nat.cast_zero.symm))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    obtain ⟨⟨hc, hcc⟩, v, hv, rfl⟩ := hc
    have hf := hlow (Finset.erase_subset v c) hc
    refine ⟨hf, ?_⟩
    obtain h | hf := hf
    · simp [h]
    by_contra hV
    refine hs ?_
    obtain ⟨x, hx, hpos, -⟩ := exists_barycentre hf
    have hr : (c.erase v).card = finrank ℝ E := by rw [Finset.card_erase_of_mem hv, hcc]; rfl
    refine (congrArg Nat.cast ((ncard_coe_finset _).symm.trans (Eq.trans (congrArg ncard ?_)
      (hT.ncard_cofaces hr x (hV₀ _ hf hV ⟨x, hx, rfl⟩) hx hpos)))).trans (by decide)
    ext t
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨ht, htc⟩, w, -, h⟩
      exact ⟨ht.resolve_left (by rintro rfl; simp at htc), htc, h ▸ Finset.erase_subset w t⟩
    · rintro ⟨ht, htc, h⟩
      obtain ⟨w, hw, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨h, by rw [hr, htc]⟩
      exact ⟨⟨.inr ht, htc⟩, w, Finset.mem_insert_self w _, Finset.erase_insert hw⟩

end TriangulationB
