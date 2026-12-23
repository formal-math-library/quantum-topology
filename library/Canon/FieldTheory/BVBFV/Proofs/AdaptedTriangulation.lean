/-
Triangulations of polarised manifolds with the part `∂₁M` a union of simplices.
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Existence.EmbeddedBoundary
import Canon.Bridge.Proofs.StateSum.FourManifold.ExistsTriangulation
import Canon.Lemmas.FieldTheory.BVBFV.PeriodsAgree
import Canon.Lemmas.FieldTheory.BVBFV.RelativeTorsionExistence

/-!
# Triangulations adapted to the polarisation

A triangulation of class `C¹` of the boundary extends to one of the manifold with the boundary a
subcomplex.  Its simplices in the boundary are connected, so each lies in `∂₁M` or misses it.
Hence the relative torsion exists in all bases.

## Main results

* `BVBFV.exists_adaptedTriangulation`
* `BVBFV.exists_isRelativeTorsion_of_bases`
-/

open Set AbstractSimplicialComplex Gauge.IsReidemeisterTorsion Manifold.DeRhamPeriods
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} (P : PolarisedManifold n)

/-- **A polarised manifold has a triangulation of class `C¹` in which `∂₁M` is a union of
simplices.** -/
theorem exists_adaptedTriangulation : ∃ T : TriangulationB P.M,
    T.IsOfClass (𝓡∂ (n + 1)) 1 ∧ ∀ x ∈ P.incl '' P.aPart,
      ∃ s ∈ faces T, x ∈ T.simplex s ∧ T.simplex s ⊆ P.incl '' P.aPart := by
  classical
  have hj := isBoundaryEmbedding_incl P
  obtain ⟨TY, hTY⟩ := TriangulationB.exists_isOfClass_one (I := 𝓡 n) (M := P.N)
  obtain ⟨T, e, hT, -, hfaces, he⟩ := Canon.exists_triangulation_of_embeddedBoundary hTY
    hj.contMDiff hj.injective hj.injective_mfderiv hj.range_eq
  refine ⟨T, hT, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  set y := TY.toHomeomorph.symm b with hy
  obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 y.2
  -- the simplex of the boundary through the point lies in `∂₁M`
  have hpre : IsPreconnected (TY.simplex t) :=
    (Topology.IsInducing.subtypeVal.isPreconnected_image.1 (by
      rw [Subtype.image_preimage_coe,
        inter_eq_right.2 (closedFace_subset_realization TY.complex ht)]
      exact (convex_closedFace t).isPreconnected)).image _ TY.toHomeomorph.continuous.continuousOn
  have hbt : b ∈ TY.simplex t := ⟨y, hyt, TY.toHomeomorph.apply_symm_apply b⟩
  have hsub : TY.simplex t ⊆ P.aPart :=
    hpre.subset_isClopen P.isClopen_aPart ⟨b, hbt, hb⟩
  refine ⟨t.map e, (Set.Finite.mem_toFinset (Set.toFinite _)).2 ((hfaces t).2 ht), ?_, ?_⟩
  · set z : Fin T.numVertices → ℝ := Function.extend e (y : Fin TY.numVertices → ℝ) 0
    have hze : ∀ v, z (e v) = (y : Fin TY.numVertices → ℝ) v := e.injective.extend_apply _ _
    have hz0 : ∀ w, w ∉ t.map e → z w = 0 := fun w hw => by
      by_cases h : ∃ v, e v = w
      · obtain ⟨v, rfl⟩ := h
        rw [hze]
        exact hyt.2 v fun hv => hw (Finset.mem_map_of_mem e hv)
      · exact Function.extend_apply' _ _ _ h
    have hz : z ∈ closedFace (t.map e) := by
      refine ⟨⟨fun w => ?_, ?_⟩, hz0⟩
      · by_cases hw : w ∈ t.map e
        · obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hw
          rw [hze]
          exact hyt.1.1 v
        · exact (hz0 w hw).ge
      · rw [← Finset.sum_subset (Finset.subset_univ (t.map e)) fun w _ hw => hz0 w hw,
          Finset.sum_map]
        simp only [hze]
        rw [Finset.sum_subset (Finset.subset_univ t) fun v _ hv => hyt.2 v hv]
        exact hyt.1.2
    refine ⟨⟨z, mem_iUnion₂.2 ⟨_, (hfaces t).2 ht, hz⟩⟩, hz, ?_⟩
    rw [he y _ hze, hy, TY.toHomeomorph.apply_symm_apply]
  · rintro _ ⟨z, hz, rfl⟩
    set u : Fin TY.numVertices → ℝ := fun v => (z : Fin T.numVertices → ℝ) (e v)
    have hu0 : ∀ v, v ∉ t → u v = 0 := fun v hv =>
      hz.2 (e v) fun h => hv ((Finset.mem_map' e).1 h)
    have hu : u ∈ closedFace t := by
      refine ⟨⟨fun v => hz.1.1 (e v), ?_⟩, hu0⟩
      rw [← Finset.sum_subset (Finset.subset_univ t) fun v _ hv => hu0 v hv,
        ← Finset.sum_map t e fun w => (z : Fin T.numVertices → ℝ) w,
        Finset.sum_subset (Finset.subset_univ _) fun w _ hw => hz.2 w hw]
      exact hz.1.2
    exact ⟨_, hsub ⟨⟨u, mem_iUnion₂.2 ⟨t, ht, hu⟩⟩, hu, rfl⟩, (he _ z fun v => rfl).symm⟩

variable {P} in
/-- **The relative torsion exists in all bases.** -/
theorem exists_isRelativeTorsion_of_bases {k : ℕ → ℕ}
    (h : ∀ p, Module.Basis (Fin (k p)) ℝ (P.cohomologyA p)) : ∃ t, IsRelativeTorsion P h t := by
  obtain ⟨T, hT, hcov⟩ := exists_adaptedTriangulation P
  exact exists_isRelativeTorsion hT hcov (periodsAgree hT) h

end BVBFV
