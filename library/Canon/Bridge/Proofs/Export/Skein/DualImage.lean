import Canon.Bridge.Proofs.Skein.Marked.Setting
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents
import Canon.Lemmas.Surface.IdealTriangulationBoundary
import Canon.Lemmas.Surface.IdealTriangulationEnds
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryCircle

/-!
# Marks dual to the points on the boundary edges

A triangulated surface embedded in a compact marked surface with the boundary kept, so that off
it lie only marked points and unmarked boundary circles, puts its boundary edges on the
components of the boundary without the marks.  So one point on each boundary edge gives points
dual to the marks.

## Main results

* `Export.isDual_image`.
-/

noncomputable section

open Set Topology Canon Skein.MarkedBridge
open scoped Manifold ContDiff

namespace Export

/-- One point on each boundary edge gives points dual to the marks of a surface in which the
triangulated surface leaves out only marks and unmarked circles of the boundary. -/
theorem isDual_image {V : Type*} [TopologicalSpace V] [T2Space V]
    [ChartedSpace (EuclideanHalfSpace 2) V] [IsManifold (𝓡∂ 2) ∞ V] {F E : Type*} [Fintype F]
    [Fintype E] (T : Surface.IdealTriangulation V F E) {B : Set V}
    (hB : B ⊆ (𝓡∂ 2).boundary V) (hmark : ∀ e, T.IsBoundaryEdge e → ∃! b, b ∈ B ∧ b ∈ T.edgeSet e)
    {S : Canon.MarkedSurface} {J : V → S.carrier} (hJ : IsEmbedding J)
    (hbd : ∀ x, J x ∈ S.boundary ↔ x ∈ (𝓡∂ 2).boundary V)
    (hm : ∀ p ∈ S.marked, p ∈ S.boundary ∧ p ∉ range J)
    (hrim : ∀ x ∈ S.boundary, x ∉ range J → x ∉ S.marked →
      ∀ y ∈ connectedComponentIn S.boundary x, y ∉ range J ∧ y ∉ S.marked) :
    IsDual S (J '' B) := by
  classical
  have hclosed : IsClosed S.boundary := by
    have h : IsClosed (manifoldBoundary 2 S.carrier) := isClosed_manifoldBoundary
    rw [manifoldBoundary_eq_boundary] at h
    exact h
  have hV : ∀ v, v ∈ (𝓡∂ 2).boundary V ↔ ∃ e, T.IsBoundaryEdge e ∧ v ∈ T.edgeSet e := fun v => by
    rw [T.boundary_eq_iUnion_edgeSet]
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  have hsub : ∀ e, T.IsBoundaryEdge e → J '' T.edgeSet e ⊆ S.boundary \ S.marked := by
    rintro e he _ ⟨v, hv, rfl⟩
    exact ⟨(hbd v).2 ((hV v).2 ⟨e, he, hv⟩), fun h => (hm _ h).2 ⟨v, rfl⟩⟩
  -- a connected part of the boundary without marks meeting an edge lies in it
  have hin : ∀ C, IsPreconnected C → C ⊆ S.boundary \ S.marked → ∀ e v, v ∈ T.edgeSet e →
      J v ∈ C → C ⊆ J '' T.edgeSet e := by
    intro C hC hCsub e v hv hvC z hz
    have hrange : C ⊆ range J := fun w hw => by
      by_contra hwr
      exact (hrim w (hCsub hw).1 hwr (hCsub hw).2 (J v)
        (hC.subset_connectedComponentIn hw (hCsub.trans sdiff_subset) hvC)).1 ⟨v, rfl⟩
    obtain ⟨z, rfl⟩ := hrange hz
    have hpre : IsPreconnected (J ⁻¹' C) := hJ.isInducing.isPreconnected_image.1 (by
      rwa [image_preimage_eq_of_subset hrange])
    have hrest : IsClosed (⋃ e' ∈ {e' : E | e' ≠ e}, T.edgeSet e') :=
      (Set.toFinite _).isClosed_biUnion fun e' _ => T.isClosed_edgeSet e'
    refine ⟨z, ?_, rfl⟩
    by_contra hze
    have hcov : J ⁻¹' C ⊆ T.edgeSet e ∪ ⋃ e' ∈ {e' : E | e' ≠ e}, T.edgeSet e' := fun w hw => by
      obtain ⟨e', -, hw'⟩ := (hV w).1 ((hbd w).1 (hCsub hw).1)
      by_cases h : e' = e
      · exact .inl (h ▸ hw')
      · exact .inr (mem_biUnion (show e' ∈ {e' : E | e' ≠ e} from h) hw')
    obtain ⟨w, -, hwe, hwr⟩ := isPreconnected_closed_iff.1 hpre _ _ (T.isClosed_edgeSet e) hrest
      hcov ⟨v, hvC, hv⟩ ⟨z, hz, (hcov hz).resolve_left hze⟩
    obtain ⟨e', he', hwe'⟩ := mem_iUnion₂.1 hwr
    exact disjoint_left.1 (T.edgeSet_disjoint he') hwe' hwe
  have hcomp : ∀ e, T.IsBoundaryEdge e → ∀ v ∈ T.edgeSet e,
      connectedComponentIn (S.boundary \ S.marked) (J v) = J '' T.edgeSet e := fun e he v hv =>
    (hin _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) e v hv
      (mem_connectedComponentIn (hsub e he ⟨v, hv, rfl⟩))).antisymm
      (((T.isConnected_edgeSet e).image J hJ.continuous.continuousOn).isPreconnected
        |>.subset_connectedComponentIn ⟨v, hv, rfl⟩ (hsub e he))
  choose edge hedge hmem using fun b (hb : b ∈ B) => (hV b).1 (hB hb)
  have hfin : B.Finite := finite_coe_iff.1 (Finite.of_injective (fun b : B => edge b.1 b.2)
    fun b b' h => Subtype.ext ((hmark _ (hedge b.1 b.2)).unique ⟨b.2, hmem b.1 b.2⟩
      ⟨b'.2, (congrArg T.edgeSet h).symm.subset (hmem b'.1 b'.2)⟩))
  refine ⟨fun p hp => (hm p hp).1, hfin.image J, ?_, ?_, ?_⟩
  · rintro _ ⟨b, hb, rfl⟩
    exact hsub _ (hedge b hb) ⟨b, hmem b hb, rfl⟩
  · rintro _ ⟨b, hb, rfl⟩
    by_contra! hne
    have hCsub : connectedComponentIn S.boundary (J b) ⊆ S.boundary \ S.marked := fun z hz =>
      ⟨connectedComponentIn_subset _ _ hz, fun h => hne z h hz⟩
    have hmemC : J b ∈ connectedComponentIn S.boundary (J b) :=
      mem_connectedComponentIn (hsub _ (hedge b hb) ⟨b, hmem b hb, rfl⟩).1
    have heq : connectedComponentIn S.boundary (J b) = J '' T.edgeSet (edge b hb) :=
      (hin _ isPreconnected_connectedComponentIn hCsub _ b (hmem b hb) hmemC).antisymm
        (((T.isConnected_edgeSet _).image J hJ.continuous.continuousOn).isPreconnected
          |>.subset_connectedComponentIn ⟨b, hmem b hb, rfl⟩
            ((hsub _ (hedge b hb)).trans sdiff_subset))
    have hcpt : IsCompact (J '' T.edgeSet (edge b hb)) := by
      rw [← heq, connectedComponentIn_eq_image (connectedComponentIn_subset _ _ hmemC)]
      exact (hclosed.isClosedMap_subtype_val _ isClosed_connectedComponent).isCompact
    exact T.not_isCompact_edgeSet_of_isBoundaryEdge (hedge b hb) (hJ.isCompact_iff.2 hcpt)
  · rintro x ⟨hx, hxm⟩ ⟨p, hp, hpc⟩
    obtain ⟨v, rfl⟩ : x ∈ range J := by_contra fun h => (hrim x hx h hxm p hpc).2 hp
    obtain ⟨e, he, hve⟩ := (hV v).1 ((hbd v).1 hx)
    obtain ⟨b, ⟨hb, hbe⟩, huniq⟩ := hmark e he
    rw [hcomp e he v hve]
    refine ⟨J b, ⟨mem_image_of_mem J hb, mem_image_of_mem J hbe⟩, ?_⟩
    rintro _ ⟨⟨b', hb', rfl⟩, hb'e⟩
    exact congrArg J (huniq b' ⟨hb', hJ.injective.mem_set_image.1 hb'e⟩)

end Export

end
