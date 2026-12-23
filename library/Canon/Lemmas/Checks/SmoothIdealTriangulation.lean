/-
Smooth ideal triangulations come from triangulations of a compact surface.
-/
import Canon.Lemmas.Surface.FlatComparison.PuncturedBordered
import Canon.Lemmas.Surface.IdealRealization.VertexLimit

/-!
# Smooth ideal triangulations and triangulations of the compact surface

Bonahon and Wong (p. 4) take an oriented surface `S` that is a compact surface `K` without a finite
set `P` of punctures, at least one on each component of the boundary.  Their ideal triangulations of
`S` are the triangulations of `K` with `P` as the set of vertices.  The triangulations of `S` in the
sense of `Surface.IdealTriangulation.IsSmooth` are of this kind: the surface `K` exists, it is
smooth and oriented, and the faces extend to the closed triangles of a triangulation of `K`.

## Main result

* `Checks.SmoothIdealTriangulation.exists_puncturedIdealTriangulation`
-/

open scoped Manifold ContDiff
open Set Topology Surface IdealRealization

universe u

namespace Checks.SmoothIdealTriangulation

/-- **A smooth ideal triangulation comes from a triangulation of a compact surface.**  Let `S` be an
oriented surface with a smooth ideal triangulation.  Then `S` is a compact smooth oriented surface
`K` without finitely many points `P`, at least one in all and at least one on each component of the
boundary of `K`.  The surface `K` has a triangulation by closed triangles with the set `P` of
vertices, whose triangles without their corners are the faces of the given one. -/
theorem exists_puncturedIdealTriangulation {S : Type u} {F E : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {T : IdealTriangulation S F E} [Nonempty F]
    (h : T.IsSmooth (𝓡∂ 2) o) :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : ChartedSpace (EuclideanHalfSpace 2) K)
      (_ : IsManifold (𝓡∂ 2) ∞ K) (oK : Manifold.Orientation (𝓡∂ 2) K) (P : Set K)
      (U : TopologicalSpace.Opens K) (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ U)
      (T' : PuncturedIdealTriangulation K P F E),
      CompactSpace K ∧ T2Space K ∧ P.Finite ∧ P.Nonempty ∧
        (∀ y ∈ (𝓡∂ 2).boundary K, (connectedComponentIn ((𝓡∂ 2).boundary K) y ∩ P).Nonempty) ∧
        (U : Set K) = Pᶜ ∧ (o.Preserves oK fun x => (e x : K)) ∧ T'.side = T.side ∧
        ∀ f x, T'.faceMap f (toSimplex x) = e (T.faceMap f x) := by
  obtain ⟨K, _, _, _, oK, P, U, e, hc, ht, hP, hne, hb, hU, ho⟩ := h.isPuncturedBordered
  have := T.finite_faces
  have hj : IsOpenEmbedding fun z => (e (T.toHomeomorph z) : K) :=
    U.isOpen.isOpenEmbedding_subtypeVal.comp
      (e.toHomeomorph.isOpenEmbedding.comp T.toHomeomorph.isOpenEmbedding)
  have hr : range (fun z => (e (T.toHomeomorph z) : K)) = Pᶜ := by
    rw [← hU, range_comp' Subtype.val fun z => e (T.toHomeomorph z),
      show range (fun z => e (T.toHomeomorph z)) = univ from
        (e.surjective.comp T.toHomeomorph.surjective).range_eq, image_univ]
    exact Subtype.range_coe
  obtain ⟨T', h1, h2⟩ := exists_puncturedIdealTriangulation_of_isOpenEmbedding T.side_le_two
    T.side_surjective hP hj hr (hr ▸ dense_compl_of_finite hP)
    (ncard_eq_card_quot_cornerGlued T.side_le_two hP hj hr).ge
  exact ⟨K, _, _, ‹_›, oK, P, U, e, T', hc, ht, hP, hne, hb, hU, ho, h1, h2⟩

end Checks.SmoothIdealTriangulation
