/-
Edges of a triangulation of a closed oriented 3-manifold form a tame link.
-/
import Canon.Lemmas.SpineCalculus.TameLinkImage
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.TopManifold.OrientationTransport
import Canon.Lemmas.Topology.SpineModels.Realisation
import Canon.Lemmas.Triangulation.GeometricComplex
import Canon.Published2.Triangulation.LinkEdges
import Canon.QuantumHyperbolic.StateSum.Proofs.Pair.Straighten
import Canon.RelativeModular.Spherical.StateSum.Proofs.StraightTame
import Canon.RelativeModular.Spherical.StateSum.Proofs.Topology

/-!
# Links of edges are tame

In a closed oriented 3-manifold a set that consists of edges of a triangulation, two of them at
each of its vertices, is a finite disjoint union of knots with tubular neighbourhoods.  The set is
straightened in a smooth structure, where a straight set of an oriented manifold has tubes, and the
tubes are carried back.

## Main results

* `ComparisonTheorems.TameLink.isTameLink_of_complex`: for a geometric complex mapped onto the manifold.
* `ComparisonTheorems.TameLink.isTameLink_of_realizesLink`: for a triangulation of the manifold.
-/

open Set AbstractSimplicialComplex SpineCalculus
open Geometry (SimplicialComplex)
open QuantumHyperbolic (IsTameLink)
open SpineModels
open scoped Manifold ContDiff

namespace ComparisonTheorems.TameLink

/-- Let a finite geometric complex be mapped bijectively and continuously onto a closed oriented
3-manifold.  The image of a union of edges, two of them at each vertex, is a tame link. -/
theorem isTameLink_of_complex {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (μ : TopManifold.ROrientation ℤ 3 M) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E}
    {f : E → M} (hK : K.faces.Finite) (hbij : BijOn f K.space univ) (hcont : ContinuousOn f K.space)
    {H : Set (Finset E)} (hH : H ⊆ K.faces) (hcard : ∀ e ∈ H, e.card = 2)
    (h2 : ∀ e ∈ H, ∀ v ∈ e, {e' ∈ H | v ∈ e'}.ncard = 2) :
    IsTameLink (f '' ⋃ e ∈ H, convexHull ℝ (e : Set E)) := by
  have hc : IsCompact (f '' ⋃ e ∈ H, convexHull ℝ (e : Set E)) :=
    ((hK.subset hH).isCompact_biUnion fun e _ =>
      e.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).image_of_continuousOn
        (hcont.mono (iUnion₂_subset fun e he => K.convexHull_subset_space (hH he)))
  obtain ⟨cs, h, hcs, -, hs, -⟩ := exists_straight_isC1Triangulation hK hbij hcont hH hcard h2
  have hm : IsTameLink (h '' (f '' ⋃ e ∈ H, convexHull ℝ (e : Set E))) := by
    let := cs
    obtain ⟨o⟩ := nonempty_manifoldOrientation μ
    exact hs.isTameLink o (hc.image h.continuous)
  simpa [image_image] using isTameLink_image_homeomorph hm h.symm

/-- The basis vectors of a set of labels span the closed face of the standard simplex. -/
theorem convexHull_image_corner {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι) :
    convexHull ℝ ((s.image corner : Finset (ι → ℝ)) : Set (ι → ℝ)) = closedFace s := by
  rw [Finset.coe_image, ← TriangulationB.linearCombination_image_closedFace]
  refine (image_congr fun x _ => ?_).trans (image_id _)
  ext i
  simp [Fintype.linearCombination_apply, corner, Pi.single_apply]

/-- The realisation on the basis vectors is the standard realisation. -/
theorem space_realise {ι : Type*} [Fintype ι] [DecidableEq ι] (K : AbstractSimplicialComplex ι) :
    (realise K.toPreAbstractSimplicialComplex).space = K.stdRealization := by
  ext x
  simp only [SimplicialComplex.mem_space_iff, mem_faces_realise_iff, mem_iUnion₂]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hx⟩
    exact ⟨a, ha, convexHull_image_corner a ▸ hx⟩
  · rintro ⟨a, ha, hx⟩
    exact ⟨_, ⟨a, ha, rfl⟩, (convexHull_image_corner a).symm ▸ hx⟩

/-- **Links of edges are tame.** A link formed by edges of a triangulation of a closed oriented
3-manifold is tame. -/
theorem isTameLink_of_realizesLink {W : Type*} [TopologicalSpace W] [Nonempty W]
    (hW : TopManifold.IsClosedManifold 3 W) (μ : TopManifold.ROrientation ℤ 3 W)
    {T : TriangulationB W} {P : Finset (Finset (Fin T.numVertices))} {L : Set W}
    (hP : Published2.Triangulation.RealizesLink T P L) : IsTameLink L := by
  classical
  -- the realisation is a copy of the manifold
  let M := T.complex.stdRealization
  have hM : TopManifold.IsClosedManifold 3 M := hW.of_homeomorph T.toHomeomorph.symm
  obtain ⟨ν⟩ := TopManifold.ROrientation.nonempty_of_homeomorph T.toHomeomorph.symm μ
  obtain ⟨_, _, ⟨_⟩⟩ := TopManifold.isClosedManifold_iff_nonempty_chartedSpace.1 hM
  have : Nonempty M := T.toHomeomorph.surjective.nonempty
  let K := realise T.complex.toPreAbstractSimplicialComplex
  have hK : K.space = M := space_realise T.complex
  let f (x : Fin T.numVertices → ℝ) : M := if hx : x ∈ M then ⟨x, hx⟩ else Classical.arbitrary M
  have hf : ∀ x (hx : x ∈ M), f x = ⟨x, hx⟩ := fun _ hx => dif_pos hx
  let c : Finset (Fin T.numVertices) → Finset (Fin T.numVertices → ℝ) := Finset.image corner
  have key : IsTameLink (f '' ⋃ e ∈ c '' P, convexHull ℝ (e : Set (Fin T.numVertices → ℝ))) := by
    refine isTameLink_of_complex ν (finite_faces_realise T.complex.toPreAbstractSimplicialComplex)
      ?_ ?_ ?_ ?_ ?_
    · change BijOn f K.space univ
      rw [hK]
      refine ⟨fun _ _ => mem_univ _, fun x hx y hy h => ?_, fun x _ => ⟨x, x.2, hf x x.2⟩⟩
      exact congrArg Subtype.val ((hf x hx).symm.trans (h.trans (hf y hy)))
    · change ContinuousOn f K.space
      rw [hK, continuousOn_iff_continuous_domRestrict]
      exact continuous_id.congr fun x => (hf x x.2).symm
    · rintro _ ⟨e, he, rfl⟩
      exact image_corner_mem_faces_iff.2 (hP.isEdge e he).1
    · rintro _ ⟨e, he, rfl⟩
      exact (Finset.card_image_of_injective e corner_injective).trans (hP.isEdge e he).2
    · rintro _ ⟨e, he, rfl⟩ v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      have hset : {e' ∈ c '' P | corner i ∈ e'} = c '' (P.filter (i ∈ ·) : Finset _) := by
        ext e'
        rw [mem_sep_iff, Finset.coe_filter]
        constructor
        · rintro ⟨⟨e, he, rfl⟩, hi'⟩
          exact ⟨e, ⟨he, corner_injective.mem_finset_image.1 hi'⟩, rfl⟩
        · rintro ⟨e, ⟨he, hi'⟩, rfl⟩
          exact ⟨⟨e, he, rfl⟩, corner_injective.mem_finset_image.2 hi'⟩
      rw [hset, ncard_image_of_injective _ (Finset.image_injective corner_injective),
        ncard_coe_finset]
      exact (hP.card_vertex i).resolve_right
        (Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨he, hi⟩))
  have hL : T.toHomeomorph '' (f '' ⋃ e ∈ c '' P, convexHull ℝ (e : Set _)) = L := by
    rw [← hP.iUnion_eq, biUnion_image, image_iUnion₂, image_iUnion₂]
    refine iUnion₂_congr fun e he => congrArg (T.toHomeomorph '' ·) ?_
    rw [convexHull_image_corner]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hf y (closedFace_subset_realization T.complex (hP.isEdge e he).1 hy)]
      exact hy
    · exact fun hx => ⟨x, hx, hf x x.2⟩
  exact hL ▸ isTameLink_image_homeomorph key T.toHomeomorph

end ComparisonTheorems.TameLink
