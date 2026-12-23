import Canon.Lemmas.Manifold.CornerWall

/-!
# Disjoint unions of ⟨n⟩-manifolds

The connected faces of a disjoint union of two manifolds with corners are the connected faces of the
two summands, and the disjoint union of two `⟨n⟩`-manifolds is an `⟨n⟩`-manifold, with the disjoint
unions of the faces as faces.

## Main definitions

* `ComplementaryLemmas.janichSum`: the disjoint union of two `⟨n⟩`-manifolds.
* `ComplementaryLemmas.janichEmpty`: the empty `⟨n⟩`-manifold.

## Main results

* `ComplementaryLemmas.connectedFaces_sum`: the connected faces of a disjoint union.
-/

open Set Topology Manifold ChartedSpace
open scoped ContDiff

noncomputable section

namespace ComplementaryLemmas

section Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The connected components of a subset of a disjoint union, in the first summand. -/
theorem connectedComponentIn_inl (F : Set (X ⊕ Y)) (x : X) :
    connectedComponentIn F (Sum.inl x) = Sum.inl '' connectedComponentIn (Sum.inl ⁻¹' F) x := by
  by_cases hx : Sum.inl x ∈ F
  · refine Subset.antisymm ?_ ?_
    · have hr : connectedComponentIn F (Sum.inl x) ⊆ range Sum.inl :=
        isPreconnected_connectedComponentIn.subset_isClopen isClopen_range_inl
          ⟨_, mem_connectedComponentIn hx, mem_range_self x⟩
      have hp : IsPreconnected (Sum.inl ⁻¹' connectedComponentIn F (Sum.inl x) : Set X) :=
        isPreconnected_connectedComponentIn.preimage_of_isOpenMap Sum.inl_injective
          isOpenMap_inl hr
      intro y hy
      obtain ⟨z, rfl⟩ := hr hy
      exact mem_image_of_mem _ (hp.subset_connectedComponentIn
        (show x ∈ _ from mem_connectedComponentIn hx)
        (preimage_mono (connectedComponentIn_subset _ _)) hy)
    · refine (isPreconnected_connectedComponentIn.image _
        continuous_inl.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (mem_connectedComponentIn hx)) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact connectedComponentIn_subset (Sum.inl ⁻¹' F) x hy
  · rw [connectedComponentIn_eq_empty hx, connectedComponentIn_eq_empty (F := Sum.inl ⁻¹' F) hx,
      image_empty]

/-- The connected components of a subset of a disjoint union, in the second summand. -/
theorem connectedComponentIn_inr (F : Set (X ⊕ Y)) (y : Y) :
    connectedComponentIn F (Sum.inr y) = Sum.inr '' connectedComponentIn (Sum.inr ⁻¹' F) y := by
  by_cases hy : Sum.inr y ∈ F
  · refine Subset.antisymm ?_ ?_
    · have hr : connectedComponentIn F (Sum.inr y) ⊆ range Sum.inr :=
        isPreconnected_connectedComponentIn.subset_isClopen isClopen_range_inr
          ⟨_, mem_connectedComponentIn hy, mem_range_self y⟩
      have hp : IsPreconnected (Sum.inr ⁻¹' connectedComponentIn F (Sum.inr y) : Set Y) :=
        isPreconnected_connectedComponentIn.preimage_of_isOpenMap Sum.inr_injective
          isOpenMap_inr hr
      intro z hz
      obtain ⟨w, rfl⟩ := hr hz
      exact mem_image_of_mem _ (hp.subset_connectedComponentIn
        (show y ∈ _ from mem_connectedComponentIn hy)
        (preimage_mono (connectedComponentIn_subset _ _)) hz)
    · refine (isPreconnected_connectedComponentIn.image _
        continuous_inr.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (mem_connectedComponentIn hy)) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact connectedComponentIn_subset (Sum.inr ⁻¹' F) y hz
  · rw [connectedComponentIn_eq_empty hy, connectedComponentIn_eq_empty (F := Sum.inr ⁻¹' F) hy,
      image_empty]

end Topology

variable {m n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace (EuclideanQuadrant m) X] [ChartedSpace (EuclideanQuadrant m) Y]

/-- The depth of a point of the first summand. -/
@[simp] theorem cornerIndex_inl (x : X) :
    cornerIndex (m := m) (Sum.inl x : X ⊕ Y) = cornerIndex (m := m) x := by
  rw [cornerIndex, OpenPartialHomeomorph.cornerIndex, sum_chartAt_inl_apply]
  rfl

/-- The depth of a point of the second summand. -/
@[simp] theorem cornerIndex_inr (y : Y) :
    cornerIndex (m := m) (Sum.inr y : X ⊕ Y) = cornerIndex (m := m) y := by
  rw [cornerIndex, OpenPartialHomeomorph.cornerIndex, sum_chartAt_inr_apply]
  rfl

/-- The connected faces of a disjoint union are those of the two summands. -/
theorem connectedFaces_sum : connectedFaces (m := m) (X ⊕ Y) =
    image Sum.inl '' connectedFaces (m := m) X ∪ image Sum.inr '' connectedFaces (m := m) Y := by
  have hl : ∀ x : X, closure (connectedComponentIn {z : X ⊕ Y | cornerIndex (m := m) z = 1}
      (Sum.inl x)) = Sum.inl '' closure (connectedComponentIn {z : X | cornerIndex (m := m) z = 1}
        x) := fun x => by
    rw [connectedComponentIn_inl, ← IsClosedEmbedding.inl.closure_image_eq]
    congr 2
    simp only [preimage_ofPred_eq, cornerIndex_inl]
  have hr : ∀ y : Y, closure (connectedComponentIn {z : X ⊕ Y | cornerIndex (m := m) z = 1}
      (Sum.inr y)) = Sum.inr '' closure (connectedComponentIn {z : Y | cornerIndex (m := m) z = 1}
        y) := fun y => by
    rw [connectedComponentIn_inr, ← IsClosedEmbedding.inr.closure_image_eq]
    congr 2
    simp only [preimage_ofPred_eq, cornerIndex_inr]
  ext F
  constructor
  · rintro ⟨x | y, h, rfl⟩
    · exact Or.inl ⟨_, ⟨x, (cornerIndex_inl x).symm.trans h, rfl⟩, (hl x).symm⟩
    · exact Or.inr ⟨_, ⟨y, (cornerIndex_inr y).symm.trans h, rfl⟩, (hr y).symm⟩
  · rintro (⟨_, ⟨x, h, rfl⟩, rfl⟩ | ⟨_, ⟨y, h, rfl⟩, rfl⟩)
    · exact ⟨Sum.inl x, (cornerIndex_inl x).trans h, (hl x).symm⟩
    · exact ⟨Sum.inr y, (cornerIndex_inr y).trans h, (hr y).symm⟩

/-- A connected face of the first summand is a connected face of the disjoint union. -/
theorem image_inl_mem_connectedFaces {F : Set X} (hF : F ∈ connectedFaces (m := m) X) :
    Sum.inl '' F ∈ connectedFaces (m := m) (X ⊕ Y) := by
  rw [connectedFaces_sum]
  exact Or.inl (mem_image_of_mem _ hF)

/-- A connected face of the second summand is a connected face of the disjoint union. -/
theorem image_inr_mem_connectedFaces {F : Set Y} (hF : F ∈ connectedFaces (m := m) Y) :
    Sum.inr '' F ∈ connectedFaces (m := m) (X ⊕ Y) := by
  rw [connectedFaces_sum]
  exact Or.inr (mem_image_of_mem _ hF)

/-- The disjoint union of two faces is a face of the disjoint union. -/
theorem isFace_sum {S : Set X} {T : Set Y} (hS : IsFace (m := m) X S) (hT : IsFace (m := m) Y T) :
    IsFace (m := m) (X ⊕ Y) (Sum.inl '' S ∪ Sum.inr '' T) := by
  obtain ⟨𝓕, h𝓕, hd, rfl⟩ := hS
  obtain ⟨𝓖, h𝓖, hd', rfl⟩ := hT
  refine ⟨image Sum.inl '' 𝓕 ∪ image Sum.inr '' 𝓖, ?_, ?_, ?_⟩
  · rintro F (⟨F, hF, rfl⟩ | ⟨F, hF, rfl⟩)
    · exact image_inl_mem_connectedFaces (h𝓕 hF)
    · exact image_inr_mem_connectedFaces (h𝓖 hF)
  · have hlr : ∀ (F : Set X) (G : Set Y), Disjoint (Sum.inl '' F) (Sum.inr '' G) := fun F G =>
      disjoint_left.2 fun _ ⟨_, _, h⟩ ⟨_, _, h'⟩ => Sum.inl_ne_inr (h.trans h'.symm)
    rintro _ (⟨F, hF, rfl⟩ | ⟨F, hF, rfl⟩) _ (⟨G, hG, rfl⟩ | ⟨G, hG, rfl⟩) hne
    · exact (disjoint_image_iff Sum.inl_injective).2 (hd hF hG fun h => hne (h ▸ rfl))
    · exact hlr F G
    · exact (hlr G F).symm
    · exact (disjoint_image_iff Sum.inr_injective).2 (hd' hF hG fun h => hne (h ▸ rfl))
  · rw [sUnion_union, sUnion_image, sUnion_image, image_sUnion, image_sUnion, sUnion_image,
      sUnion_image]

/-- The disjoint union of two `⟨n⟩`-manifolds, whose faces are the disjoint unions of the faces. -/
def janichSum (F : JanichStructure (m := m) X n) (G : JanichStructure (m := m) Y n) :
    JanichStructure (m := m) (X ⊕ Y) n :=
  have := F.isManifold
  have := G.isManifold
  JanichStructure.ofNotSubsetInter (fun i => Sum.inl '' F.face i ∪ Sum.inr '' G.face i)
    (by
      rintro (x | y)
      · rw [cornerIndex_inl, ← F.encard_connectedFaces x]
        refine Eq.trans (congrArg encard ?_)
          (Sum.inl_injective.image_injective.encard_image
            {S ∈ connectedFaces (m := m) X | x ∈ S})
        rw [connectedFaces_sum]
        ext S
        constructor
        · rintro ⟨⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩, hx⟩
          · exact ⟨S, ⟨hS, (Sum.inl_injective.mem_set_image).1 hx⟩, rfl⟩
          · obtain ⟨_, _, h⟩ := hx
            exact absurd h Sum.inr_ne_inl
        · rintro ⟨S, ⟨hS, hx⟩, rfl⟩
          exact ⟨Or.inl (mem_image_of_mem _ hS), mem_image_of_mem _ hx⟩
      · rw [cornerIndex_inr, ← G.encard_connectedFaces y]
        refine Eq.trans (congrArg encard ?_)
          (Sum.inr_injective.image_injective.encard_image
            {S ∈ connectedFaces (m := m) Y | y ∈ S})
        rw [connectedFaces_sum]
        ext S
        constructor
        · rintro ⟨⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩, hx⟩
          · obtain ⟨_, _, h⟩ := hx
            exact absurd h Sum.inl_ne_inr
          · exact ⟨S, ⟨hS, (Sum.inr_injective.mem_set_image).1 hx⟩, rfl⟩
        · rintro ⟨S, ⟨hS, hx⟩, rfl⟩
          exact ⟨Or.inr (mem_image_of_mem _ hS), mem_image_of_mem _ hx⟩)
    (fun i => isFace_sum (F.isFace i) (G.isFace i))
    (by
      rw [ModelWithCorners.boundary_disjointUnion, ← F.iUnion_face, ← G.iUnion_face,
        iUnion_union_distrib, image_iUnion, image_iUnion])
    (by
      intro i j hij S hS hsub
      rw [connectedFaces_sum] at hS
      rcases hS with ⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩
      · refine (isFaceOfFace_inter_iff F.encard_connectedFaces (F.isFace i) (F.isFace j)).1
          (F.isFaceOfFace_inter i j hij) S hS fun x hx => ?_
        obtain ⟨h1 | ⟨_, _, h1⟩, h2 | ⟨_, _, h2⟩⟩ := hsub (mem_image_of_mem _ hx)
        · exact ⟨(Sum.inl_injective.mem_set_image).1 h1, (Sum.inl_injective.mem_set_image).1 h2⟩
        all_goals exact absurd ‹_› Sum.inr_ne_inl
      · refine (isFaceOfFace_inter_iff G.encard_connectedFaces (G.isFace i) (G.isFace j)).1
          (G.isFaceOfFace_inter i j hij) S hS fun x hx => ?_
        obtain ⟨⟨_, _, h1⟩ | h1, ⟨_, _, h2⟩ | h2⟩ := hsub (mem_image_of_mem _ hx)
        · exact absurd h1 Sum.inl_ne_inr
        · exact absurd h1 Sum.inl_ne_inr
        · exact absurd h2 Sum.inl_ne_inr
        · exact ⟨(Sum.inr_injective.mem_set_image).1 h1, (Sum.inr_injective.mem_set_image).1 h2⟩)

/-- The faces of a disjoint union. -/
@[simp] theorem janichSum_face (F : JanichStructure (m := m) X n)
    (G : JanichStructure (m := m) Y n) (i : Fin n) :
    (janichSum F G).face i = Sum.inl '' F.face i ∪ Sum.inr '' G.face i := rfl

variable (m n X) in
/-- The empty `⟨n⟩`-manifold. -/
def janichEmpty [IsEmpty X] : JanichStructure (m := m) X n where
  face _ := ∅
  encard_connectedFaces x := isEmptyElim x
  isFace _ := ⟨∅, empty_subset _, pairwiseDisjoint_empty, sUnion_empty.symm⟩
  iUnion_face := Subsingleton.elim _ _
  isFaceOfFace_inter _ _ _ := ⟨⟨∅, empty_subset _, pairwiseDisjoint_empty, Subsingleton.elim _ _⟩,
    ⟨∅, empty_subset _, pairwiseDisjoint_empty, Subsingleton.elim _ _⟩⟩
  isManifold := isManifold_of_contDiffOn _ _ _ fun e e' _ _ => by
    have h : ((modelWithCornersEuclideanQuadrant m).symm ⁻¹' (e.symm.trans e').source ∩
        range (modelWithCornersEuclideanQuadrant m)) = ∅ :=
      eq_empty_of_forall_notMem fun y hy =>
        isEmptyElim (e.symm ((modelWithCornersEuclideanQuadrant m).symm y))
    rw [h]
    exact contDiffOn_empty

end ComplementaryLemmas
