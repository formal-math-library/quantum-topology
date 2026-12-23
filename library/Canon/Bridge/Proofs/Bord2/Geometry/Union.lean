/-
Disjoint unions of points and of Moore bordisms as disjoint unions of manifolds.
-/
import Canon.Bordism.DisjointUnion
import Canon.Bordism.Unoriented.Monoidal
import Canon.Bridge.Proofs.Bord2.Geometry.Equivalence
import Canon.Bridge.Proofs.Bord2.Geometry.NormaliseUnion
import Canon.Bridge.Proofs.Bord2.Geometry.UnionDomain
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Other.Proofs.TQFT.Extended.TagDiffeo

/-!
# Slabs of disjoint unions

The tags of a disjoint union of sets of points make it the disjoint union of the two manifolds
of points, and the slab of a disjoint union of Moore bordisms is the disjoint union of the two
slabs, compatibly with the collars and, for signs `±1`, with the orientations.

## Main definitions

* `Bridge.Bord2.pointsUnion X X'`: the diffeomorphism on points.
* `Bridge.Bord2.slabUnion M N`: the diffeomorphism on slabs.

## Main results

* `Bridge.Bord2.preserves_pointsUnion`, `Bridge.Bord2.preserves_slabUnion`.
* `Bridge.Bord2.slabUnion_inCollar`, `Bridge.Bord2.slabUnion_outCollar`.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon SignedSubmanifold

variable {ε : Type} [InvolutiveNeg ε] {X X' Y Y' : BordismPoints ε}

/-- The space of a disjoint union of sets of points is the disjoint union of the two spaces. -/
theorem exists_pointsUnion (X X' : BordismPoints ε) :
    ∃ e : ((pointManifold X).sum (pointManifold X')).carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯
      (pointManifold (X.disjUnion X')).carrier,
      ∀ p, (X.disjUnion X').toSubmanifold.incl (e p) =
        Sum.elim (pointTags.left.toFun ∘ X.toSubmanifold.incl)
          (pointTags.right.toFun ∘ X'.toSubmanifold.incl) p :=
  haveI := (pointManifold X).compactSpace
  haveI := (pointManifold X').compactSpace
  exists_diffeomorph_of_range_eq
    (isSmoothDomain_tagged pointTags (isSmoothDomain_incl X.toSubmanifold)
      (isSmoothDomain_incl X'.toSubmanifold))
    (isSmoothDomain_incl _)
    ((range_tagged pointTags _ _).trans (by
      rw [SignedSubmanifold.range_incl, SignedSubmanifold.range_incl,
        SignedSubmanifold.range_incl]
      rfl))

/-- The diffeomorphism of the disjoint union of two sets of points with the space of the tagged
union. -/
def pointsUnion (X X' : BordismPoints ε) :
    ((pointManifold X).sum (pointManifold X')).carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯
      (pointManifold (X.disjUnion X')).carrier :=
  (exists_pointsUnion X X').choose

/-- The diffeomorphism on points attaches the first tag. -/
theorem incl_pointsUnion_inl (x : X.toSubmanifold.Space) :
    (X.disjUnion X').toSubmanifold.incl (pointsUnion X X' (Sum.inl x)) =
      pointTags.left.toFun (X.toSubmanifold.incl x) :=
  (exists_pointsUnion X X').choose_spec (Sum.inl x)

/-- The diffeomorphism on points attaches the second tag. -/
theorem incl_pointsUnion_inr (x : X'.toSubmanifold.Space) :
    (X.disjUnion X').toSubmanifold.incl (pointsUnion X X' (Sum.inr x)) =
      pointTags.right.toFun (X'.toSubmanifold.incl x) :=
  (exists_pointsUnion X X').choose_spec (Sum.inr x)

/-- The diffeomorphism on signed points preserves orientations. -/
theorem preserves_pointsUnion (X X' : BordismPoints ℤˣ) :
    ((orientedPoints X).sum (orientedPoints X')).orientation.Preserves
      (orientedPoints (X.disjUnion X')).orientation (pointsUnion X X') := by
  refine (Manifold.Orientation.preserves_sum_iff _ _ _ _).2
    ⟨(Manifold.Orientation.preserves_ofOther_iff _ _ _).2 ?_,
      (Manifold.Orientation.preserves_ofOther_iff _ _ _).2 ?_⟩
  · exact (pointTags.isSignedMap_left X.toSubmanifold X'.toSubmanifold).isOrientationPreserving
      fun p => (incl_pointsUnion_inl p).symm
  · exact (pointTags.isSignedMap_right X.toSubmanifold X'.toSubmanifold).isOrientationPreserving
      fun p => (incl_pointsUnion_inr p).symm

variable (M : MooreBordism X Y) (N : MooreBordism X' Y')

/-- The slab of a disjoint union is the union of the tagged slabs. -/
theorem slabSet_disjUnion :
    slabSet (M.disjUnion N) =
      pointTags.prodId.left.toFun '' slabSet M ∪ pointTags.prodId.right.toFun '' slabSet N := by
  rw [slabSet, normalise_disjUnion]
  refine (union_inter_distrib_right _ _ _).trans
    (congrArg₂ (· ∪ ·) ((image_inter_preimage _ _ _).symm.trans rfl)
      ((image_inter_preimage _ _ _).symm.trans rfl))

/-- The slab of a disjoint union is the disjoint union of the slabs. -/
theorem exists_slabUnion :
    ∃ e : (Slab M ⊕ Slab N) ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Slab (M.disjUnion N),
      ∀ p : Slab M ⊕ Slab N, slabVal (e p) =
        Sum.elim (pointTags.prodId.left.toFun ∘ slabVal (M := M))
          (pointTags.prodId.right.toFun ∘ slabVal (M := N)) p :=
  exists_diffeomorph_of_range_eq
    (isSmoothDomain_tagged pointTags.prodId (isSmoothDomain_slabVal (M := M))
      (isSmoothDomain_slabVal (M := N)))
    (isSmoothDomain_slabVal (M := M.disjUnion N))
    ((range_tagged pointTags.prodId (slabVal (M := M)) (slabVal (M := N))).trans (by
      rw [show range (slabVal (M := M.disjUnion N)) = slabSet (M.disjUnion N) from
          Subtype.range_coe, slabSet_disjUnion,
        show range (slabVal (M := M)) = slabSet M from Subtype.range_coe,
        show range (slabVal (M := N)) = slabSet N from Subtype.range_coe]))

/-- The diffeomorphism of the disjoint union of two slabs with the slab of the disjoint union. -/
def slabUnion : (Slab M ⊕ Slab N) ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Slab (M.disjUnion N) :=
  (exists_slabUnion M N).choose

/-- The diffeomorphism on slabs attaches the first tag. -/
theorem slabVal_slabUnion_inl (z : Slab M) :
    slabVal (slabUnion M N (Sum.inl z)) = pointTags.prodId.left.toFun (slabVal z) :=
  (exists_slabUnion M N).choose_spec (Sum.inl z)

/-- The diffeomorphism on slabs attaches the second tag. -/
theorem slabVal_slabUnion_inr (z : Slab N) :
    slabVal (slabUnion M N (Sum.inr z)) = pointTags.prodId.right.toFun (slabVal z) :=
  (exists_slabUnion M N).choose_spec (Sum.inr z)

/-- Near the incoming end the diffeomorphism on slabs carries collars to collars. -/
theorem slabUnion_inCollar : ∃ η > (0 : ℝ),
    ∀ p : EuclideanHalfSpace 1 × ((pointManifold X).sum (pointManifold X')).carrier,
      p.1.1 0 < η → slabUnion M N (Manifold.sumCollar (slabInCollar M) (slabInCollar N) p) =
        slabInCollar (M.disjUnion N) (p.1, pointsUnion X X' p.2) := by
  obtain ⟨η₁, hη₁, h₁⟩ := (isCollarProfile_slab M).exists_eq
  obtain ⟨η₂, hη₂, h₂⟩ := (isCollarProfile_slab N).exists_eq
  obtain ⟨η, hη, h⟩ := (isCollarProfile_slab (M.disjUnion N)).exists_eq
  refine ⟨min η (min η₁ η₂), lt_min hη (lt_min hη₁ hη₂), fun ⟨r, x⟩ hr =>
    isSmoothDomain_slabVal.injective ?_⟩
  have h0 := halfLineCoord_nonneg r
  have he := h _ h0 (hr.trans_le (min_le_left _ _))
  rcases x with x | x
  · refine (slabVal_slabUnion_inl M N (slabInCollar M (r, x))).trans (Prod.ext ?_ ?_)
    · exact (h₁ _ h0 (hr.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).trans he.symm
    · exact (incl_pointsUnion_inl x).symm
  · refine (slabVal_slabUnion_inr M N (slabInCollar N (r, x))).trans (Prod.ext ?_ ?_)
    · exact (h₂ _ h0 (hr.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).trans he.symm
    · exact (incl_pointsUnion_inr x).symm

/-- Near the outgoing end the diffeomorphism on slabs carries collars to collars. -/
theorem slabUnion_outCollar : ∃ η > (0 : ℝ),
    ∀ p : EuclideanHalfSpace 1 × ((pointManifold Y).sum (pointManifold Y')).carrier,
      p.1.1 0 < η → slabUnion M N (Manifold.sumCollar (slabOutCollar M) (slabOutCollar N) p) =
        slabOutCollar (M.disjUnion N) (p.1, pointsUnion Y Y' p.2) := by
  obtain ⟨η₁, hη₁, h₁⟩ := (isCollarProfile_slab M).exists_eq
  obtain ⟨η₂, hη₂, h₂⟩ := (isCollarProfile_slab N).exists_eq
  obtain ⟨η, hη, h⟩ := (isCollarProfile_slab (M.disjUnion N)).exists_eq
  refine ⟨min η (min η₁ η₂), lt_min hη (lt_min hη₁ hη₂), fun ⟨r, x⟩ hr =>
    isSmoothDomain_slabVal.injective ?_⟩
  have h0 := halfLineCoord_nonneg r
  have he := h _ h0 (hr.trans_le (min_le_left _ _))
  rcases x with x | x
  · refine (slabVal_slabUnion_inl M N (slabOutCollar M (r, x))).trans (Prod.ext ?_ ?_)
    · exact congrArg (1 - ·)
        ((h₁ _ h0 (hr.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).trans he.symm)
    · exact (incl_pointsUnion_inl x).symm
  · refine (slabVal_slabUnion_inr M N (slabOutCollar N (r, x))).trans (Prod.ext ?_ ?_)
    · exact congrArg (1 - ·)
        ((h₂ _ h0 (hr.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).trans he.symm)
    · exact (incl_pointsUnion_inr x).symm

/-- The diffeomorphism on slabs preserves orientations. -/
theorem preserves_slabUnion {X X' Y Y' : BordismPoints ℤˣ} (M : MooreBordism X Y)
    (N : MooreBordism X' Y') :
    ((slabOrientation M).sum (slabOrientation N)).Preserves (slabOrientation (M.disjUnion N))
      (slabUnion M N) := by
  have hl : IsSignedMap pointTags.prodId.left.toFun (normalise M).toSubmanifold
      (normalise (M.disjUnion N)).toSubmanifold := by
    rw [normalise_disjUnion]
    exact pointTags.prodId.isSignedMap_left _ _
  have hr : IsSignedMap pointTags.prodId.right.toFun (normalise N).toSubmanifold
      (normalise (M.disjUnion N)).toSubmanifold := by
    rw [normalise_disjUnion]
    exact pointTags.prodId.isSignedMap_right _ _
  refine (Manifold.Orientation.preserves_sum_iff _ _ _ _).2 ⟨?_, ?_⟩
  · exact preserves_comap_domainMap contMDiff_slabPoint bijective_mfderiv_slabPoint
      contMDiff_slabPoint bijective_mfderiv_slabPoint
      ((slabUnion M N).contMDiff.comp ContMDiff.inl) hl fun z => slabVal_slabUnion_inl M N z
  · exact preserves_comap_domainMap contMDiff_slabPoint bijective_mfderiv_slabPoint
      contMDiff_slabPoint bijective_mfderiv_slabPoint
      ((slabUnion M N).contMDiff.comp ContMDiff.inr) hr fun z => slabVal_slabUnion_inr M N z

end Bridge.Bord2
