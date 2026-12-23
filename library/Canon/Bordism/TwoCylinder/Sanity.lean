/-
Tests for the cylinder over a collared bordism.
-/
import Canon.Bordism.TwoCylinder
import Canon.Bordism.TwoGluing
import Canon.Bordism.TwoMappingCylinder
import Canon.Bordism.Unoriented.TwoCylinder
import Canon.Bordism.Witnesses.SwapCylinder
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Bordism.CylinderStacking
import Canon.Lemmas.Bordism.SideCollar
import Canon.Lemmas.Bordism.TwoAddClosed
import Canon.Lemmas.Bordism.TwoCylinderUnit
import Canon.Lemmas.Bordism.TwoForget
import Canon.Lemmas.Checks.TwoBordism.CylinderCategory
import Canon.Lemmas.Manifold.CircleTimesSphere
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Bordism.FaceCollar

/-!
# Tests for `Canon.Bordism.TwoCylinder`

The cylinder over a bordism `S` from `M` to `N` is the product `[0, 1] × S`, a bordism from `S`
to `S`.

Faces: the source is `{0} × S` and the target is `{1} × S`, both parametrised by the same
points of `S`; the collar of the source is `(t, p) ↦ (t / (1 + 2 t), p)`, with image
`[0, 1/2) × S`, and the collar of the target is `(t, p) ↦ (1 - t / (1 + 2 t), p)`, with image
`(1/2, 1] × S`; the sides are `[0, 1] × ∂S`, through the collars of `S`, and the collars fit
together at the four corners for all values of the two half-line coordinates.

The manifold: its boundary is the union of `{0, 1} × S` and `[0, 1] × ∂S`; it has no points
exactly when `S` has none, and it is connected exactly when `S` is; its orientation is the
product of the standard orientation of the segment and the orientation of `S`.

The identity: the cylinder is equivalent to the mapping cylinder of the identity of `S`; over
two spheres it is not equivalent to the mapping cylinder of the exchange of the two spheres,
a bordism on the same manifold whose target is parametrised through the exchange; over a
connected bordism it is not equivalent to the cylinder with a closed manifold beside it; a path
joins each point of the source to the same point of the target.

The unit: two copies of the cylinder, stacked, make the cylinder, so that the class of the
cylinder, composed vertically with itself, is itself; for every diffeomorphism `ψ` of bordisms
from `S` to `T`, the class of the mapping cylinder of `ψ` is the vertical composite of the class
of the cylinder over `S` with it, and of it with the class of the cylinder over `T`.

The unit law in general: every bordism `W` from `S` to `T` is itself a vertical gluing of `W`
and the cylinder over `T`, and a vertical gluing of the cylinder over `S` and `W`; so every
class of bordisms from `S` to `T` is a vertical composite of itself with the class of the
cylinder over `T`, and of the class of the cylinder over `S` with itself.

The category: the bordisms from `M` to `N` and the classes of bordisms between them are a category,
whose composition is the vertical one and whose identities are the classes of the cylinders; no
other class is a unit.

Orientations forgotten, the cylinder is the cylinder `Unoriented.BordismB.TwoBordism.cylinder`
over the bordism under `S`.
-/

namespace BordismB.TwoCylinderSanity

open scoped Manifold ContDiff Topology CategoryTheory
open Set

variable {m : ℕ} {M N : ClosedOrientedManifold m} (S : BordismB M N)

/-! ### The source and the target -/

/-- The source face of the cylinder over `S` is `{0} × S`: the point `p` of `S` is the point
`(0, p)`. -/
theorem cylinder_sourceCollar_zero (p : S.carrier) :
    (show Set.Icc (0 : ℝ) 1 × S.carrier from
      (TwoBordism.cylinder S).sourceCollar (Manifold.halfLineMk 0, p)) = (⊥, p) :=
  Prod.ext (Subtype.ext ((cylinderInCollar_fst_eq_zero_iff _).2
    (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) rfl

/-- The target face of the cylinder over `S` is `{1} × S`: the point `p` of `S` is the point
`(1, p)`. -/
theorem cylinder_targetCollar_zero (p : S.carrier) :
    (show Set.Icc (0 : ℝ) 1 × S.carrier from
      (TwoBordism.cylinder S).targetCollar (Manifold.halfLineMk 0, p)) = (⊤, p) :=
  Prod.ext (Subtype.ext ((cylinderOutCollar_fst_eq_one_iff _).2
    (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) rfl

/-- The collar of the source at half-line coordinate `t` is at height `t / (1 + 2 t)`. -/
theorem cylinder_sourceCollar_fst (p : EuclideanHalfSpace 1 × S.carrier) :
    ((show Set.Icc (0 : ℝ) 1 × S.carrier from (TwoBordism.cylinder S).sourceCollar p).1 : ℝ) =
      Manifold.halfLineCoord p.1 / (1 + 2 * Manifold.halfLineCoord p.1) :=
  cylinderInCollar_fst p

/-- The collar of the target at half-line coordinate `t` is at height `1 - t / (1 + 2 t)`. -/
theorem cylinder_targetCollar_fst (p : EuclideanHalfSpace 1 × S.carrier) :
    ((show Set.Icc (0 : ℝ) 1 × S.carrier from (TwoBordism.cylinder S).targetCollar p).1 : ℝ) =
      1 - Manifold.halfLineCoord p.1 / (1 + 2 * Manifold.halfLineCoord p.1) :=
  cylinderOutCollar_fst p

/-- **A value.** The point of the collar of the source at depth `1/4` over the point `p` of `S` is
`(1/6, p)`: the source is at the bottom, not at the top. -/
theorem cylinder_sourceCollar_quarter (p : S.carrier) :
    (show Set.Icc (0 : ℝ) 1 × S.carrier from
      (TwoBordism.cylinder S).sourceCollar (Manifold.halfLineMk (1 / 4), p)) =
        (⟨1 / 6, by norm_num⟩, p) := by
  refine Prod.ext (Subtype.ext ((cylinder_sourceCollar_fst S _).trans ?_)) rfl
  rw [Manifold.halfLineCoord_mk_of_nonneg (by norm_num)]
  norm_num

/-- The collars of the source and of the target lie over the same point of `S`: the target is
parametrised by `S` as the source is, with no diffeomorphism of `S` in between. -/
theorem cylinder_collars_snd (p : EuclideanHalfSpace 1 × S.carrier) :
    (show Set.Icc (0 : ℝ) 1 × S.carrier from (TwoBordism.cylinder S).sourceCollar p).2 = p.2 ∧
      (show Set.Icc (0 : ℝ) 1 × S.carrier from (TwoBordism.cylinder S).targetCollar p).2 = p.2 :=
  ⟨rfl, rfl⟩

/-- The image of the collar of the source is `[0, 1/2) × S`. -/
theorem range_cylinder_sourceCollar :
    range (TwoBordism.cylinder S).sourceCollar =
      {q : Set.Icc (0 : ℝ) 1 × S.carrier | (q.1 : ℝ) < 1 / 2} :=
  range_cylinderInCollar

/-- The image of the collar of the target is `(1/2, 1] × S`. -/
theorem range_cylinder_targetCollar :
    range (TwoBordism.cylinder S).targetCollar =
      {q : Set.Icc (0 : ℝ) 1 × S.carrier | 1 / 2 < (q.1 : ℝ)} :=
  range_cylinderOutCollar

/-! ### The sides -/

/-- The collar of the side over `M` sends the point `(t, (u, x))` to `(u, S.inCollar (t, x))`:
the side is `[0, 1] × M`, inside `[0, 1] × S` through the collar of `M` in `S`. -/
theorem cylinder_inCollar (t : EuclideanHalfSpace 1) (u : Set.Icc (0 : ℝ) 1) (x : M.carrier) :
    (show Set.Icc (0 : ℝ) 1 × S.carrier from
      (TwoBordism.cylinder S).inCollar (t, (cylinderDiffeomorph M).symm (u, x))) =
        (u, S.inCollar (t, x)) :=
  rfl

/-- The collar of the side over `N` sends the point `(t, (u, y))` to `(u, S.outCollar (t, y))`. -/
theorem cylinder_outCollar (t : EuclideanHalfSpace 1) (u : Set.Icc (0 : ℝ) 1) (y : N.carrier) :
    (show Set.Icc (0 : ℝ) 1 × S.carrier from
      (TwoBordism.cylinder S).outCollar (t, (cylinderDiffeomorph N).symm (u, y))) =
        (u, S.outCollar (t, y)) :=
  rfl

/-- The side over `M` is the cylinder over the incoming end of `S`. -/
theorem image_cylinder_inCollar_zero :
    (TwoBordism.cylinder S).inCollar '' {p | p.1.1 0 = 0} =
      (univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ (S.inCollar '' {p | p.1.1 0 = 0}) :=
  image_sideCollar_comp (cylinderDiffeomorph M) S.inCollar

/-- The side over `N` is the cylinder over the outgoing end of `S`. -/
theorem image_cylinder_outCollar_zero :
    (TwoBordism.cylinder S).outCollar '' {p | p.1.1 0 = 0} =
      (univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ (S.outCollar '' {p | p.1.1 0 = 0}) :=
  image_sideCollar_comp (cylinderDiffeomorph N) S.outCollar

/-- The collars of the cylinder fit together at the corner over `M` at the source for all
values of the two half-line coordinates, not only near the corner. -/
theorem cylinder_sourceCollar_inCollar (s t : EuclideanHalfSpace 1) (x : M.carrier) :
    (TwoBordism.cylinder S).sourceCollar (s, S.inCollar (t, x)) =
      (TwoBordism.cylinder S).inCollar (t, (BordismB.cylinder M).inCollar (s, x)) :=
  rfl

/-- The collars of the cylinder fit together at the corner over `N` at the target for all
values of the two half-line coordinates. -/
theorem cylinder_targetCollar_outCollar (s t : EuclideanHalfSpace 1) (y : N.carrier) :
    (TwoBordism.cylinder S).targetCollar (s, S.outCollar (t, y)) =
      (TwoBordism.cylinder S).outCollar (t, (BordismB.cylinder N).outCollar (s, y)) :=
  rfl

/-! ### The manifold -/

/-- The boundary of the cylinder over `S` is the union of `[0, 1] × ∂S` and `{0, 1} × S`. -/
theorem boundary_cylinder :
    ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary (TwoBordism.cylinder S).carrier =
      (univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ (𝓡∂ (m + 1)).boundary S.carrier ∪
        ({⊥, ⊤} : Set (Set.Icc (0 : ℝ) 1)) ×ˢ (univ : Set S.carrier) := by
  show ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary (Set.Icc (0 : ℝ) 1 × S.carrier) = _
  rw [ModelWithCorners.boundary_prod, boundary_Icc]
  rfl

/-- The cylinder over `S` has no points exactly when `S` has none. -/
theorem isEmpty_cylinder_iff :
    IsEmpty (TwoBordism.cylinder S).carrier ↔ IsEmpty S.carrier := by
  show IsEmpty (Set.Icc (0 : ℝ) 1 × S.carrier) ↔ _
  rw [isEmpty_prod]
  exact or_iff_right fun h => h.false ⊥

/-- The cylinder over `S` is connected exactly when `S` is. -/
theorem connectedSpace_cylinder_iff :
    ConnectedSpace (TwoBordism.cylinder S).carrier ↔ ConnectedSpace S.carrier := by
  show ConnectedSpace (Set.Icc (0 : ℝ) 1 × S.carrier) ↔ _
  constructor
  · intro h
    exact (Prod.snd_surjective : Function.Surjective
      (Prod.snd : Set.Icc (0 : ℝ) 1 × S.carrier → S.carrier)).connectedSpace continuous_snd
  · intro h
    infer_instance

/-- The orientation of the cylinder is the product of the standard orientation of the segment
and the orientation of `S`: the identity of `[0, 1] × S` preserves orientation. -/
theorem preserves_id_cylinder :
    ((Manifold.Orientation.icc 0 1).prod S.orientation).Preserves
      (TwoBordism.cylinder S).orientation (id : Set.Icc (0 : ℝ) 1 × S.carrier → _) :=
  Manifold.Orientation.Preserves.id _

/-! ### The identity -/

/-- The cylinder is equivalent to the mapping cylinder of the identity, by the identity. -/
theorem cylinder_equiv_mappingCylinder_refl :
    (TwoBordism.cylinder S).Equiv
      (TwoBordism.mappingCylinder (S := S) (T := S) (Diffeomorph.refl _ _ _)
        (Manifold.Orientation.Preserves.id _) ⟨1, one_pos, fun _ _ => rfl⟩
        ⟨1, one_pos, fun _ _ => rfl⟩) :=
  ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, 1, one_pos,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Not every bordism from a bordism to itself on the manifold `[0, 1] × S` is the cylinder:
over two spheres, the mapping cylinder of the exchange of the two spheres is not equivalent to
it. -/
theorem not_equiv_cylinder_swapCylinder (k : ℕ) :
    ¬ (TwoBordism.cylinder ((sphere k).sum (sphere k))).Equiv
      (TwoBordism.swapCylinder (sphere k)) :=
  TwoBordism.not_equiv_cylinder_swapCylinder (sphere k)

/-- Not every bordism from `S` to `S` which contains the cylinder is the cylinder: over a
connected bordism `S`, the cylinder with a closed manifold beside it, here the product of the
circle and a sphere, is not equivalent to the cylinder, which is connected. -/
theorem not_equiv_cylinder_addClosed [ConnectedSpace S.carrier] :
    ¬ (TwoBordism.cylinder S).Equiv
      ((TwoBordism.cylinder S).addClosed (Manifold.CircleTimesSphere m)
        (Manifold.CircleTimesSphere.orientation m)) := by
  rintro ⟨ψ, -⟩
  have h1 : ConnectedSpace (TwoBordism.cylinder S).carrier :=
    (connectedSpace_cylinder_iff S).2 inferInstance
  have h2 : ConnectedSpace
      ((TwoBordism.cylinder S).carrier ⊕ Manifold.CircleTimesSphere m) :=
    ψ.surjective.connectedSpace ψ.continuous
  have h : IsClopen (range (Sum.inl :
      (TwoBordism.cylinder S).carrier → (TwoBordism.cylinder S).carrier ⊕
        Manifold.CircleTimesSphere m)) := ⟨isClosed_range_inl, isOpen_range_inl⟩
  rcases isClopen_iff.1 h with h0 | h1
  · exact (range_nonempty _).ne_empty h0
  · obtain ⟨w, hw⟩ := h1.ge (mem_univ (Sum.inr (Classical.arbitrary
      (Manifold.CircleTimesSphere m))))
    exact Sum.inl_ne_inr hw

/-- A point of `S` in the source and the same point of `S` in the target are joined by a path in
the cylinder. A bordism from `S` to `S` whose target is read through an exchange of two components
of `S` has no such paths. -/
theorem joined_sourceCollar_targetCollar (p : S.carrier) :
    Joined ((TwoBordism.cylinder S).sourceCollar (Manifold.halfLineMk 0, p))
      ((TwoBordism.cylinder S).targetCollar (Manifold.halfLineMk 0, p)) :=
  ⟨{ toFun := fun u => ((u, p) : Set.Icc (0 : ℝ) 1 × S.carrier)
     continuous_toFun := (Continuous.prodMk_left p : Continuous fun u : Set.Icc (0 : ℝ) 1 => (u, p))
     source' := (cylinder_sourceCollar_zero S p).symm
     target' := (cylinder_targetCollar_zero S p).symm }⟩

/-! ### The unit -/

/-- Two copies of the cylinder over `S`, stacked, make the cylinder over `S`: the cylinder is a
vertical gluing of two copies of itself along `S`, the first copy below the seam and the second
above, as an identity for the vertical composition must be. -/
theorem exists_isVerticalGluing_cylinder :
    ∃ j₁ j₂ : (TwoBordism.cylinder S).carrier → (TwoBordism.cylinder S).carrier,
      TwoBordism.IsVerticalGluing (TwoBordism.cylinder S) (TwoBordism.cylinder S)
        (TwoBordism.cylinder S) j₁ j₂ := by
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨k₁, k₂, h⟩ := hβ.exists_isStacking
  exact ⟨stackMap k₁ S.carrier, stackMap k₂ S.carrier,
    ⟨⟨continuous_stackMap h.contDiff_left.continuous _,
        continuous_stackMap h.contDiff_right.continuous _⟩,
      ⟨h.injective_stackMap_left hβ, h.injective_stackMap_right hβ⟩,
      ⟨h.range_stackMap_union hβ, h.stackMap_eq_stackMap_iff hβ⟩,
      fun _ ha => ⟨h.isLocalDiffeomorphAt_stackMap_left hβ
          (fst_lt_one_of_notMem_image_cylinderOutCollar ha),
        h.preservesAt_stackMap_left hβ S.orientation
          (fst_lt_one_of_notMem_image_cylinderOutCollar ha)⟩,
      fun _ hb => ⟨h.isLocalDiffeomorphAt_stackMap_right hβ
          (fst_pos_of_notMem_image_cylinderInCollar hb),
        h.preservesAt_stackMap_right hβ S.orientation
          (fst_pos_of_notMem_image_cylinderInCollar hb)⟩,
      h.isLocalDiffeomorphAt_stackMap_bicollar hβ,
      TwoBordism.isFaceCollar_targetCollar _, TwoBordism.isFaceCollar_sourceCollar _⟩,
    ⟨1 / 14, by norm_num, fun p hp => h.stackMap_left_cylinderInCollar hβ p hp⟩,
    ⟨1 / 14, by norm_num, fun p hp => h.stackMap_right_cylinderOutCollar hβ p hp⟩,
    fun u => Set.projIcc 0 1 zero_le_one (k₁ u), fun u => Set.projIcc 0 1 zero_le_one (k₂ u), 1,
    one_pos, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ => ⟨rfl, rfl⟩⟩

/-- The class of the cylinder over `S`, composed vertically with itself, is itself. -/
theorem isVComp_mk_cylinder :
    TwoBordism.Class.IsVComp (TwoBordism.Class.mk (TwoBordism.cylinder S))
      (TwoBordism.Class.mk (TwoBordism.cylinder S))
      (TwoBordism.Class.mk (TwoBordism.cylinder S)) := by
  obtain ⟨j₁, j₂, h⟩ := exists_isVerticalGluing_cylinder S
  exact ⟨_, _, _, j₁, j₂, rfl, rfl, rfl, h⟩

variable {T : BordismB M N} (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
  (hψ : S.orientation.Preserves T.orientation ψ)
  (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
    ψ (S.inCollar p) = T.inCollar p)
  (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
    ψ (S.outCollar p) = T.outCollar p)

/-- The cylinder is a unit on the left of every mapping cylinder: for an orientation-preserving
diffeomorphism `ψ : S ≃ T` of bordisms, the class of the mapping cylinder of `ψ` is a vertical
composite of the class of the cylinder over `S`, below, and the class of the mapping cylinder,
above. -/
theorem isVComp_mk_cylinder_mk_mappingCylinder :
    TwoBordism.Class.IsVComp (TwoBordism.Class.mk (TwoBordism.cylinder S))
      (TwoBordism.Class.mk (TwoBordism.mappingCylinder ψ hψ hin hout))
      (TwoBordism.Class.mk (TwoBordism.mappingCylinder ψ hψ hin hout)) := by
  obtain ⟨j₁, j₂, h, hs, ⟨ε, hε, ht⟩, hside⟩ := exists_isVerticalGluing_cylinder S
  exact ⟨TwoBordism.cylinder S, TwoBordism.mappingCylinder ψ hψ hin hout,
    TwoBordism.mappingCylinder ψ hψ hin hout, j₁, j₂, rfl, rfl, rfl, h, hs,
    ⟨ε, hε, fun p hp => ht (p.1, ψ.symm p.2) hp⟩, hside⟩

/-- The cylinder over `T` whose source `{0} × T` is read from `S` through a diffeomorphism
`ψ : S ≃ T` is equivalent to the mapping cylinder of `ψ`, the cylinder over `S` whose target is
read from `T` through `ψ`, by the diffeomorphism `(u, q) ↦ (u, ψ⁻¹ q)`. -/
theorem relabelSource_cylinder_equiv_mappingCylinder :
    ((TwoBordism.cylinder T).relabelSource ψ hψ hin hout).Equiv
      (TwoBordism.mappingCylinder ψ hψ hin hout) := by
  obtain ⟨ε₁, hε₁, hin'⟩ := hin
  obtain ⟨ε₂, hε₂, hout'⟩ := hout
  have hψs : T.orientation.Preserves S.orientation ψ.symm :=
    hψ.of_inverse ψ.apply_symm_apply (ψ.mdifferentiable (by simp))
      (ψ.symm.mdifferentiable (by simp))
  refine ⟨(Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr ψ.symm,
    Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id _) hψs
      mdifferentiable_id (ψ.symm.mdifferentiable (by simp)),
    min ε₁ ε₂, lt_min hε₁ hε₂, fun p _ => ?_, fun p _ => rfl, fun p hp => ?_, fun p hp => ?_⟩
  · exact Prod.ext rfl (ψ.symm_apply_apply p.2)
  · refine Prod.ext rfl ?_
    show ψ.symm (T.inCollar (p.1, ((cylinderDiffeomorph M) p.2).2)) = _
    rw [← hin' (p.1, ((cylinderDiffeomorph M) p.2).2) (lt_of_lt_of_le hp (min_le_left _ _)),
      ψ.symm_apply_apply]
    rfl
  · refine Prod.ext rfl ?_
    show ψ.symm (T.outCollar (p.1, ((cylinderDiffeomorph N) p.2).2)) = _
    rw [← hout' (p.1, ((cylinderDiffeomorph N) p.2).2) (lt_of_lt_of_le hp (min_le_right _ _)),
      ψ.symm_apply_apply]
    rfl

/-- The cylinder is a unit on the right of every mapping cylinder: for an
orientation-preserving diffeomorphism `ψ : S ≃ T` of bordisms, the class of the mapping cylinder
of `ψ` is a vertical composite of itself, below, and the class of the cylinder over `T`,
above. -/
theorem isVComp_mk_mappingCylinder_mk_cylinder :
    TwoBordism.Class.IsVComp (TwoBordism.Class.mk (TwoBordism.mappingCylinder ψ hψ hin hout))
      (TwoBordism.Class.mk (TwoBordism.cylinder T))
      (TwoBordism.Class.mk (TwoBordism.mappingCylinder ψ hψ hin hout)) := by
  obtain ⟨j₁, j₂, h, ⟨ε, hε, hs⟩, ht, hside⟩ := exists_isVerticalGluing_cylinder T
  have e := TwoBordism.Class.mk_eq_mk_iff.2
    (relabelSource_cylinder_equiv_mappingCylinder S ψ hψ hin hout)
  exact ⟨(TwoBordism.cylinder T).relabelSource ψ hψ hin hout, TwoBordism.cylinder T,
    (TwoBordism.cylinder T).relabelSource ψ hψ hin hout, j₁, j₂, e, rfl, e, h,
    ⟨ε, hε, fun p hp => hs (p.1, ψ p.2) hp⟩, ht, hside⟩

/-! ### The unit law in general -/

/-- Gluing the cylinder over the target to a bordism gives the bordism back: every bordism `W`
from `S` to `T` is a vertical gluing of `W`, below, and the cylinder over `T`, above. -/
theorem exists_isVerticalGluing_cylinder_right (W : TwoBordism S T) :
    ∃ (j₁ : W.carrier → W.carrier) (j₂ : (TwoBordism.cylinder T).carrier → W.carrier),
      TwoBordism.IsVerticalGluing W (TwoBordism.cylinder T) W j₁ j₂ :=
  W.exists_isVerticalGluing_cylinder_right

/-- Gluing the cylinder over the source to a bordism gives the bordism back: every bordism `W`
from `S` to `T` is a vertical gluing of the cylinder over `S`, below, and `W`, above. -/
theorem exists_isVerticalGluing_cylinder_left (W : TwoBordism S T) :
    ∃ (j₁ : (TwoBordism.cylinder S).carrier → W.carrier) (j₂ : W.carrier → W.carrier),
      TwoBordism.IsVerticalGluing (TwoBordism.cylinder S) W W j₁ j₂ :=
  W.exists_isVerticalGluing_cylinder_left

/-- **The cylinder is a unit on the right.**  Every class of bordisms from `S` to `T` is a
vertical composite of itself, below, and the class of the cylinder over `T`, above. -/
theorem isVComp_cylinder_right (a : TwoBordism.Class S T) :
    TwoBordism.Class.IsVComp a (TwoBordism.Class.mk (TwoBordism.cylinder T)) a := by
  obtain ⟨W, rfl⟩ := a.exists_rep
  obtain ⟨j₁, j₂, h⟩ := W.exists_isVerticalGluing_cylinder_right
  exact ⟨W, TwoBordism.cylinder T, W, j₁, j₂, rfl, rfl, rfl, h⟩

/-- **The cylinder is a unit on the left.**  Every class of bordisms from `S` to `T` is a
vertical composite of the class of the cylinder over `S`, below, and itself, above. -/
theorem isVComp_cylinder_left (a : TwoBordism.Class S T) :
    TwoBordism.Class.IsVComp (TwoBordism.Class.mk (TwoBordism.cylinder S)) a a := by
  obtain ⟨W, rfl⟩ := a.exists_rep
  obtain ⟨j₁, j₂, h⟩ := W.exists_isVerticalGluing_cylinder_left
  exact ⟨TwoBordism.cylinder S, W, W, j₁, j₂, rfl, rfl, rfl, h⟩

/-! ### The category -/

/-- **The category of bordisms from `M` to `N`.**  Its morphisms are the classes of bordisms between
them, the composite of two classes is their one vertical composite, and the identity of `S` is the
class of the cylinder over `S`. -/
theorem exists_category_id_eq_mk_cylinder (M N : ClosedOrientedManifold m) :
    ∃ (_ : CategoryTheory.Category.{1} (BordismB M N))
      (e : ∀ S T : BordismB M N, (S ⟶ T) ≃ TwoBordism.Class S T),
      (∀ S, e S S (𝟙 S) = TwoBordism.Class.mk (TwoBordism.cylinder S)) ∧
        ∀ {S T U : BordismB M N} (f : S ⟶ T) (g : T ⟶ U) (c : TwoBordism.Class S U),
          TwoBordism.Class.IsVComp (e S T f) (e T U g) c ↔ c = e S U (f ≫ g) :=
  Checks.exists_category_id_eq_mk_cylinder M N

/-- **The unit is unique.**  A class of bordisms from `S` to `S` whose vertical composite with every
class that starts at `S` is this class is the class of the cylinder over `S`. -/
theorem eq_mk_cylinder_of_isVComp {a : TwoBordism.Class S S}
    (h : ∀ (T : BordismB M N) (b : TwoBordism.Class S T), TwoBordism.Class.IsVComp a b b) :
    a = TwoBordism.Class.mk (TwoBordism.cylinder S) :=
  Checks.eq_mk_cylinder_of_isVComp h

/-! ### The cylinder without orientations -/

/-- With the orientations forgotten, the cylinder over an oriented bordism is the cylinder over
the bordism under it, end for end and collar for collar: the identity 2-morphism of an oriented
bordism lies over the identity 2-morphism of the bordism under it. -/
theorem forget_cylinder :
    (TwoBordism.cylinder S).forget = Unoriented.BordismB.TwoBordism.cylinder S.forget :=
  rfl

end BordismB.TwoCylinderSanity
