/-
Tests for the cylinder over a collared bordism.
-/
import Canon.Bordism.TwoCylinder
import Canon.Bordism.Unoriented.CobBicat
import Canon.Bordism.Unoriented.TwoCylinder
import Canon.Bordism.Unoriented.TwoGluing
import Canon.Bordism.Unoriented.TwoMappingCylinder
import Canon.Bordism.Unoriented.Witnesses.Circle
import Canon.Bordism.Unoriented.Witnesses.Interval
import Canon.Bordism.Unoriented.Witnesses.SwapCylinder
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Bordism.SideCollar
import Canon.Lemmas.Bordism.TwoForget
import Canon.Lemmas.Bordism.Unoriented.TwoAddClosed
import Canon.Lemmas.Bordism.Unoriented.TwoCylinderGluing
import Canon.Lemmas.Bordism.Unoriented.TwoCylinderUnit
import Canon.Lemmas.Bordism.Unoriented.TwoMappingCylinderGluing
import Canon.Lemmas.Bordism.Unoriented.TwoVGlueSegments
import Canon.Lemmas.Manifold.CircleTimesSphere
import Canon.Lemmas.Manifold.HalfLine

/-!
# Tests for `Canon.Bordism.Unoriented.TwoCylinder`

The cylinder over a bordism `S` from `M` to `N` is the product `[0, 1] × S`, a bordism from `S`
to `S`.

Faces: the source is `{0} × S` and the target is `{1} × S`, both parametrised by the same
points of `S`; the collar of the source is `(t, p) ↦ (t / (1 + 2 t), p)`, with image
`[0, 1/2) × S`, and the collar of the target is `(t, p) ↦ (1 - t / (1 + 2 t), p)`, with image
`(1/2, 1] × S`; the sides are `[0, 1] × ∂S`, through the collars of `S`, and the collars fit
together at the four corners for all values of the two half-line coordinates.

The manifold: its boundary is the union of `{0, 1} × S` and `[0, 1] × ∂S`; it has no points
exactly when `S` has none, and it is connected exactly when `S` is.

The identity: the cylinder is equivalent to the mapping cylinder of the identity of `S`; over
two copies of a closed manifold with a point it is not equivalent to the mapping cylinder of the
exchange of the two copies, a bordism on the same manifold whose target is parametrised through
the exchange; over a connected bordism it is not equivalent to the cylinder with a closed
manifold beside it; two copies of the cylinder, stacked, make the cylinder again, as an identity
for the vertical composition must; for every diffeomorphism `ψ` of bordisms from `S` to `T`, the
class of the mapping cylinder of `ψ` is the vertical composite of the class of the cylinder over
`S` with it, and of it with the class of the cylinder over `T`.

The unit law in general: every bordism `W` from `S` to `T` is itself a vertical gluing of `W`
and the cylinder over `T`, and a vertical gluing of the cylinder over `S` and `W`.  So, for every
identification of two stacked segments with one, the vertical composite of a class with the
class of the cylinder over its target, and of the class of the cylinder over its source with
it, is the class itself and nothing else; and a class from `S` to `S` whose composite with the
class of the cylinder is the class of the cylinder is the class of the cylinder.  In terms of faces alone: two copies cover
the cylinder, meeting exactly at the common face and keeping the two outer faces.

The category and the bicategory: the class of the cylinder over a bordism is its identity in the
category of classes under vertical composition, and whiskering by the bordism in the bordism
bicategory is gluing sideways with this class.

The oriented cylinder: the cylinder `BordismB.TwoBordism.cylinder` over an oriented bordism
lies over this one, the cylinder over the bordism under it.
-/

namespace Unoriented.BordismB.TwoCylinderSanity

open scoped Manifold ContDiff Topology
open Set _root_.BordismB

variable {m : ℕ} {M N : ClosedManifold m} (S : BordismB M N)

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
      (TwoBordism.cylinder S).inCollar (t, (Unoriented.BordismB.cylinder M).inCollar (s, x)) :=
  rfl

/-- The collars of the cylinder fit together at the corner over `N` at the target for all
values of the two half-line coordinates. -/
theorem cylinder_targetCollar_outCollar (s t : EuclideanHalfSpace 1) (y : N.carrier) :
    (TwoBordism.cylinder S).targetCollar (s, S.outCollar (t, y)) =
      (TwoBordism.cylinder S).outCollar (t, (Unoriented.BordismB.cylinder N).outCollar (s, y)) :=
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

/-! ### The identity -/

/-- The cylinder is equivalent to the mapping cylinder of the identity, by the identity. -/
theorem cylinder_equiv_mappingCylinder_refl :
    (TwoBordism.cylinder S).Equiv
      (TwoBordism.mappingCylinder (S := S) (T := S) (Diffeomorph.refl _ _ _)
        ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩) :=
  ⟨Diffeomorph.refl _ _ _, 1, one_pos, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl⟩

/-- Not every bordism from a bordism to itself on the manifold `[0, 1] × S` is the cylinder:
over two copies of a closed manifold with a point, the mapping cylinder of the exchange of the
two copies is not equivalent to it. -/
theorem not_equiv_cylinder_swapCylinder {M N : ClosedManifold m} (S : BordismB M N)
    [IsEmpty M.carrier] [IsEmpty N.carrier] [Nonempty S.carrier] :
    ¬ (TwoBordism.cylinder (S.sum S)).Equiv (TwoBordism.swapCylinder S) :=
  TwoBordism.not_equiv_cylinder_swapCylinder S

/-- Over two circles the mapping cylinder of the exchange of the two circles, a bordism on the
manifold of the cylinder, is not equivalent to the cylinder. -/
theorem not_equiv_cylinder_swapCylinder_circleBordism :
    ¬ (TwoBordism.cylinder (circleBordism.sum circleBordism)).Equiv
      (TwoBordism.swapCylinder circleBordism) :=
  haveI := nonempty_circleBordism
  TwoBordism.not_equiv_cylinder_swapCylinder circleBordism

/-- The cylinder over the interval, a bordism from the point to the point, is the square
`[0, 1] × [0, 1]`: it has points and it is connected. -/
theorem cylinder_interval :
    Nonempty (TwoBordism.cylinder interval).carrier ∧
      ConnectedSpace (TwoBordism.cylinder interval).carrier := by
  have h1 : Nonempty interval.carrier := ⟨(⊥ : Set.Icc (0 : ℝ) 1)⟩
  have h2 : ConnectedSpace interval.carrier :=
    inferInstanceAs (ConnectedSpace (Set.Icc (0 : ℝ) 1))
  exact ⟨not_isEmpty_iff.1 fun h => ((isEmpty_cylinder_iff interval).1 h).false h1.some,
    (connectedSpace_cylinder_iff interval).2 h2⟩

/-- Not every bordism from `S` to `S` which contains the cylinder is the cylinder: over a
connected bordism `S`, the cylinder with a closed manifold beside it, here the product of the
circle and a sphere, is not equivalent to the cylinder, which is connected. -/
theorem not_equiv_cylinder_addClosed [ConnectedSpace S.carrier] :
    ¬ (TwoBordism.cylinder S).Equiv
      ((TwoBordism.cylinder S).addClosed (Manifold.CircleTimesSphere m)) := by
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

/-- Two copies of the cylinder over `S`, stacked, make the cylinder over `S`: the cylinder is a
vertical gluing of two copies of itself, the first copy below the seam and the second above, as
an identity for the vertical composition must be, for some identification of two stacked
segments with one. -/
theorem exists_isVGluing_cylinder {M N : ClosedManifold m} (S : BordismB M N) :
    ∃ (k₁ k₂ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
      (j₁ j₂ : (TwoBordism.cylinder S).carrier → (TwoBordism.cylinder S).carrier),
      TwoBordism.IsVGluing k₁ k₂ (TwoBordism.cylinder S) (TwoBordism.cylinder S)
        (TwoBordism.cylinder S) j₁ j₂ := by
  obtain ⟨σ, hσ⟩ := exists_isCollarShift
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  exact ⟨stackLower σ, stackUpper β, Prod.map (stackLower σ) id, Prod.map (stackUpper β) id,
    ⟨continuous_prodMap_stackLower (𝓡∂ (m + 1)) hσ, continuous_prodMap_stackUpper hβ⟩,
    ⟨injective_prodMap_stackLower hσ, injective_prodMap_stackUpper hβ⟩,
    ⟨range_prodMap_stackLower_union hσ hβ, prodMap_stackLower_eq_prodMap_stackUpper_iff hσ hβ⟩,
    fun _ hw => isLocalDiffeomorphAt_prodMap_stackLower (𝓡∂ (m + 1)) hσ hw,
    fun _ hw => isLocalDiffeomorphAt_prodMap_stackUpper (𝓡∂ (m + 1)) hβ hw,
    isLocalDiffeomorphAt_stackBicollar (𝓡∂ (m + 1)) hσ hβ,
    ⟨1, one_pos, fun p _ => prodMap_stackLower_cylinderInCollar σ p⟩,
    ⟨1 / 14, by norm_num, fun p hp => prodMap_stackUpper_cylinderOutCollar hβ p hp.le⟩,
    isGluing_cylinder_stack M hσ hβ, isGluing_cylinder_stack N hσ hβ,
    1, one_pos, fun p _ => TwoBordism.prodMap_cylinder_inCollar S (stackLower σ) p,
    fun p _ => TwoBordism.prodMap_cylinder_inCollar S (stackUpper β) p,
    fun p _ => TwoBordism.prodMap_cylinder_outCollar S (stackLower σ) p,
    fun p _ => TwoBordism.prodMap_cylinder_outCollar S (stackUpper β) p⟩

/-- The cylinder is idempotent under stacking, seen on faces: two copies of it cover it, meet
exactly where the target of the first is the source of the second, and keep the source of the
first and the target of the second. -/
theorem exists_stack_cylinder {M N : ClosedManifold m} (S : BordismB M N) :
    ∃ j₁ j₂ : (TwoBordism.cylinder S).carrier → (TwoBordism.cylinder S).carrier,
      (Continuous j₁ ∧ Continuous j₂) ∧ range j₁ ∪ range j₂ = univ ∧
      (∀ w₁ w₂, j₁ w₁ = j₂ w₂ ↔ ∃ q : S.carrier,
        w₁ = (TwoBordism.cylinder S).targetCollar (Manifold.halfLineMk 0, q) ∧
          w₂ = (TwoBordism.cylinder S).sourceCollar (Manifold.halfLineMk 0, q)) ∧
      (∀ q : S.carrier, j₁ ((TwoBordism.cylinder S).sourceCollar (Manifold.halfLineMk 0, q)) =
        (TwoBordism.cylinder S).sourceCollar (Manifold.halfLineMk 0, q)) ∧
      ∀ q : S.carrier, j₂ ((TwoBordism.cylinder S).targetCollar (Manifold.halfLineMk 0, q)) =
        (TwoBordism.cylinder S).targetCollar (Manifold.halfLineMk 0, q) := by
  obtain ⟨k₁, k₂, j₁, j₂, hc, -, ⟨hun, hiff⟩, -, -, -, ⟨ε, hε, hs⟩, ⟨δ, hδ, ht⟩, -⟩ :=
    exists_isVGluing_cylinder S
  refine ⟨j₁, j₂, hc, hun, hiff, fun q => hs _ ?_, fun q => ht _ ?_⟩
  · exact (Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε
  · exact (Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hδ

variable {T : BordismB M N} (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
  (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
    ψ (S.inCollar p) = T.inCollar p)
  (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
    ψ (S.outCollar p) = T.outCollar p)

/-- The cylinder is a unit on the left of every mapping cylinder: for a diffeomorphism
`ψ : S ≃ T` of bordisms, the class of the mapping cylinder of `ψ` is the vertical composite of
the class of the cylinder over `S`, below, and the class of the mapping cylinder, above, for
some identification of two stacked segments with one. -/
theorem isVComp_mk_cylinder_mk_mappingCylinder :
    ∃ k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1,
      TwoBordism.Class.IsVComp k₁ k₂ (TwoBordism.Class.mk (TwoBordism.cylinder S))
        (TwoBordism.Class.mk (TwoBordism.mappingCylinder ψ hin hout))
        (TwoBordism.Class.mk (TwoBordism.mappingCylinder ψ hin hout)) := by
  obtain ⟨σ, hσ⟩ := exists_isCollarShift
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  exact ⟨_, _, _, _, _, _, _,
    (TwoBordism.Class.mk_eq_mk_iff.2 (cylinder_equiv_mappingCylinder_refl S)).symm, rfl, rfl,
    TwoBordism.isVGluing_mappingCylinder_stack (Diffeomorph.refl _ _ _)
      ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩ ψ hin hout hin hout hσ hβ⟩

/-- The cylinder is a unit on the right of every mapping cylinder: for a diffeomorphism
`ψ : S ≃ T` of bordisms, the class of the mapping cylinder of `ψ` is the vertical composite of
itself, below, and the class of the cylinder over `T`, above, for some identification of two
stacked segments with one. -/
theorem isVComp_mk_mappingCylinder_mk_cylinder :
    ∃ k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1,
      TwoBordism.Class.IsVComp k₁ k₂
        (TwoBordism.Class.mk (TwoBordism.mappingCylinder ψ hin hout))
        (TwoBordism.Class.mk (TwoBordism.cylinder T))
        (TwoBordism.Class.mk (TwoBordism.mappingCylinder ψ hin hout)) := by
  obtain ⟨σ, hσ⟩ := exists_isCollarShift
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  exact ⟨_, _, _, _, _, _, _, rfl,
    (TwoBordism.Class.mk_eq_mk_iff.2 (cylinder_equiv_mappingCylinder_refl T)).symm, rfl,
    TwoBordism.isVGluing_mappingCylinder_stack ψ hin hout (Diffeomorph.refl _ _ _)
      ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩ hin hout hσ hβ⟩

/-! ### The unit law in general -/

/-- Gluing the cylinder over the target to a bordism gives the bordism back: every bordism `W`
from `S` to `T` is a vertical gluing of `W`, below, and the cylinder over `T`, above, for some
identification of two stacked segments with one. -/
theorem exists_isVGluing_cylinder_right (W : TwoBordism S T) :
    ∃ (k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (j₁ : W.carrier → W.carrier)
      (j₂ : (TwoBordism.cylinder T).carrier → W.carrier),
      TwoBordism.IsVGluing k₁ k₂ W (TwoBordism.cylinder T) W j₁ j₂ := by
  obtain ⟨δ, hδ, h⟩ := W.exists_isVGluing_cylinder_right
  obtain ⟨Φ, hmono, hΦ0, hΦR⟩ := Manifold.exists_diffeomorph_shift_eq_id (a := 1) one_pos
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  exact ⟨_, _, _, _, h δ hδ le_rfl Φ hmono hΦ0 (1 + 2) hΦR β hβ⟩

/-- Gluing the cylinder over the source to a bordism gives the bordism back: every bordism `W`
from `S` to `T` is a vertical gluing of the cylinder over `S`, below, and `W`, above, for some
identification of two stacked segments with one. -/
theorem exists_isVGluing_cylinder_left (W : TwoBordism S T) :
    ∃ (k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (j₁ : (TwoBordism.cylinder S).carrier → W.carrier)
      (j₂ : W.carrier → W.carrier),
      TwoBordism.IsVGluing k₁ k₂ (TwoBordism.cylinder S) W W j₁ j₂ := by
  obtain ⟨δ, hδ, h⟩ := W.exists_isVGluing_cylinder_left
  obtain ⟨Φ, hmono, hΦ0, hΦR⟩ := Manifold.exists_diffeomorph_shift_eq_id (a := 1) one_pos
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  exact ⟨_, _, _, _, h δ hδ le_rfl Φ hmono hΦ0 (1 + 2) hΦR β hβ⟩

variable {k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
  (hM : IsGluing (BordismB.cylinder M) (BordismB.cylinder M) (BordismB.cylinder M)
    (cylinderMap M k₁) (cylinderMap M k₂))
  (hN : IsGluing (BordismB.cylinder N) (BordismB.cylinder N) (BordismB.cylinder N)
    (cylinderMap N k₁) (cylinderMap N k₂))

include hM hN

/-- **The cylinder is a unit on the right.**  For every identification `k₁`, `k₂` of two
stacked segments with one, every class of bordisms from `S` to `T` is the vertical composite of
itself, below, and the class of the cylinder over `T`, above. -/
theorem isVComp_cylinder_right (a : TwoBordism.Class S T) :
    TwoBordism.Class.IsVComp k₁ k₂ a (TwoBordism.Class.mk (TwoBordism.cylinder T)) a := by
  obtain ⟨W, rfl⟩ := a.exists_rep
  obtain ⟨k₁', k₂', j₁, j₂, h⟩ := exists_isVGluing_cylinder_right S W
  exact TwoBordism.Class.IsVComp.of_segments ⟨W, _, W, j₁, j₂, rfl, rfl, rfl, h⟩ hM hN

/-- **The cylinder is a unit on the left.**  For every identification `k₁`, `k₂` of two stacked
segments with one, every class of bordisms from `S` to `T` is the vertical composite of the
class of the cylinder over `S`, below, and itself, above. -/
theorem isVComp_cylinder_left (a : TwoBordism.Class S T) :
    TwoBordism.Class.IsVComp k₁ k₂ (TwoBordism.Class.mk (TwoBordism.cylinder S)) a a := by
  obtain ⟨W, rfl⟩ := a.exists_rep
  obtain ⟨k₁', k₂', j₁, j₂, h⟩ := exists_isVGluing_cylinder_left S W
  exact TwoBordism.Class.IsVComp.of_segments ⟨_, W, W, j₁, j₂, rfl, rfl, rfl, h⟩ hM hN

/-- The vertical composite of a class with the class of the cylinder over its target is the
class itself and nothing else. -/
theorem isVComp_cylinder_right_iff (a c : TwoBordism.Class S T) :
    TwoBordism.Class.IsVComp k₁ k₂ a (TwoBordism.Class.mk (TwoBordism.cylinder T)) c ↔ c = a :=
  ⟨fun h => h.unique (isVComp_cylinder_right S hM hN a),
    fun h => h ▸ isVComp_cylinder_right S hM hN a⟩

/-- The vertical composite of the class of the cylinder over its source with a class is the
class itself and nothing else. -/
theorem isVComp_cylinder_left_iff (a c : TwoBordism.Class S T) :
    TwoBordism.Class.IsVComp k₁ k₂ (TwoBordism.Class.mk (TwoBordism.cylinder S)) a c ↔ c = a :=
  ⟨fun h => h.unique (isVComp_cylinder_left S hM hN a),
    fun h => h ▸ isVComp_cylinder_left S hM hN a⟩

/-- The class of the cylinder is the only unit: a class `e` of bordisms from `S` to `S` whose
vertical composite with the class of the cylinder over `S` is the class of the cylinder, as it
is for a unit on the left, is the class of the cylinder. -/
theorem eq_mk_cylinder_of_isVComp (e : TwoBordism.Class S S)
    (he : TwoBordism.Class.IsVComp k₁ k₂ e (TwoBordism.Class.mk (TwoBordism.cylinder S))
      (TwoBordism.Class.mk (TwoBordism.cylinder S))) :
    e = TwoBordism.Class.mk (TwoBordism.cylinder S) :=
  ((isVComp_cylinder_right_iff S hM hN e _).1 he).symm

/-! ### The category and the bicategory -/

omit hM hN in
open CategoryTheory in
/-- The classes of bordisms between the bordisms from `X` to `Y` form a category under vertical
composition, and its identity at a bordism is the class of the cylinder over it. -/
theorem id_eq_mk_cylinder {X Y : CobBicat m} (f : X ⟶ Y) :
    𝟙 f = TwoBordism.Class.mk (TwoBordism.cylinder f) :=
  rfl

omit hM hN in
open CategoryTheory in
/-- In the bordism bicategory, whiskering by a bordism `f` is gluing sideways with the class of
the cylinder over `f`. -/
theorem whiskerLeft_eq_hglue_cylinder {X Y Z : CobBicat m} (f : X ⟶ Y) {g g' : Y ⟶ Z}
    (η : g ⟶ g') :
    Bicategory.whiskerLeft f η =
      TwoBordism.Class.hglue (TwoBordism.Class.mk (TwoBordism.cylinder f)) η :=
  rfl

/-! ### The oriented cylinder -/

omit hM hN in
/-- The cylinder over an oriented bordism, with the orientations forgotten, is the cylinder over
the bordism under it: the identity 2-morphism of an oriented bordism lies over the identity
2-morphism of the bordism under it. -/
theorem forget_cylinder {M N : ClosedOrientedManifold m} (S : _root_.BordismB M N) :
    (_root_.BordismB.TwoBordism.cylinder S).forget = TwoBordism.cylinder S.forget :=
  rfl

end Unoriented.BordismB.TwoCylinderSanity
