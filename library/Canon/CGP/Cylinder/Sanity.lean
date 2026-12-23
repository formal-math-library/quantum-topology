/-
Tests for the cylinders over decorated surfaces.
-/
import Canon.CGP.CobordismGluing
import Canon.CGP.Cylinder
import Canon.CGP.DecoratedCobordism.Sanity
import Canon.CGP.Sphere
import Canon.DGGPR.CobordismOperations
import Canon.Lemmas.AlgebraicTopology.RelativeMap
import Canon.Lemmas.CGP.CylinderLagrangian
import Canon.Lemmas.CGP.CylinderMap
import Canon.Lemmas.CGP.CylinderNecessary
import Canon.Lemmas.CGP.CylinderSupport
import Canon.Lemmas.CGP.CylinderUnique
import Canon.Lemmas.CGP.DegreeCylinder
import Canon.Lemmas.CGP.DegreeShift
import Canon.Lemmas.CGP.IdentityCylinder
import Canon.Lemmas.CGP.MappingCylinder
import Canon.Lemmas.CGP.PolarLoop
import Canon.Lemmas.CGP.TorusSurface
import Canon.Lemmas.Manifold.HalfLine
import Canon.LinearAlgebra.MaslovIndex.Sanity

/-!
# Tests for the cylinders over decorated surfaces

* Mapping cylinders exist: for every orientation-preserving diffeomorphism which carries the
  base points, the marked points and the class of one decorated surface to those of another, and
  in particular for the identity of every decorated surface, also between two Lagrangian
  subspaces.
* The mapping cylinders of the source are those of the diffeomorphisms which carry the Lagrangian
  subspace of the first surface onto that of the second: a mapping cylinder of `f` carries the
  Lagrangian subspace `L` of the first surface to `f_*(L)`, which is the Lagrangian subspace of
  the second surface exactly in this case, and then gluing with it does not change the weight.
  Gluing with a degree cylinder does not change the weight.
* The model cylinder of `CGP.IsCylinderMap` is the cylinder `BordismB.cylinder`; a cylinder map
  carries the incoming end to the bottom of the cylinder through the given map, and the outgoing
  end to the top by the identity; the identity of the cylinder over the sphere is not a cylinder
  map over a constant map.
* A diffeomorphism which has a mapping cylinder pulls the class of the second surface back to
  the class of the first; so it carries unmarked points to unmarked points and base points to
  base points, and a diffeomorphism which does not has no mapping cylinder.  It preserves
  orientation, and it carries the marked points of the first surface onto those of the second.
* Mapping cylinders are unique: two bordisms identified with one cylinder through one map are
  equivalent, and two mapping cylinders of one diffeomorphism are diffeomorphic decorated
  cobordisms.  Conversely what is equivalent or diffeomorphic to one of them is one of them, as
  only the collars near the boundary matter.
* The degree cylinders of the zero class are the mapping cylinders of the identity, and two
  degree cylinders of one class are diffeomorphic decorated cobordisms.
* Degree cylinders exist, for every decorated surface and every class of `H⁰`: the identity
  cylinder with its class changed by the coboundary of the function which takes the values of
  the class on the outgoing end and vanishes elsewhere.
* Over a decorated surface with the zero class, the class of a degree cylinder of `φ` takes the
  value `φ i` on every path from the `i`-th base point of the incoming end to the `i`-th base
  point of the outgoing end; so the degree cylinder determines `φ`, and an identity cylinder is
  not a degree cylinder of a non-zero class.
* The weight of a mapping cylinder is zero: changing the weight gives a decorated cobordism
  which is not a mapping cylinder.
* Without its class a mapping cylinder is a mapping cylinder of decorated cobordisms coloured by a
  category (`DGGPR.DecoratedCobordism.IsMappingCylinder`).
-/

namespace CGP.CylinderSanity

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r}

/-- Real example: an orientation-preserving diffeomorphism `f` of the surfaces of two decorated
surfaces which carries the base points of the first to base points of the second, the marked
points of the first onto those of the second, and whose pull-back of the class of the second is
the class of the first, has a mapping cylinder. -/
theorem exists_isMappingCylinder
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hf : S.surface.orientation.Preserves S'.surface.orientation f)
    (hbase : ∀ i, f (S.base i) ∈ range S'.base)
    (hmarks : MarkedPoint.map f '' S.marks = S'.marks)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass S'.cohomologyClass) :
    ∃ M : DecoratedCobordism S S', M.IsMappingCylinder f :=
  DecoratedCobordism.exists_isMappingCylinder f hf hbase hmarks hclass

/-- Real example: every decorated surface has an identity cylinder, a mapping cylinder of the
identity. -/
theorem exists_isMappingCylinder_refl (S : DecoratedSurface r) :
    ∃ M : DecoratedCobordism S S,
      M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) :=
  DecoratedCobordism.exists_isMappingCylinder _ (MarkDiscs.preserves_refl S)
    (fun i => ⟨i, rfl⟩) (MarkDiscs.map_refl_image_marks S) S.isPullbackOn_refl

/-- The decorated surface `S` with the Lagrangian subspace `L'` in place of its own: the same
surface, base points, marked points and class. -/
abbrev withLagrangian (S : DecoratedSurface r)
    (L' : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (hL' : S.surface.IsLagrangianB L') : DecoratedSurface r :=
  { S with lagrangian := L', isLagrangian := hL' }

/-- Real example of the source, the cylinder between two Lagrangian subspaces: for a decorated
surface `S` and a second Lagrangian subspace `L'` of its first real cohomology, the identity has
a mapping cylinder from `S` to the decorated surface which differs from `S` by the Lagrangian
subspace `L'` only. -/
theorem exists_isMappingCylinder_lagrangian (S : DecoratedSurface r)
    (L' : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (hL' : S.surface.IsLagrangianB L') :
    ∃ M : DecoratedCobordism S (withLagrangian S L' hL'),
      DecoratedCobordism.IsMappingCylinder (S' := withLagrangian S L' hL')
        (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) M :=
  DecoratedCobordism.exists_isMappingCylinder (S' := withLagrangian S L' hL') _
    (MarkDiscs.preserves_refl S) (fun i => ⟨i, rfl⟩) (MarkDiscs.map_refl_image_marks S)
    S.isPullbackOn_refl

/-- The Lagrangian subspace carried through a mapping cylinder: a mapping cylinder of `f` from
`S` to `S'` carries the Lagrangian subspace `L` of `S` to the subspace `f_*(L)`, the classes of
`S'` whose pull-back along `f` lies in `L`. -/
theorem pushLagrangian_of_isMappingCylinder
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} {M : DecoratedCobordism S S'}
    (h : M.IsMappingCylinder f) :
    M.toBordismB.pushLagrangian S.lagrangian =
      S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) := by
  obtain ⟨ψ, hψ, -⟩ := h
  exact hψ.pushLagrangian_eq S.lagrangian

/-- Link with the mapping cylinders of the source, whose diffeomorphisms carry the Lagrangian
subspace of `S` onto that of `S'`: a mapping cylinder of `f` carries the Lagrangian subspace of
`S` to the Lagrangian subspace of `S'` exactly when the pull-backs along `f` of the classes of
the Lagrangian subspace of `S'` form the Lagrangian subspace of `S`. -/
theorem pushLagrangian_eq_lagrangian_iff_of_isMappingCylinder
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} {M : DecoratedCobordism S S'}
    (h : M.IsMappingCylinder f) :
    M.toBordismB.pushLagrangian S.lagrangian = S'.lagrangian ↔
      S'.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S.lagrangian := by
  obtain ⟨ψ, hψ, -⟩ := h
  exact hψ.pushLagrangian_eq_iff S.lagrangian S'.lagrangian

/-- Gluing with a mapping cylinder of the source: if `f` carries the Lagrangian subspace of `S`
onto that of `S'`, the weight of a gluing of a mapping cylinder of `f` and a decorated cobordism
`M₂` from `S'` is the weight of `M₂`; the Maslov index of the gluing vanishes. -/
theorem weight_eq_of_isGluing_isMappingCylinder {S'' : DecoratedSurface r}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} {M : DecoratedCobordism S S'}
    (h : M.IsMappingCylinder f)
    (hL : S'.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S.lagrangian)
    {M₂ : DecoratedCobordism S' S''} {X : DecoratedCobordism S S''} (hX : M.IsGluing M₂ X) :
    X.weight = M₂.weight := by
  have hpush := (pushLagrangian_eq_lagrangian_iff_of_isMappingCylinder h).2 hL
  obtain ⟨-, -, -, -, hw⟩ := h
  obtain ⟨-, -, -, -, -, -, -, β, hβ, hX⟩ := hX
  rw [hX, hpush, LinearMap.BilinForm.maslovIndex_self_left β hβ.isAlt, hw, zero_add, sub_zero]

/-- Gluing with a degree cylinder does not change the weight: the weight of a gluing of a degree
cylinder of `S` and a decorated cobordism `M₂` from `S` is the weight of `M₂`. -/
theorem weight_eq_of_isGluing_isDegreeCylinder {S'' : DecoratedSurface r}
    {φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {M : DecoratedCobordism S S}
    (h : M.IsDegreeCylinder φ) {M₂ : DecoratedCobordism S S''} {X : DecoratedCobordism S S''}
    (hX : M.IsGluing M₂ X) : X.weight = M₂.weight := by
  obtain ⟨ψ, hψ, -, hw, -⟩ := h
  have hψ' : IsCylinderMap M.toBordismB (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) ψ := hψ
  have hpush : M.toBordismB.pushLagrangian S.lagrangian = S.lagrangian := by
    rw [hψ'.pushLagrangian_eq_iff S.lagrangian S.lagrangian]
    have hid : (⟨Diffeomorph.refl (𝓡 2) S.surface.carrier ∞,
        (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞).continuous⟩ :
          C(S.surface.carrier, S.surface.carrier)) = ContinuousMap.id S.surface.carrier := rfl
    rw [hid, singularCohomologyB.map_id, Submodule.map_id]
  obtain ⟨-, -, -, -, -, -, -, β, hβ, hX⟩ := hX
  rw [hX, hpush, LinearMap.BilinForm.maslovIndex_self_left β hβ.isAlt, hw, zero_add, sub_zero]

/-- Link with the cylinder of bordisms: the cylinder `BordismB.cylinder N` is identified with the
product `[0, 1] × N`, in the sense of `CGP.IsCylinderMap`, by `BordismB.cylinderDiffeomorph N`. -/
theorem isCylinderMap_cylinder {m : ℕ} (N : ClosedOrientedManifold m) :
    IsCylinderMap (BordismB.cylinder N) id (BordismB.cylinderDiffeomorph N) :=
  CGP.isCylinderMap_cylinder N

/-- A cylinder map carries the incoming end to the bottom `{0} × N` of the cylinder, through the
map `f`. -/
theorem isCylinderMap_inEnd {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N}
    {f : M.carrier → N.carrier}
    {ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × N.carrier)}
    (h : IsCylinderMap W f ψ) (x : M.carrier) :
    ((ψ (W.inEnd x)).1 : ℝ) = 0 ∧ (ψ (W.inEnd x)).2 = f x :=
  h.apply_inEnd x

/-- A cylinder map carries the outgoing end to the top `{1} × N` of the cylinder, by the
identity. -/
theorem isCylinderMap_outEnd {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N}
    {f : M.carrier → N.carrier}
    {ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × N.carrier)}
    (h : IsCylinderMap W f ψ) (y : N.carrier) :
    ((ψ (W.outEnd y)).1 : ℝ) = 1 ∧ (ψ (W.outEnd y)).2 = y :=
  h.apply_outEnd y

/-- A diffeomorphism which has a mapping cylinder pulls the class of the second surface back to
the class of the first: in particular it carries the complement of the marked points into the
complement of the marked points, and base points to base points. -/
theorem isPullbackOn_of_isMappingCylinder
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} {M : DecoratedCobordism S S'}
    (h : M.IsMappingCylinder f) :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass S'.cohomologyClass :=
  h.isPullbackOn

/-- A diffeomorphism which has a mapping cylinder carries unmarked points to unmarked points. -/
theorem mapsTo_compl_of_isMappingCylinder
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} {M : DecoratedCobordism S S'}
    (h : M.IsMappingCylinder f) :
    MapsTo f (MarkedPoint.pt '' S.marks)ᶜ (MarkedPoint.pt '' S'.marks)ᶜ := by
  obtain ⟨ι, -, hι, -⟩ := isPullbackOn_of_isMappingCylinder h
  intro x hx
  rw [← hι ⟨x, hx⟩]
  exact (ι ⟨x, hx⟩).2

/-- A diffeomorphism which has a mapping cylinder carries base points to base points. -/
theorem base_mem_range_of_isMappingCylinder
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} {M : DecoratedCobordism S S'}
    (h : M.IsMappingCylinder f) (i : Fin S.numComponentsB) : f (S.base i) ∈ range S'.base := by
  obtain ⟨ι, hι, hιf, -⟩ := isPullbackOn_of_isMappingCylinder h
  have hb : S.base i ∈ (MarkedPoint.pt '' S.marks)ᶜ := S.base_notMem i
  have := hι (show (⟨S.base i, hb⟩ : ↥(MarkedPoint.pt '' S.marks)ᶜ) ∈
    Subtype.val ⁻¹' range S.base from ⟨i, rfl⟩)
  rwa [mem_preimage, hιf] at this

/-- A diffeomorphism which has a mapping cylinder preserves orientation. -/
theorem preserves_of_isMappingCylinder
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} {M : DecoratedCobordism S S'}
    (h : M.IsMappingCylinder f) : S.surface.orientation.Preserves S'.surface.orientation f := by
  obtain ⟨ψ, hψ, -⟩ := h
  exact hψ.preserves

/-- A diffeomorphism which has a mapping cylinder carries the marked points of the first surface
onto the marked points of the second. -/
theorem image_pt_marks_of_isMappingCylinder
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} {M : DecoratedCobordism S S'}
    (h : M.IsMappingCylinder f) :
    f '' (MarkedPoint.pt '' S.marks) = MarkedPoint.pt '' S'.marks := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨ψ, hψ, hfig, -⟩ := h
    exact DecoratedCobordism.apply_pt_mem_of_isCylinderMap hψ hfig hp
  · by_contra hy'
    have hx : f.symm y ∉ MarkedPoint.pt '' S.marks :=
      fun hx => hy' ⟨_, hx, f.apply_symm_apply y⟩
    have h1 := mapsTo_compl_of_isMappingCylinder h hx
    rw [f.apply_symm_apply] at h1
    exact h1 hy

/-- The model of the identity cylinder of the decorated sphere `Ŝ_0` at level `2`: the identity
of the cylinder over the sphere is a cylinder map over the identity of the sphere, with the
collars of `BordismB.cylinder`, and `Ŝ_0` has an identity cylinder. -/
theorem isCylinderMap_cylinder_sphere :
    IsCylinderMap (BordismB.cylinder (ClosedOrientedManifold.sphere 2)) id
        (BordismB.cylinderDiffeomorph (ClosedOrientedManifold.sphere 2)) ∧
      ∃ M : DecoratedCobordism (sphere 2 0) (sphere 2 0),
        M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (sphere 2 0).surface.carrier ∞) :=
  ⟨CGP.isCylinderMap_cylinder _, exists_isMappingCylinder_refl _⟩

/-- Failing example: the identity of the cylinder over the sphere is not a cylinder map over a
constant map of the sphere, since the incoming end is read through the map; and a
diffeomorphism of the decorated sphere `Ŝ_0` at level `2` which has a mapping cylinder fixes the
base point. -/
theorem not_isCylinderMap_cylinder_sphere_const :
    ¬ IsCylinderMap (BordismB.cylinder (ClosedOrientedManifold.sphere 2)) (fun _ => leftPole)
        (BordismB.cylinderDiffeomorph (ClosedOrientedManifold.sphere 2)) ∧
      ∀ (f : (sphere 2 0).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (sphere 2 0).surface.carrier)
        (M : DecoratedCobordism (sphere 2 0) (sphere 2 0)),
        M.IsMappingCylinder f → f bottomPole = bottomPole := by
  refine ⟨fun h => rightPole_ne_leftPole (isCylinderMap_inEnd h rightPole).2, fun f M h => ?_⟩
  obtain ⟨j, hj⟩ := base_mem_range_of_isMappingCylinder h
    (show Fin (sphere 2 0).numComponentsB from (0 : Fin 1))
  exact hj.symm

/-- Failing example: a diffeomorphism which carries some unmarked point to a marked point has no
mapping cylinder. -/
theorem not_isMappingCylinder_of_mem
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} {x : S.surface.carrier}
    (hx : x ∉ MarkedPoint.pt '' S.marks) (hfx : f x ∈ MarkedPoint.pt '' S'.marks)
    (M : DecoratedCobordism S S') : ¬ M.IsMappingCylinder f :=
  fun h => mapsTo_compl_of_isMappingCylinder h hx hfx

/-- Two bordisms identified with one cylinder, with its incoming end read through one map, are
equivalent: the composite of one identification with the inverse of the other preserves the
orientation and the collars near the boundary. -/
theorem isBordismEquiv_of_isCylinderMap {m : ℕ} {M N : ClosedOrientedManifold m}
    {W W' : BordismB M N} {f : M.carrier → N.carrier}
    {ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × N.carrier)}
    {ψ' : W'.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × N.carrier)}
    (h : IsCylinderMap W f ψ) (h' : IsCylinderMap W' f ψ') :
    IsBordismEquiv W W' (ψ.trans ψ'.symm) :=
  h.isBordismEquiv h'

/-- Mapping cylinders are unique: two mapping cylinders of one diffeomorphism of decorated
surfaces are diffeomorphic decorated cobordisms. -/
theorem isDiffeomorphic_of_isMappingCylinder
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} {M M' : DecoratedCobordism S S'}
    (h : M.IsMappingCylinder f) (h' : M'.IsMappingCylinder f) : M.IsDiffeomorphic M' :=
  h.isDiffeomorphic h'

/-- Only the collars near the boundary matter: a bordism equivalent to one which is identified with
a cylinder is identified with the cylinder through the equivalence. -/
theorem isCylinderMap_of_isBordismEquiv {m : ℕ} {M N : ClosedOrientedManifold m}
    {W W' : BordismB M N} {f : M.carrier → N.carrier}
    {ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × N.carrier)}
    (h : IsCylinderMap W f ψ) {χ : W'.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W.carrier}
    (hχ : IsBordismEquiv W' W χ) : IsCylinderMap W' f (χ.trans ψ) := by
  obtain ⟨ho, ε, hε, hin, hout⟩ := h
  obtain ⟨ho', ⟨δ, hδ, hin'⟩, δ', hδ', hout'⟩ := hχ
  refine ⟨ho'.diffeomorph_trans ho, min ε (min δ δ'), lt_min hε (lt_min hδ hδ'),
    fun p hp => ?_, fun p hp => ?_⟩
  · have h := hin p (hp.trans_le (min_le_left _ _))
    rwa [← hin' p (hp.trans_le ((min_le_right _ _).trans (min_le_left _ _)))] at h
  · have h := hout p (hp.trans_le (min_le_left _ _))
    rwa [← hout' p (hp.trans_le ((min_le_right _ _).trans (min_le_right _ _)))] at h

/-- The mapping cylinders of a diffeomorphism are the decorated cobordisms diffeomorphic to any one
of them. -/
theorem isMappingCylinder_iff_isDiffeomorphic
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} {M M' : DecoratedCobordism S S'}
    (h : M.IsMappingCylinder f) : M'.IsMappingCylinder f ↔ M'.IsDiffeomorphic M := by
  refine ⟨fun h' => h'.isDiffeomorphic h, fun ⟨χ, hχ, hs, ⟨κ, hκ, hκv, hκc⟩, hw'⟩ => ?_⟩
  obtain ⟨ψ, hψ, hfig, ⟨ι, hι, hιv, hιc⟩, hw⟩ := h
  refine ⟨χ.trans ψ, isCylinderMap_of_isBordismEquiv hψ hχ, ?_, ⟨ι.comp κ, hι.comp hκ,
    fun x => (hιv _).trans (congrArg (fun z => (ψ z).2) (hκv x)), ?_⟩, hw'.trans hw⟩
  · have hid : χ.symm ∘ χ = id := funext χ.symm_apply_apply
    have hmap := hs.map χ.symm
    rw [ManifoldFigure.map_map χ χ.symm _ (fun z _ => χ.mdifferentiable (by simp) _)
      (fun z _ => χ.symm.mdifferentiable (by simp) _), hid, ManifoldFigure.map_id, hfig,
      verticalFigure_map S' _ _ (fun _ _ _ _ => χ.symm.mdifferentiable (by simp) _)] at hmap
    · exact Prod.ext hmap.1
        (eq_empty_of_forall_notMem fun w hw => (hmap.2.1 w hw).elim fun _ h => h.1)
    · intro p _ t ht
      exact (ψ.symm.contMDiff.contMDiffAt.comp t ((contMDiffAt_projIcc_prodMk ht p.pt).comp t
        (contMDiffAt_id.prodMk contMDiffAt_const))).mdifferentiableAt (by simp)
    · intro p _ t ht
      exact (ψ.symm.contMDiff.contMDiffAt.comp p.pt ((contMDiffAt_projIcc_prodMk ht p.pt).comp p.pt
        (contMDiffAt_const.prodMk contMDiffAt_id))).mdifferentiableAt (by simp)
  · rw [← relativeCohomology.map_map ℤ _ 1 ι κ hι hκ, hιc, hκc]

/-- A mapping cylinder of the identity is a degree cylinder of the zero class. -/
theorem isDegreeCylinder_zero_of_isMappingCylinder_refl {M : DecoratedCobordism S S}
    (h : M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)) :
    M.IsDegreeCylinder 0 := by
  obtain ⟨ψ, hψ, hfig, hc, hw⟩ := h
  refine ⟨ψ, hψ, hfig, hw, M.cohomologyClass, hc, fun y γ => ?_, fun i y₀ y₁ h₀ h₁ γ _ => ?_⟩
  · rw [sub_self, map_zero]
  · rw [sub_self, map_zero]
    rfl

/-- The degree cylinders of the zero class are the mapping cylinders of the identity. -/
theorem isDegreeCylinder_zero_iff {M : DecoratedCobordism S S} :
    M.IsDegreeCylinder 0 ↔
      M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) :=
  ⟨fun h => h.isMappingCylinder_refl, isDegreeCylinder_zero_of_isMappingCylinder_refl⟩

/-- Degree cylinders are unique: two degree cylinders of one class of `H⁰` over a decorated
surface are diffeomorphic decorated cobordisms. -/
theorem isDiffeomorphic_of_isDegreeCylinder
    {φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {M M' : DecoratedCobordism S S} (h : M.IsDegreeCylinder φ) (h' : M'.IsDegreeCylinder φ) :
    M.IsDiffeomorphic M' :=
  h.isDiffeomorphic h'

/-- Real example: every decorated surface has a degree cylinder of the zero class. -/
theorem exists_isDegreeCylinder_zero (S : DecoratedSurface r) :
    ∃ M : DecoratedCobordism S S, M.IsDegreeCylinder 0 := by
  obtain ⟨M, hM⟩ := exists_isMappingCylinder_refl S
  exact ⟨M, isDegreeCylinder_zero_of_isMappingCylinder_refl hM⟩

/-- Real example: every decorated surface `S` has a degree cylinder of every function `φ` on its
components.  It is an identity cylinder of `S` with its class changed by the coboundary of the
function which takes the value `φ i` on the `i`-th component of the outgoing end and `0`
elsewhere. -/
theorem exists_isDegreeCylinder (S : DecoratedSurface r)
    (φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ∃ M : DecoratedCobordism S S, M.IsDegreeCylinder φ := by
  obtain ⟨M₀, ψ, hψ, hfig, hc, hw⟩ := exists_isMappingCylinder_refl S
  refine ⟨M₀.degreeShift φ, ψ, hψ, hfig, hw, M₀.cohomologyClass, hc, fun y γ => ?_,
    fun i y₀ y₁ h₀ h₁ γ hγ => ?_⟩
  · change relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
      (M₀.cohomologyClass + M₀.shiftClass φ - M₀.cohomologyClass) = 0
    rw [add_sub_cancel_left]
    exact M₀.evalLoop_shiftClass φ γ
  · change relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ h₀ h₁ γ
      (M₀.cohomologyClass + M₀.shiftClass φ - M₀.cohomologyClass) = φ i
    rw [add_sub_cancel_left]
    refine M₀.evalPath_shiftClass φ h₀ h₁ γ (x := S.base i) ?_ ?_
    · rw [← γ.source, hγ 0, ← ψ.symm_apply_apply (M₀.toBordismB.inEnd (S.base i)),
        IsCylinderMap.apply_inEnd_eq hψ]
      rfl
    · rw [← γ.target, hγ 1, ← ψ.symm_apply_apply (M₀.toBordismB.outEnd (S.base i)),
        IsCylinderMap.apply_outEnd_eq hψ]
      rfl

/-- The values of the class of a degree cylinder.  Let `S` be a decorated surface with the zero
class and let `M` be a degree cylinder of `φ`.  Then the class of `M` takes the value `φ i` on
every path, in the complement of the graph, from the `i`-th base point of the incoming end to
the `i`-th base point of the outgoing end. -/
theorem evalPath_of_isDegreeCylinder (hS : S.cohomologyClass = 0)
    {φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {M : DecoratedCobordism S S}
    (h : M.IsDegreeCylinder φ) (i : Fin S.numComponentsB) {y₀ y₁ : ↥(M.graph.support)ᶜ}
    (h₀ : y₀ ∈ M.graph.basePoints) (h₁ : y₁ ∈ M.graph.basePoints) (γ : Path y₀ y₁)
    (hy₀ : M.toBordismB.inEnd (S.base i) = y₀) (hy₁ : M.toBordismB.outEnd (S.base i) = y₁) :
    relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ h₀ h₁ γ
      M.cohomologyClass = φ i := by
  obtain ⟨ψ, hψ, hfig, -, c, ⟨ι, hι, -, hc⟩, hloop, hpath⟩ := h
  have hc0 : c = 0 := by rw [← hc, hS, map_zero]
  subst hc0
  simp only [sub_zero] at hloop hpath
  obtain ⟨z₀, z₁, k₀, k₁, δ, hz₀, hz₁, hδ⟩ := DecoratedCobordism.exists_verticalPath hψ hfig i
  obtain rfl : z₀ = y₀ := Subtype.ext (hz₀.symm.trans hy₀)
  obtain rfl : z₁ = y₁ := Subtype.ext (hz₁.symm.trans hy₁)
  rw [relativeCohomology.evalPath_eq_add_evalLoop _ h₀ h₁ γ δ, hloop, add_zero]
  exact hpath i _ _ h₀ h₁ δ hδ

/-- Over a decorated surface with the zero class, a degree cylinder determines its class of
`H⁰`: a decorated cobordism which is a degree cylinder of `φ` and of `φ'` has `φ = φ'`. -/
theorem eq_of_isDegreeCylinder (hS : S.cohomologyClass = 0)
    {φ φ' : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {M : DecoratedCobordism S S} (h : M.IsDegreeCylinder φ) (h' : M.IsDegreeCylinder φ') :
    φ = φ' := by
  funext i
  obtain ⟨ψ, hψ, hfig, -⟩ := id h
  obtain ⟨y₀, y₁, h₀, h₁, γ, hy₀, hy₁, -⟩ := DecoratedCobordism.exists_verticalPath hψ hfig i
  rw [← evalPath_of_isDegreeCylinder hS h i h₀ h₁ γ hy₀ hy₁,
    evalPath_of_isDegreeCylinder hS h' i h₀ h₁ γ hy₀ hy₁]

/-- Failing example: over a decorated surface with the zero class, an identity cylinder is not
a degree cylinder of a non-zero class. -/
theorem not_isDegreeCylinder_of_isMappingCylinder_refl (hS : S.cohomologyClass = 0)
    {φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (hφ : φ ≠ 0)
    {M : DecoratedCobordism S S}
    (h : M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)) :
    ¬ M.IsDegreeCylinder φ :=
  fun h' => hφ (eq_of_isDegreeCylinder hS h' (isDegreeCylinder_zero_of_isMappingCylinder_refl h))

/-- The degree cylinders of the decorated torus with the zero class, at level `2`: for every
class `a` of `ℂ / 2ℤ` the degree cylinder of `a` exists, and the class of every degree cylinder
of `a` takes the value `a` on every path, in the complement of the graph, from the base point
of the incoming end to the base point of the outgoing end. -/
theorem isDegreeCylinder_torus :
    ∀ a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      (∃ M : DecoratedCobordism (torusSurface 2 0) (torusSurface 2 0),
          M.IsDegreeCylinder fun _ => a) ∧
        ∀ M : DecoratedCobordism (torusSurface 2 0) (torusSurface 2 0),
          M.IsDegreeCylinder (fun _ => a) →
          ∀ (y₀ y₁ : ↥(M.graph.support)ᶜ) (h₀ : y₀ ∈ M.graph.basePoints)
            (h₁ : y₁ ∈ M.graph.basePoints) (γ : Path y₀ y₁),
            M.toBordismB.inEnd ((torusSurface 2 0).base (0 : Fin 1)) = y₀ →
            M.toBordismB.outEnd ((torusSurface 2 0).base (0 : Fin 1)) = y₁ →
            relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ h₀ h₁ γ
              M.cohomologyClass = a :=
  fun _ => ⟨exists_isDegreeCylinder _ _, fun _ h _ _ h₀ h₁ γ hy₀ hy₁ =>
    evalPath_of_isDegreeCylinder rfl h (0 : Fin 1) h₀ h₁ γ hy₀ hy₁⟩

/-- Every identity cylinder of the empty decorated surface at level `2` is a degree cylinder of
the zero class; in particular the weight of a degree cylinder is that of an identity cylinder. -/
theorem isDegreeCylinder_zero_of_isMappingCylinder_empty :
    ∀ M : DecoratedCobordism (DecoratedSurface.empty 2) (DecoratedSurface.empty 2),
      M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (DecoratedSurface.empty 2).surface.carrier ∞) →
        M.IsDegreeCylinder 0 :=
  fun _ h => isDegreeCylinder_zero_of_isMappingCylinder_refl h

/-- Failing example: a decorated cobordism of non-zero weight is not a mapping cylinder. -/
theorem not_isMappingCylinder_of_weight_ne_zero
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier) {M : DecoratedCobordism S S'}
    (hw : M.weight ≠ 0) : ¬ M.IsMappingCylinder f :=
  fun ⟨_, _, _, _, h⟩ => hw h

/-- The weight of every identity cylinder of the empty decorated surface at level `2` is
zero. -/
theorem weight_eq_zero_of_isMappingCylinder_empty :
    ∀ M : DecoratedCobordism (DecoratedSurface.empty 2) (DecoratedSurface.empty 2),
      M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (DecoratedSurface.empty 2).surface.carrier ∞) →
        M.weight = 0 :=
  fun _ ⟨_, _, _, _, h⟩ => h

/-- Failing example: the identity cylinder of a decorated surface with its weight changed to `1`
is a decorated cobordism which is not a mapping cylinder of the identity. -/
theorem exists_not_isMappingCylinder_refl (S : DecoratedSurface r) :
    ∃ M : DecoratedCobordism S S, M.weight = 1 ∧
      ¬ M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) := by
  obtain ⟨M, -⟩ := exists_isMappingCylinder_refl S
  exact ⟨{ M with weight := 1 }, rfl, not_isMappingCylinder_of_weight_ne_zero _ one_ne_zero⟩

open DecoratedCobordism.Sanity in
/-- **The two notions of mapping cylinders agree**: without its class a mapping cylinder of `f` is a
mapping cylinder of `f` in the sense of `DGGPR.DecoratedCobordism.IsMappingCylinder`. -/
theorem isMappingCylinder_withoutClass
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} {M : DecoratedCobordism S S'}
    (h : M.IsMappingCylinder f) :
    DGGPR.DecoratedCobordism.IsMappingCylinder (S := surfaceWithoutClass S)
      (S' := surfaceWithoutClass S') f (withoutClass M) := by
  obtain ⟨ψ, hψ, hf, -, hw⟩ := h
  obtain ⟨h1, h2⟩ := figure_withoutClass M
  refine ⟨ψ, hψ, Prod.ext (h1.trans ((congrArg Prod.fst hf).trans ?_)) ?_, hw⟩
  · ext z
    constructor
    · rintro ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩
      exact ⟨_, ⟨p, hp, rfl⟩, t, ht, a, ha, b, hb, c, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, t, ht, a, ha, b, hb, c, rfl⟩
      exact ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩
  · refine eq_empty_of_forall_notMem fun w hw => ?_
    obtain ⟨w₀, hw₀, -⟩ := (h2 w).1 hw
    exact (congrArg Prod.snd hf).subset hw₀

end CGP.CylinderSanity
