/-
The part of a field over an open and closed subset of the manifold.
-/
import Canon.Lemmas.ChernSimons.FieldRestriction
import Canon.Lemmas.Gauge.RestrictedBundle
import Canon.Lemmas.Manifold.OrientedBoundaryOpens
import Mathlib.Topology.Sets.Closeds

/-!
# Parts of fields

A field on a surface or on a three-manifold restricts to every open and closed part of it.  Every
map of fields is an isomorphism onto such a part, so it is the inclusion of a part of a disjoint
union.

## Main definitions and results

* `ChernSimons.SurfaceField.part`, `ChernSimons.ThreeManifoldField.part`: the restricted fields.
* `ChernSimons.SurfaceField.Hom.exists_isUnion`,
  `ChernSimons.ThreeManifoldField.Hom.exists_isUnion`: every map of fields is the inclusion of a
  part of a disjoint union.
-/

open Bundle MulOpposite Set Function TopologicalSpace Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- An open and closed part of a compact space is compact. -/
theorem compactSpace_clopens {X : Type*} [TopologicalSpace X] [CompactSpace X] (U : Clopens X) :
    CompactSpace U.toOpens :=
  isCompact_iff_compactSpace.1 U.isClopen.1.isCompact

namespace SurfaceField

/-- The part of a field over an open and closed part of the surface. -/
@[reducible] def part (S : SurfaceField I G) (V : Clopens S.surface.carrier) : SurfaceField I G :=
  haveI := compactSpace_clopens V
  { surface := ⟨V.toOpens, S.surface.orientation.restrictOpens V.toOpens⟩
    EQ := S.EQ
    HQ := S.HQ
    IQ := S.IQ
    bundle := S.bundle.restrict V.toOpens
    isSmooth := S.isSmooth.restrict V.toOpens
    connection := fun p : S.bundle.over V.toOpens =>
      S.connection p ∘L mfderiv S.IQ S.IQ (Subtype.val : S.bundle.over V.toOpens → S.bundle.E) p
    isConnection := S.isConnection.restrict V.toOpens }

/-- The inclusion of a part of a field. -/
def partHom (S : SurfaceField I G) (V : Clopens S.surface.carrier) : Hom (S.part V) S where
  base := Subtype.val
  contMDiff_base := contMDiff_subtype_val
  injective_base := Subtype.val_injective
  preserves := S.surface.orientation.restrictOpens_preserves V.toOpens
  map := Subtype.val
  mem_connectionMaps := ⟨contMDiff_subtype_val (I := S.IQ) (U := S.bundle.over V.toOpens),
    fun _ _ => rfl, fun _ => rfl⟩
  proj_map _ := rfl

/-- **Every map of fields on surfaces is the inclusion of a part of a disjoint union**: its source
and some other field together make up the field that it goes to. -/
theorem Hom.exists_isUnion {S' S : SurfaceField I G} (h : Hom S' S) :
    ∃ (S'' : SurfaceField I G) (k : Hom S'' S), IsUnion h k := by
  have hd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ h.base := fun x =>
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 2))
      (.of_forall fun _ => h.contMDiff_base.contMDiffAt) (h.preserves x).bijective_mfderiv
  let V : Clopens S.surface.carrier := ⟨(range h.base)ᶜ, IsClopen.compl
    ⟨(isCompact_range h.contMDiff_base.continuous).isClosed, hd.isOpen_range⟩⟩
  refine ⟨S.part V, S.partHom V, ?_⟩
  rw [IsUnion, show range (S.partHom V).base = (range h.base)ᶜ from Subtype.range_val]
  exact isCompl_compl

end SurfaceField

namespace ThreeManifoldField

variable (W : ThreeManifoldField I G) (U : Clopens W.carrier)

/-- The boundary of an open and closed part of a three-manifold. -/
abbrev boundaryPart : Clopens W.boundary.surface.carrier :=
  ⟨W.incl ⁻¹' U, U.isClopen.preimage W.contMDiff_incl.continuous⟩

variable {W} {U} in
/-- The map that places the boundary bundle in the bundle keeps the part over `U`. -/
theorem restriction_mem_over (q : W.boundary.bundle.over (W.boundaryPart U).toOpens) :
    W.restriction q ∈ W.bundle.over U.toOpens := by
  show W.bundle.proj (W.restriction q) ∈ U
  rw [W.proj_restriction]
  exact q.2

/-- The part of a field over an open and closed part of the three-manifold. -/
@[reducible] def part : ThreeManifoldField I G :=
  haveI := compactSpace_clopens U
  { carrier := U.toOpens
    orientation := W.orientation.restrictOpens U.toOpens
    EP := W.EP
    HP := W.HP
    IP := W.IP
    bundle := W.bundle.restrict U.toOpens
    isSmooth := W.isSmooth.restrict U.toOpens
    connection := fun p : W.bundle.over U.toOpens =>
      W.connection p ∘L mfderiv W.IP W.IP (Subtype.val : W.bundle.over U.toOpens → W.bundle.E) p
    isConnection := W.isConnection.restrict U.toOpens
    boundary := W.boundary.part (W.boundaryPart U)
    incl := fun x => ⟨W.incl x, x.2⟩
    contMDiff_incl := (ContMDiff.subtypeVal_comp_iff U.toOpens _).1
      (W.contMDiff_incl.comp contMDiff_subtype_val)
    isBoundary := W.isBoundary.comapOpens U.toOpens
    restriction := fun q => ⟨W.restriction q, restriction_mem_over q⟩
    mem_connectionMaps := by
      have hs : ContMDiff W.boundary.IQ W.IP ∞
          fun q : W.boundary.bundle.over (W.boundaryPart U).toOpens =>
            (⟨W.restriction q, restriction_mem_over q⟩ : W.bundle.over U.toOpens) :=
        (ContMDiff.subtypeVal_comp_iff (W.bundle.over U.toOpens) _).1
          (W.mem_connectionMaps.1.comp contMDiff_subtype_val)
      refine ⟨hs, fun g q => Subtype.ext (W.mem_connectionMaps.2.1 g q), fun q => ?_⟩
      have h1 := comp_mfderiv_comp
        (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp)) (hs.mdifferentiable (by simp))
        W.connection q
      have h2 := comp_mfderiv_comp (W.mem_connectionMaps.1.mdifferentiable (by simp))
        (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp)) W.connection q
      rw [W.mem_connectionMaps.2.2] at h2
      exact h1.symm.trans h2
    proj_restriction := fun q => Subtype.ext (W.proj_restriction q) }

/-- The inclusion of a part of a field on a three-manifold. -/
def partHom : Hom (W.part U) W where
  base := Subtype.val
  contMDiff_base := contMDiff_subtype_val
  injective_base := Subtype.val_injective
  preserves := W.orientation.restrictOpens_preserves U.toOpens
  map := Subtype.val
  mem_connectionMaps := ⟨contMDiff_subtype_val (I := W.IP) (U := W.bundle.over U.toOpens),
    fun _ _ => rfl, fun _ => rfl⟩
  proj_map _ := rfl
  boundary := W.boundary.partHom (W.boundaryPart U)
  incl_boundary := rfl
  restriction_boundary := rfl

variable {W}

/-- The map of manifolds of a map of fields is a local diffeomorphism. -/
theorem Hom.isLocalDiffeomorph {W' : ThreeManifoldField I G} (h : Hom W' W) :
    IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ h.base :=
  h.preserves.isLocalDiffeomorph_halfSpace h.contMDiff_base fun _ => h.base_mem_boundary

/-- A boundary point in the image of a map of fields is in the image of the map of boundary
fields. -/
theorem Hom.range_boundary {W' : ThreeManifoldField I G} (h : Hom W' W) :
    range h.boundary.base = W.incl ⁻¹' range h.base := by
  refine Subset.antisymm ?_ fun y ⟨x, hx⟩ => ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨W'.incl x, (congrFun h.incl_boundary x).symm⟩
  · obtain ⟨z, rfl⟩ : x ∈ range W'.incl := by
      rw [W'.isBoundary.2.2.1, ← h.isLocalDiffeomorph.preimage_boundary (by simp), mem_preimage, hx,
        ← W.isBoundary.2.2.1]
      exact mem_range_self y
    exact ⟨z, W.isBoundary.2.1.injective ((congrFun h.incl_boundary z).trans hx)⟩

/-- **Every map of fields on three-manifolds is the inclusion of a part of a disjoint union**: its
source and some other field together make up the field that it goes to. -/
theorem Hom.exists_isUnion {W' : ThreeManifoldField I G} (h : Hom W' W) :
    ∃ (W'' : ThreeManifoldField I G) (k : Hom W'' W), IsUnion h k := by
  let U : Clopens W.carrier := ⟨(range h.base)ᶜ, IsClopen.compl
    ⟨(isCompact_range h.contMDiff_base.continuous).isClosed, h.isLocalDiffeomorph.isOpen_range⟩⟩
  have hU : IsCompl (range h.base) (range (W.partHom U).base) := by
    rw [show range (W.partHom U).base = (range h.base)ᶜ from Subtype.range_val]
    exact isCompl_compl
  refine ⟨W.part U, W.partHom U, hU, ?_, bijective_map_of_isCompl hU⟩
  rw [SurfaceField.IsUnion, h.range_boundary, (W.partHom U).range_boundary]
  exact hU.preimage W.incl

end ThreeManifoldField

end ChernSimons
