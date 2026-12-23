/-
The fields of classical Chern–Simons theory: connections on bundles over oriented surfaces and
three-manifolds.
-/
import Canon.Bordism.Basic
import Canon.ChernSimons.Classical.UniversalData
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Manifold.CutAlong
import Canon.Manifold.OrientedBoundary

/-!
# Fields

A field on a closed oriented surface or on a compact oriented three-manifold is a connection on a
principal bundle over it. A map of fields is a bundle map that covers an orientation-preserving
open embedding and pulls the one connection back to the other; the isomorphisms, over
diffeomorphisms, are the symmetries of the theory. The maps that are onto are the morphisms of the
literature, bundle maps over orientation-preserving diffeomorphisms, and on three-manifolds each
has exactly one map over the boundary (`ThreeManifoldField.existsUnique_hom_iff`); the other maps
are the inclusions of parts of disjoint unions (`ThreeManifoldField.Hom.exists_isUnion`).

## Main definitions

* `ChernSimons.SurfaceField`, `ChernSimons.SurfaceField.reverse`: fields on closed surfaces.
* `ChernSimons.SurfaceField.Hom`, `ChernSimons.SurfaceField.Iso`,
  `ChernSimons.SurfaceField.IsUnion`: their maps, isomorphisms and disjoint unions.
* `ChernSimons.ThreeManifoldField`: fields on three-manifolds, with their boundary fields.
* `ChernSimons.ThreeManifoldField.Hom`, `ChernSimons.ThreeManifoldField.Iso`,
  `ChernSimons.ThreeManifoldField.IsUnion`, `ChernSimons.ThreeManifoldField.Cut`: their maps,
  isomorphisms, disjoint unions and cuts.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]

/-- A connection on a smooth principal `G`-bundle over a closed oriented surface. Two connections on
one bundle are isomorphic over the identity exactly when a gauge transformation pulls the one back
to the other: `ChernSimons.SurfaceBundle.exists_iso_field_iff`.

See more: freed-classical-chern-simons p.12
See more: freed-quinn-finite-gauge-group p.7 -/
structure SurfaceField where
  /-- The closed oriented surface. -/
  surface : BordismB.ClosedOrientedManifold 2
  /-- The model space of the total space. -/
  EQ : Type
  /-- The chart space of the total space. -/
  HQ : Type
  [normedAddCommGroupEQ : NormedAddCommGroup EQ]
  [normedSpaceEQ : NormedSpace ℝ EQ]
  [topologicalSpaceHQ : TopologicalSpace HQ]
  /-- The model of the total space. -/
  IQ : ModelWithCorners ℝ EQ HQ
  /-- The bundle. -/
  bundle : PrincipalBundle.{0} G surface.carrier
  [chartedSpaceE : ChartedSpace HQ bundle.E]
  [isManifoldE : IsManifold IQ ∞ bundle.E]
  /-- The bundle is smooth. -/
  isSmooth : bundle.IsSmooth (𝓡 2) I IQ
  /-- The connection. -/
  connection : ∀ q : bundle.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G
  /-- It is a connection. -/
  isConnection : bundle.IsConnection I IQ isSmooth connection

namespace SurfaceField

variable {I G} (S : SurfaceField I G)

instance : NormedAddCommGroup S.EQ := S.normedAddCommGroupEQ

instance : NormedSpace ℝ S.EQ := S.normedSpaceEQ

instance : TopologicalSpace S.HQ := S.topologicalSpaceHQ

instance : ChartedSpace S.HQ S.bundle.E := S.chartedSpaceE

instance : IsManifold S.IQ ∞ S.bundle.E := S.isManifoldE

/-- The same connection over the surface with the opposite orientation. The isomorphisms of reversed
fields are those of the fields themselves: `ChernSimons.SurfaceField.Iso.reverse_bijective`.

See more: freed-quinn-finite-gauge-group p.7 -/
@[reducible] def reverse : SurfaceField I G :=
  { S with surface := { S.surface with orientation := -S.surface.orientation } }

/-- A map of fields on surfaces: a bundle map over an orientation-preserving open embedding that
pulls the connection back to the connection of the source. Those onto a surface are the morphisms of
the source, the bundle maps over orientation-preserving diffeomorphisms that pull the connection
back (`ChernSimons.SurfaceField.existsUnique_hom_iff`). Every other one is the inclusion of a part
of a disjoint union (`ChernSimons.SurfaceField.Hom.exists_isUnion`).

See more: freed-quinn-finite-gauge-group p.7
See more: freed-classical-chern-simons p.12
Convention: the base map need not be onto, so that the inclusions of the parts of a disjoint union are maps of fields. -/
structure Hom (S' S : SurfaceField I G) : Type where
  /-- The map of surfaces. -/
  base : S'.surface.carrier → S.surface.carrier
  /-- It is smooth. -/
  contMDiff_base : ContMDiff (𝓡 2) (𝓡 2) ∞ base
  /-- It is injective. -/
  injective_base : Function.Injective base
  /-- It preserves orientation. -/
  preserves : S'.surface.orientation.Preserves S.surface.orientation base
  /-- The map of bundles. -/
  map : S'.bundle.E → S.bundle.E
  /-- It pulls the connection back. -/
  mem_connectionMaps : map ∈ PrincipalBundle.connectionMaps S.connection S'.connection
  /-- It covers the map of surfaces. -/
  proj_map : ∀ q, S.bundle.proj (map q) = base (S'.bundle.proj q)

/-- An isomorphism of fields on surfaces: a bundle map over an orientation-preserving
diffeomorphism that pulls the connection back to the connection of the source. Over the identity of
the surface these are the gauge transformations that pull the one connection back to the other
(`ChernSimons.SurfaceBundle.exists_iso_field_iff`), and every one has an inverse
(`ChernSimons.SurfaceField.Iso.exists_inverse`).

See more: freed-quinn-finite-gauge-group p.7
See more: freed-classical-chern-simons p.12 -/
structure Iso (S' S : SurfaceField I G) : Type where
  /-- The diffeomorphism of surfaces. -/
  base : S'.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S.surface.carrier
  /-- It preserves orientation. -/
  preserves : S'.surface.orientation.Preserves S.surface.orientation base
  /-- The map of bundles. -/
  map : S'.bundle.E → S.bundle.E
  /-- It pulls the connection back. -/
  mem_connectionMaps : map ∈ PrincipalBundle.connectionMaps S.connection S'.connection
  /-- It covers the diffeomorphism. -/
  proj_map : ∀ q, S.bundle.proj (map q) = base (S'.bundle.proj q)

/-- An isomorphism of fields is one of the fields with the opposite orientations too. Every
isomorphism of the two reversed fields arises in this way from exactly one isomorphism:
`ChernSimons.SurfaceField.Iso.reverse_bijective`. The conjugate-linear reversal `L_{-Q} → L_Q` of
the lines of fields, of Theorem 1.7 (b), carries the map that the reversed isomorphism induces to
the one that the isomorphism induces (`ChernSimons.IsReversal.natural`).

See more: freed-quinn-finite-gauge-group p.7 -/
@[reducible] def Iso.reverse {S' S : SurfaceField I G} (h : Iso S' S) :
    Iso S'.reverse S.reverse :=
  { base := h.base
    preserves := Manifold.Orientation.preserves_neg_neg_iff.2 h.preserves
    map := h.map
    mem_connectionMaps := h.mem_connectionMaps
    proj_map := h.proj_map }

/-- The field `S` is the disjoint union `S₁ ⊔ S₂`, by two maps of fields. So the two maps are
together an orientation preserving diffeomorphism from the disjoint union of the two surfaces
(`ChernSimons.SurfaceField.IsUnion.exists_diffeomorph`), and their bundle maps are together a
bijection from the two bundles to that of `S` (`ChernSimons.SurfaceField.IsUnion.bijective_map`).
Any two fields have a disjoint union, and it is determined up to exactly one isomorphism
(`ChernSimons.SurfaceField.exists_isUnion_iff`).

See more: freed-quinn-finite-gauge-group p.7
Convention: the maps of fields are injective local diffeomorphisms, hence open embeddings, and their bundle maps are equivariant; so complementary images make the surfaces and the bundles disjoint unions. -/
def IsUnion {S₁ S₂ S : SurfaceField I G} (h₁ : Hom S₁ S) (h₂ : Hom S₂ S) : Prop :=
  IsCompl (range h₁.base) (range h₂.base)

end SurfaceField

/-- A connection on a smooth principal `G`-bundle over a compact oriented three-manifold `X`,
with the field that it induces on the boundary `∂X`. Every connection over a compact oriented
three-manifold is the connection of such a field
(`ChernSimons.ThreeManifoldField.exists_of_connection`), and every isomorphism of connections is one
of the fields in exactly one way (`ChernSimons.ThreeManifoldField.existsUnique_iso_of_map`).

See more: freed-classical-chern-simons p.18
See more: freed-quinn-finite-gauge-group p.7
Convention: the boundary is an abstract surface with the boundary orientation, outward normal first, placed in `X` by a map. -/
structure ThreeManifoldField where
  /-- The three-manifold. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 3) carrier]
  [isManifold : IsManifold (𝓡∂ 3) ∞ carrier]
  /-- Its orientation. -/
  orientation : Manifold.Orientation (𝓡∂ 3) carrier
  /-- The model space of the total space. -/
  EP : Type
  /-- The chart space of the total space. -/
  HP : Type
  [normedAddCommGroupEP : NormedAddCommGroup EP]
  [normedSpaceEP : NormedSpace ℝ EP]
  [topologicalSpaceHP : TopologicalSpace HP]
  /-- The model of the total space. -/
  IP : ModelWithCorners ℝ EP HP
  /-- The bundle. -/
  bundle : PrincipalBundle.{0} G carrier
  [chartedSpaceE : ChartedSpace HP bundle.E]
  [isManifoldE : IsManifold IP ∞ bundle.E]
  /-- The bundle is smooth. -/
  isSmooth : bundle.IsSmooth (𝓡∂ 3) I IP
  /-- The connection. -/
  connection : ∀ p : bundle.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G
  /-- It is a connection. -/
  isConnection : bundle.IsConnection I IP isSmooth connection
  /-- The field on the boundary. -/
  boundary : SurfaceField I G
  /-- The map of the boundary into the manifold. -/
  incl : boundary.surface.carrier → carrier
  /-- It is smooth. -/
  contMDiff_incl : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ incl
  /-- It exhibits the boundary, with the boundary orientation. -/
  isBoundary : boundary.surface.orientation.IsBoundary incl orientation
  /-- The bundle map that restricts the connection to the boundary. -/
  restriction : boundary.bundle.E → bundle.E
  /-- It pulls the connection back. -/
  mem_connectionMaps : restriction ∈ PrincipalBundle.connectionMaps connection boundary.connection
  /-- It covers the map of the boundary. -/
  proj_restriction : ∀ q, bundle.proj (restriction q) = incl (boundary.bundle.proj q)

namespace ThreeManifoldField

variable {I G} (W : ThreeManifoldField I G)

instance : TopologicalSpace W.carrier := W.topologicalSpace

instance : T2Space W.carrier := W.t2Space

instance : CompactSpace W.carrier := W.compactSpace

instance : ChartedSpace (EuclideanHalfSpace 3) W.carrier := W.chartedSpace

instance : IsManifold (𝓡∂ 3) ∞ W.carrier := W.isManifold

instance : NormedAddCommGroup W.EP := W.normedAddCommGroupEP

instance : NormedSpace ℝ W.EP := W.normedSpaceEP

instance : TopologicalSpace W.HP := W.topologicalSpaceHP

instance : ChartedSpace W.HP W.bundle.E := W.chartedSpaceE

instance : IsManifold W.IP ∞ W.bundle.E := W.isManifoldE

/-- A map of fields on three-manifolds: a bundle map over an orientation-preserving open
embedding that pulls the connection back, with the induced map of the boundary fields. Those over an
onto map of manifolds are the morphisms of the source, exactly the bundle maps `φ` over
orientation-preserving diffeomorphisms with `Θ' = φ^*Θ` (over a fixed manifold the source takes the
ones over the identity), and `φ` determines the map over the boundary
(`ChernSimons.ThreeManifoldField.existsUnique_hom_iff`); every other one is the inclusion of a part
of a disjoint union (`ChernSimons.ThreeManifoldField.Hom.exists_isUnion`).

See more: freed-quinn-finite-gauge-group p.7
See more: freed-classical-chern-simons p.12
Convention: the base map need not be onto, so that the inclusions of the parts of a disjoint union are maps of fields. -/
structure Hom (W' W : ThreeManifoldField I G) : Type where
  /-- The map of manifolds. -/
  base : W'.carrier → W.carrier
  /-- It is smooth. -/
  contMDiff_base : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ base
  /-- It is injective. -/
  injective_base : Function.Injective base
  /-- It preserves orientation. -/
  preserves : W'.orientation.Preserves W.orientation base
  /-- The map of bundles. -/
  map : W'.bundle.E → W.bundle.E
  /-- It pulls the connection back. -/
  mem_connectionMaps : map ∈ PrincipalBundle.connectionMaps W.connection W'.connection
  /-- It covers the map of manifolds. -/
  proj_map : ∀ p, W.bundle.proj (map p) = base (W'.bundle.proj p)
  /-- The map of the boundary fields. -/
  boundary : SurfaceField.Hom W'.boundary W.boundary
  /-- It is the restriction of the map of manifolds. -/
  incl_boundary : W.incl ∘ boundary.base = base ∘ W'.incl
  /-- It is the restriction of the map of bundles. -/
  restriction_boundary : W.restriction ∘ boundary.map = map ∘ W'.restriction

/-- An isomorphism of fields on three-manifolds: a bundle map `φ` over an orientation-preserving
diffeomorphism that pulls the connection back, with its restriction `∂φ` to the boundaries. Each
such bundle map is one in exactly one way, since it determines its restriction to the boundaries:
`ChernSimons.ThreeManifoldField.existsUnique_iso_of_map`. Every isomorphism has an inverse:
`ChernSimons.ThreeManifoldField.Iso.exists_inverse`.

See more: freed-quinn-finite-gauge-group p.7
See more: freed-classical-chern-simons p.12 -/
structure Iso (W' W : ThreeManifoldField I G) : Type where
  /-- The diffeomorphism. -/
  base : W'.carrier ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ W.carrier
  /-- It preserves orientation. -/
  preserves : W'.orientation.Preserves W.orientation base
  /-- The map of bundles. -/
  map : W'.bundle.E → W.bundle.E
  /-- It pulls the connection back. -/
  mem_connectionMaps : map ∈ PrincipalBundle.connectionMaps W.connection W'.connection
  /-- It covers the diffeomorphism. -/
  proj_map : ∀ p, W.bundle.proj (map p) = base (W'.bundle.proj p)
  /-- The isomorphism of the boundary fields. -/
  boundary : SurfaceField.Iso W'.boundary W.boundary
  /-- It is the restriction of the diffeomorphism. -/
  incl_boundary : W.incl ∘ boundary.base = base ∘ W'.incl
  /-- It is the restriction of the map of bundles. -/
  restriction_boundary : W.restriction ∘ boundary.map = map ∘ W'.restriction

/-- The field `W` is the disjoint union `W₁ ⊔ W₂`, by two maps of fields: the manifolds, the
bundles with their connections and the boundary fields are disjoint unions. So the two maps are
together an orientation preserving diffeomorphism from the disjoint union of the two manifolds:
`ChernSimons.ThreeManifoldField.IsUnion.exists_diffeomorph`. Any two fields have a disjoint union,
and it is determined up to exactly one isomorphism
(`ChernSimons.ThreeManifoldField.exists_isUnion_iff_existsUnique`).

See more: freed-quinn-finite-gauge-group p.7
Convention: the maps of fields are injective local diffeomorphisms preserving orientation and connection, so bijectivity of the sum of the maps is all that remains to ask. -/
def IsUnion {W₁ W₂ W : ThreeManifoldField I G} (h₁ : Hom W₁ W) (h₂ : Hom W₂ W) : Prop :=
  IsCompl (range h₁.base) (range h₂.base) ∧
    SurfaceField.IsUnion h₁.boundary h₂.boundary ∧ Function.Bijective (Sum.elim h₁.map h₂.map)

/-- A field `W` on `X` cut along a surface: an embedding of the surface of the field `S` into the
interior of `X` over which the connection restricts to that of `S`, the manifold `X^cut` with
the pulled back field, and the three parts `∂X`, `Y` and `-Y` of its boundary
(`ChernSimons.ThreeManifoldField.Cut.exists_diffeomorph_boundary`). There is a cut along every
closed oriented surface in the interior (`ChernSimons.ThreeManifoldField.exists_cut_of_surface`),
and it is unique up to a unique isomorphism of fields over `X`
(`ChernSimons.ThreeManifoldField.Cut.existsUnique_iso`).

See more: freed-quinn-finite-gauge-group p.7
See more: freed-classical-chern-simons p.18 -/
structure Cut (W : ThreeManifoldField I G) (S : SurfaceField I G) where
  /-- The embedding of the surface. -/
  embedding : S.surface.carrier → W.carrier
  /-- The bundle map over the embedding. -/
  embeddingMap : S.bundle.E → W.bundle.E
  /-- It pulls the connection back. -/
  embeddingMap_mem : embeddingMap ∈ PrincipalBundle.connectionMaps W.connection S.connection
  /-- It covers the embedding. -/
  proj_embeddingMap : ∀ q, W.bundle.proj (embeddingMap q) = embedding (S.bundle.proj q)
  /-- The field on the cut manifold. -/
  cut : ThreeManifoldField I G
  /-- The gluing map of manifolds. -/
  glue : cut.carrier → W.carrier
  /-- It preserves orientation. -/
  preserves : cut.orientation.Preserves W.orientation glue
  /-- The gluing map of bundles. -/
  glueMap : cut.bundle.E → W.bundle.E
  /-- It pulls the connection back. -/
  glueMap_mem : glueMap ∈ PrincipalBundle.connectionMaps W.connection cut.connection
  /-- It covers the gluing map of manifolds. -/
  proj_glueMap : ∀ p, W.bundle.proj (glueMap p) = glue (cut.bundle.proj p)
  /-- The old part of the boundary. -/
  old : SurfaceField.Hom W.boundary cut.boundary
  /-- The copy of the surface with its orientation. -/
  plus : SurfaceField.Hom S cut.boundary
  /-- The copy of the surface with the opposite orientation. -/
  minus : SurfaceField.Hom S.reverse cut.boundary
  /-- The manifold is cut along the surface. -/
  isCutAlong : Manifold.IsCutAlong (𝓡∂ 3) (𝓡∂ 3) (𝓡 2) embedding glue (cut.incl ∘ plus.base)
    (cut.incl ∘ minus.base)
  /-- The old part lies over the boundary. -/
  glue_old : glue ∘ cut.incl ∘ old.base = W.incl
  /-- The old part carries the boundary field. -/
  glueMap_old : glueMap ∘ cut.restriction ∘ old.map = W.restriction
  /-- The first copy carries the restriction to the surface. -/
  glueMap_plus : glueMap ∘ cut.restriction ∘ plus.map = embeddingMap
  /-- The second copy carries the restriction to the surface. -/
  glueMap_minus : glueMap ∘ cut.restriction ∘ minus.map = embeddingMap

end ThreeManifoldField

end ChernSimons
