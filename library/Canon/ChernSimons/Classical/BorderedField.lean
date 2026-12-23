/-
Fields of classical Chern–Simons theory on surfaces with rigidified boundary.
-/
import Canon.Bordism.Empty
import Canon.ChernSimons.Classical.Field
import Canon.Lemmas.Manifold.OrientedBoundaryReverse

/-!
# Bordered fields

A bordered field is a connection on a principal bundle over a compact oriented surface together
with a trivialisation of the bundle along the boundary, the data `(η, r)` to which Freed attaches a
line in §4. A map of bordered fields carries the trivialisation to the trivialisation; a bordered
field can be cut along circles over which a trivialisation is chosen.

## Main definitions

* `ChernSimons.BorderedField`, `ChernSimons.BorderedField.reverse`: bordered fields.
* `ChernSimons.SurfaceField.toBordered`: a field on a closed surface as a bordered field.
* `ChernSimons.BorderedField.Hom`, `ChernSimons.BorderedField.Iso`,
  `ChernSimons.BorderedField.IsUnion`, `ChernSimons.BorderedField.Cut`: their maps, isomorphisms,
  disjoint unions and cuts.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]

/-- A bordered field `(Y, P, A, s)`: a connection `A` on a smooth principal `G`-bundle `P` over a
compact oriented surface `Y`, possibly with boundary, and a section `s` of `P` over `∂Y`.

See more: freed-quinn-finite-gauge-group p.14
See more: freed-quinn-finite-gauge-group p.15
See more: freed-classical-chern-simons p.28
Convention: for any Lie group the data is a section over the whole boundary (4.4), not a basepoint on each parametrised circle; the boundary is an abstract closed one-manifold, boundary-oriented, mapped into `Y`, the section a map out of it; any model of `Y` with this boundary, so closed surfaces keep charts. -/
structure BorderedField where
  /-- The model space of the surface. -/
  EY : Type
  /-- The chart space of the surface. -/
  HY : Type
  [normedAddCommGroupEY : NormedAddCommGroup EY]
  [normedSpaceEY : NormedSpace ℝ EY]
  [finiteDimensionalEY : FiniteDimensional ℝ EY]
  [topologicalSpaceHY : TopologicalSpace HY]
  /-- The model of the surface. -/
  IY : ModelWithCorners ℝ EY HY
  /-- The surface. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  [chartedSpace : ChartedSpace HY carrier]
  [isManifold : IsManifold IY ∞ carrier]
  /-- It is a surface. -/
  finrank_eq : Module.finrank ℝ EY = 2
  /-- Its orientation. -/
  orientation : Manifold.Orientation IY carrier
  /-- The circles of the boundary. -/
  circles : BordismB.ClosedOrientedManifold 1
  /-- The map of the boundary into the surface. -/
  incl : circles.carrier → carrier
  /-- It is smooth. -/
  contMDiff_incl : ContMDiff (𝓡 1) IY ∞ incl
  /-- It exhibits the boundary, with the boundary orientation. -/
  isBoundary : circles.orientation.IsBoundary incl orientation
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
  bundle : PrincipalBundle.{0} G carrier
  [chartedSpaceE : ChartedSpace HQ bundle.E]
  [isManifoldE : IsManifold IQ ∞ bundle.E]
  /-- The bundle is smooth. -/
  isSmooth : bundle.IsSmooth IY I IQ
  /-- The connection. -/
  connection : ∀ q : bundle.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G
  /-- It is a connection. -/
  isConnection : bundle.IsConnection I IQ isSmooth connection
  /-- The section over the boundary. -/
  boundarySection : circles.carrier → bundle.E
  /-- It is smooth. -/
  contMDiff_boundarySection : ContMDiff (𝓡 1) IQ ∞ boundarySection
  /-- It is a section over the boundary. -/
  proj_boundarySection : ∀ x, bundle.proj (boundarySection x) = incl x

namespace BorderedField

variable {I G} (W : BorderedField I G)

instance : NormedAddCommGroup W.EY := W.normedAddCommGroupEY

instance : NormedSpace ℝ W.EY := W.normedSpaceEY

instance : FiniteDimensional ℝ W.EY := W.finiteDimensionalEY

instance : TopologicalSpace W.HY := W.topologicalSpaceHY

instance : TopologicalSpace W.carrier := W.topologicalSpace

instance : T2Space W.carrier := W.t2Space

instance : CompactSpace W.carrier := W.compactSpace

instance : ChartedSpace W.HY W.carrier := W.chartedSpace

instance : IsManifold W.IY ∞ W.carrier := W.isManifold

instance : NormedAddCommGroup W.EQ := W.normedAddCommGroupEQ

instance : NormedSpace ℝ W.EQ := W.normedSpaceEQ

instance : TopologicalSpace W.HQ := W.topologicalSpaceHQ

instance : ChartedSpace W.HQ W.bundle.E := W.chartedSpaceE

instance : IsManifold W.IQ ∞ W.bundle.E := W.isManifoldE

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The circles with the other orientation bound the surface with the other orientation. -/
theorem isBoundary_reverse :
    (-W.circles.orientation).IsBoundary W.incl (-W.orientation) :=
  W.isBoundary.reverse

/-- The same field over the surface with the opposite orientation, with the same section over
its boundary, whose orientation is reversed too: the field `(-Y; A, s)` of (4.6).

See more: freed-quinn-finite-gauge-group p.15
See more: freed-classical-chern-simons p.28 -/
@[reducible] def reverse : BorderedField I G :=
  { W with
    orientation := -W.orientation
    circles := { W.circles with orientation := -W.circles.orientation }
    isBoundary := W.isBoundary_reverse }

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- A map that preserves the orientations of two fields preserves those of their reverses. -/
theorem preserves_reverse {W' W : BorderedField I G} {f : W'.carrier → W.carrier}
    (h : W'.orientation.Preserves W.orientation f) :
    W'.reverse.orientation.Preserves W.reverse.orientation f :=
  Manifold.Orientation.preserves_neg_neg_iff.2 h

/-- A map of bordered fields: a bundle map `ψ` over an orientation-preserving embedding that
pulls the connection back and for which `r' = ψ⁻¹ r`: a point of the boundary of the source lies
over a point of the boundary of the target, and there `ψ` carries the value of `r'` to that of `r`.

See more: freed-quinn-finite-gauge-group p.15
See more: freed-classical-chern-simons p.28
Convention: the base map need not be onto, so that inclusions of parts of a disjoint union are maps of fields; as for bordered fields, the boundary section stands in place of basepoints on parametrised circles, so a map is asked to pull the section back, not to commute with parametrisations. -/
structure Hom (W' W : BorderedField I G) : Type where
  /-- The map of surfaces. -/
  base : W'.carrier → W.carrier
  /-- It is smooth. -/
  contMDiff_base : ContMDiff W'.IY W.IY ∞ base
  /-- It is injective. -/
  injective_base : Function.Injective base
  /-- It preserves orientation. -/
  preserves : W'.orientation.Preserves W.orientation base
  /-- The map of bundles. -/
  map : W'.bundle.E → W.bundle.E
  /-- It pulls the connection back. -/
  mem_connectionMaps : map ∈ PrincipalBundle.connectionMaps W.connection W'.connection
  /-- It covers the map of surfaces. -/
  proj_map : ∀ q, W.bundle.proj (map q) = base (W'.bundle.proj q)
  /-- The boundary goes to the boundary, and over it the section is the pull-back of the section. -/
  map_boundarySection : ∀ x, ∃ y, W.incl y = base (W'.incl x) ∧
    W.boundarySection y = map (W'.boundarySection x)

/-- An isomorphism of bordered fields: a bundle map `ψ` over an orientation-preserving
diffeomorphism that pulls the connection back and carries the boundary section to the boundary
section, that is `ψ⁻¹ r = r'`: as sections, the images are equal exactly when the values at
corresponding points of the boundary are.

See more: freed-quinn-finite-gauge-group p.15
See more: freed-classical-chern-simons p.28 -/
structure Iso (W' W : BorderedField I G) : Type where
  /-- The diffeomorphism of surfaces. -/
  base : W'.carrier ≃ₘ⟮W'.IY, W.IY⟯ W.carrier
  /-- It preserves orientation. -/
  preserves : W'.orientation.Preserves W.orientation base
  /-- The map of bundles. -/
  map : W'.bundle.E → W.bundle.E
  /-- It pulls the connection back. -/
  mem_connectionMaps : map ∈ PrincipalBundle.connectionMaps W.connection W'.connection
  /-- It covers the diffeomorphism. -/
  proj_map : ∀ q, W.bundle.proj (map q) = base (W'.bundle.proj q)
  /-- It carries the boundary section to the boundary section. -/
  image_boundarySection : map '' range W'.boundarySection = range W.boundarySection

/-- A map of bordered fields is one of the fields with the opposite orientations too.

See more: freed-quinn-finite-gauge-group p.15
See more: freed-classical-chern-simons p.28 -/
@[reducible] def Hom.reverse {W' W : BorderedField I G} (h : Hom W' W) :
    Hom W'.reverse W.reverse :=
  { base := h.base
    contMDiff_base := h.contMDiff_base
    injective_base := h.injective_base
    preserves := preserves_reverse h.preserves
    map := h.map
    mem_connectionMaps := h.mem_connectionMaps
    proj_map := h.proj_map
    map_boundarySection := h.map_boundarySection }

/-- An isomorphism of bordered fields is one of the fields with the opposite orientations too.

See more: freed-quinn-finite-gauge-group p.15
See more: freed-classical-chern-simons p.28 -/
@[reducible] def Iso.reverse {W' W : BorderedField I G} (h : Iso W' W) :
    Iso W'.reverse W.reverse :=
  { base := h.base
    preserves := preserves_reverse h.preserves
    map := h.map
    mem_connectionMaps := h.mem_connectionMaps
    proj_map := h.proj_map
    image_boundarySection := h.image_boundarySection }

/-- The field `W` is the disjoint union `W₁ ⊔ W₂`, by two maps of fields: their surfaces, on
which the maps are local diffeomorphisms, share out the points of that of `W`, and their boundary
sections together give that of `W`.

See more: freed-quinn-finite-gauge-group p.15
See more: freed-classical-chern-simons p.28 -/
def IsUnion {W₁ W₂ W : BorderedField I G} (h₁ : Hom W₁ W) (h₂ : Hom W₂ W) : Prop :=
  IsCompl (range h₁.base) (range h₂.base) ∧
    h₁.map '' range W₁.boundarySection ∪ h₂.map '' range W₂.boundarySection =
      range W.boundarySection

/-- A bordered field `(Y, P, A, s)` cut along a closed oriented one-dimensional submanifold `S`
of the interior of `Y`, with a section `t` of `P` over `S`: the surface `Y^cut` with the pulled
back field, and the section `s` on `∂Y` and `t` on the two copies of `S` and `-S`, so that the
trivialisations of the two copies agree under their identification, as in (4.8).

See more: freed-quinn-finite-gauge-group p.15
See more: freed-classical-chern-simons p.28 -/
structure Cut (W : BorderedField I G) where
  /-- The submanifold. -/
  curve : BordismB.ClosedOrientedManifold 1
  /-- Its embedding. -/
  embedding : curve.carrier → W.carrier
  /-- The section over it. -/
  curveSection : curve.carrier → W.bundle.E
  /-- The section is smooth. -/
  contMDiff_curveSection : ContMDiff (𝓡 1) W.IQ ∞ curveSection
  /-- It is a section over the submanifold. -/
  proj_curveSection : ∀ x, W.bundle.proj (curveSection x) = embedding x
  /-- The field on the cut surface. -/
  cut : BorderedField I G
  /-- The gluing map of surfaces. -/
  glue : cut.carrier → W.carrier
  /-- It preserves orientation. -/
  preserves : cut.orientation.Preserves W.orientation glue
  /-- The gluing map of bundles. -/
  glueMap : cut.bundle.E → W.bundle.E
  /-- It pulls the connection back. -/
  glueMap_mem : glueMap ∈ PrincipalBundle.connectionMaps W.connection cut.connection
  /-- It covers the gluing map of surfaces. -/
  proj_glueMap : ∀ q, W.bundle.proj (glueMap q) = glue (cut.bundle.proj q)
  /-- The copy of the submanifold with its orientation. -/
  plus : curve.carrier → cut.circles.carrier
  /-- The copy of the submanifold with the opposite orientation. -/
  minus : curve.carrier → cut.circles.carrier
  /-- The first copy has the orientation of the submanifold. -/
  preserves_plus : curve.orientation.Preserves cut.circles.orientation plus
  /-- The second copy has the opposite orientation. -/
  reverses_minus : curve.orientation.Reverses cut.circles.orientation minus
  /-- The surface is cut along the submanifold. -/
  isCutAlong : Manifold.IsCutAlong W.IY cut.IY (𝓡 1) embedding glue (cut.incl ∘ plus)
    (cut.incl ∘ minus)
  /-- The section over the boundary of the cut surface is `s` over `∂Y` and `t` on the copies. -/
  glueMap_boundarySection :
    MapsTo glueMap (range cut.boundarySection) (range W.boundarySection ∪ range curveSection)

/-- A cut is a cut of the field with the opposite orientation, along the submanifold with the
opposite orientation.

See more: freed-quinn-finite-gauge-group p.15
See more: freed-classical-chern-simons p.28 -/
@[reducible] def Cut.reverse {W : BorderedField I G} (C : W.Cut) : W.reverse.Cut :=
  { curve := { C.curve with orientation := -C.curve.orientation }
    embedding := C.embedding
    curveSection := C.curveSection
    contMDiff_curveSection := C.contMDiff_curveSection
    proj_curveSection := C.proj_curveSection
    cut := C.cut.reverse
    glue := C.glue
    preserves := preserves_reverse C.preserves
    glueMap := C.glueMap
    glueMap_mem := C.glueMap_mem
    proj_glueMap := C.proj_glueMap
    plus := C.plus
    minus := C.minus
    preserves_plus := Manifold.Orientation.preserves_neg_neg_iff.2 C.preserves_plus
    reverses_minus := by
      unfold Manifold.Orientation.Reverses
      exact Manifold.Orientation.preserves_neg_neg_iff.2 C.reverses_minus
    isCutAlong := C.isCutAlong
    glueMap_boundarySection := C.glueMap_boundarySection }

end BorderedField

namespace SurfaceField

variable {I G}

/-- A field on a closed surface as a bordered field with empty boundary.

See more: freed-quinn-finite-gauge-group p.15
See more: freed-classical-chern-simons p.28 -/
@[reducible] def toBordered (S : SurfaceField I G) : BorderedField I G where
  EY := EuclideanSpace ℝ (Fin 2)
  HY := EuclideanSpace ℝ (Fin 2)
  IY := 𝓡 2
  carrier := S.surface.carrier
  finrank_eq := finrank_euclideanSpace_fin
  orientation := S.surface.orientation
  circles := BordismB.ClosedOrientedManifold.empty 1
  incl x := isEmptyElim x
  contMDiff_incl x := isEmptyElim x
  isBoundary := ⟨fun x => isEmptyElim x, Topology.IsEmbedding.of_subsingleton _,
    by rw [range_eq_empty, ModelWithCorners.Boundaryless.boundary_eq_empty],
    fun x => isEmptyElim x, by simp, fun x => isEmptyElim x⟩
  EQ := S.EQ
  HQ := S.HQ
  IQ := S.IQ
  bundle := S.bundle
  isSmooth := S.isSmooth
  connection := S.connection
  isConnection := S.isConnection
  boundarySection x := isEmptyElim x
  contMDiff_boundarySection x := isEmptyElim x
  proj_boundarySection x := isEmptyElim x

/-- An isomorphism of fields on closed surfaces as an isomorphism of bordered fields.

See more: freed-quinn-finite-gauge-group p.15
See more: freed-classical-chern-simons p.28 -/
@[reducible] def Iso.toBordered {S' S : SurfaceField I G} (h : Iso S' S) :
    BorderedField.Iso S'.toBordered S.toBordered where
  base := h.base
  preserves := h.preserves
  map := h.map
  mem_connectionMaps := h.mem_connectionMaps
  proj_map := h.proj_map
  image_boundarySection := by simp [range_eq_empty]

end SurfaceField

end ChernSimons
