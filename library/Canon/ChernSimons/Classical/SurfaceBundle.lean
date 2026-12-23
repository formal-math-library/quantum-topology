/-
The connections, gauge transformations and flat moduli of a bundle over a closed surface.
-/
import Canon.ChernSimons.Classical.Field
import Canon.Gauge.FlatConnectionSpace
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.GroupTheory.Subgroup.Center

/-!
# Connections on a bundle over a surface

For a principal bundle `P` over a closed oriented surface `Σ` the connections form an affine
space `𝒜` with translations `Ω¹(Σ; ad P)`, acted on by the gauge group `𝒢`. Smoothness of objects
on `𝒜` is tested on smooth families of connections with finite-dimensional parameters.

## Main definitions

* `ChernSimons.SurfaceBundle`: a principal bundle over a closed oriented surface.
* `ChernSimons.SurfaceBundle.Connection`, `ChernSimons.SurfaceBundle.Variation`,
  `ChernSimons.SurfaceBundle.field`: the space `𝒜`, its translations and the field of a point.
* `ChernSimons.SurfaceBundle.IsSmoothFamily`, `ChernSimons.SurfaceBundle.HasVariation`: smooth
  families in `𝒜` and their derivatives.
* `ChernSimons.SurfaceBundle.IsPullback`: the action of `𝒢` on `𝒜`.
* `ChernSimons.SurfaceBundle.IsLocallyConstantCentral`: the subgroup `Z` of `𝒢`.
* `ChernSimons.SurfaceBundle.IsStabiliserHomotopic`: the identity component of a stabiliser.
* `ChernSimons.SurfaceBundle.IsExactVariation`: the image of `d_A` on `Ω⁰(Σ; ad P)`.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]

/-- A smooth principal `G`-bundle `P` over a closed oriented surface `Σ`. A smooth map to `Σ` from a
manifold with a smooth right action of `G` is such a bundle exactly when it is a submersion onto `Σ`
whose fibres are free orbits (`ChernSimons.SurfaceBundle.exists_diffeomorph_iff`).

See more: freed-classical-chern-simons p.22 -/
structure SurfaceBundle where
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

namespace SurfaceBundle

variable {I G} (P : SurfaceBundle I G)

instance : NormedAddCommGroup P.EQ := P.normedAddCommGroupEQ

instance : NormedSpace ℝ P.EQ := P.normedSpaceEQ

instance : TopologicalSpace P.HQ := P.topologicalSpaceHQ

instance : ChartedSpace P.HQ P.bundle.E := P.chartedSpaceE

instance : IsManifold P.IQ ∞ P.bundle.E := P.isManifoldE

/-- The affine space `𝒜` of the connections on `P`. It is not empty, by theorem
`PrincipalBundle.IsSmooth.nonempty_connections`.

See more: freed-classical-chern-simons p.22
See more: freed-classical-chern-simons p.12
Convention: a connection is a one-form on the total space with values in the Lie algebra. -/
abbrev Connection : Type := P.bundle.connections I P.IQ P.isSmooth

/-- The translations `Ω¹(Σ; ad P)` of `𝒜`, its tangent vectors.  They are the one-forms on the
surface with values in the adjoint bundle, pulled back to the total space, by
`Checks.exists_surfaceVariation_iff`.

See more: freed-classical-chern-simons p.22
Convention: forms on the base with values in the adjoint bundle are equivariant horizontal forms on the total space. -/
abbrev Variation : Type := (P.bundle.connections I P.IQ P.isSmooth).direction

/-- The gauge group `𝒢` of `P`: the automorphisms of the bundle over the identity of `Σ`. They are
the maps `p ↦ p · g p` for the smooth maps `g` to the group that are equivariant for conjugation
(`ChernSimons.SurfaceBundle.existsUnique_equivariantMap`,
`ChernSimons.SurfaceBundle.exists_gauge_of_equivariantMap`). Under composition they are a group,
that of these maps `g` with pointwise multiplication
(`ChernSimons.SurfaceBundle.exists_mulEquiv_equivariantMaps`).

See more: freed-classical-chern-simons p.22
See more: freed-classical-chern-simons p.12 -/
abbrev Gauge : Type := P.bundle.GaugeTransformation P.IQ

/-- The field of a connection on `P`. The fields of two connections are isomorphic over the identity
of `Σ` exactly when a gauge transformation pulls the one connection back to the other
(`ChernSimons.SurfaceBundle.exists_iso_field_iff`).

See more: freed-classical-chern-simons p.22 -/
@[reducible] def field (A : P.Connection) : SurfaceField I G :=
  { surface := P.surface
    EQ := P.EQ
    HQ := P.HQ
    IQ := P.IQ
    bundle := P.bundle
    isSmooth := P.isSmooth
    connection := A.1
    isConnection := A.2 }

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A family of connections with parameters in the normed space `V` is smooth: the number
`A_v(w)` is smooth in the parameter and the tangent vector `w` together. Smoothness is local in
the parameter, so a family over a manifold is smooth exactly when its composites with the smooth
maps from a vector space to the manifold are
(`ChernSimons.SurfaceBundle.contMDiff_iff_forall_isSmoothFamily`). Equivalently, the connections
`A_v` are the slices of one connection on the product of `V` with the bundle that has no component
along the parameters (`ChernSimons.SurfaceBundle.isSmoothFamily_iff_exists_connection`).

See more: freed-classical-chern-simons p.15
See more: freed-classical-chern-simons p.14; freed-classical-chern-simons p.17
Convention: smoothness on the infinite-dimensional `𝒜` means smoothness on families with finite-dimensional parameters; the definition makes sense for any normed space of parameters, and parameters form a vector space, as a manifold of parameters does locally. -/
def IsSmoothFamily (γ : V → P.Connection) : Prop :=
  ContMDiff (𝓘(ℝ, V).prod P.IQ.tangent) 𝓘(ℝ, E) ∞ fun z : V × TangentBundle P.IQ P.bundle.E =>
    @id E ((γ z.1).1 z.2.1 z.2.2)

/-- The variation `a` is the derivative at `v` along `u` of a family of connections. A smooth family
has exactly one derivative in every direction, and it is linear in the direction
(`ChernSimons.SurfaceBundle.exists_hasVariation`, `ChernSimons.SurfaceBundle.HasVariation.unique`).

See more: freed-classical-chern-simons p.20 -/
def HasVariation (γ : V → P.Connection) (v u : V) (a : P.Variation) : Prop :=
  ∀ (q : P.bundle.E) (w : TangentSpace P.IQ q),
    HasDerivAt (fun t : ℝ => @id E ((γ (v + t • u)).1 q w)) (@id E (a.1 q w)) 0

/-- The connection `A'` is the transform `φ^*A` of `A` by the gauge transformation `φ`. Every gauge
transformation has exactly one transform of `A` (`ChernSimons.SurfaceBundle.exists_isPullback`), and
two connections are transforms of each other exactly when their fields are isomorphic over the
identity of `Σ` (`ChernSimons.SurfaceBundle.exists_iso_field_iff`).

See more: freed-classical-chern-simons p.22
See more: freed-classical-chern-simons p.12 -/
def IsPullback (φ : P.Gauge) (A' A : P.Connection) : Prop :=
  A'.1 = φ.pullback I A.1

/-- The gauge transformation lies in the subgroup `Z` of the locally constant transformations with
values in the centre of `G`: it is the action of a central element for each component of `Σ`. Over a
connected surface these are the elements of the centre of `G` (`Checks.CentralGauge.exists_equiv`),
and they fix every connection (`ChernSimons.SurfaceBundle.IsLocallyConstantCentral.isPullback`).

See more: freed-classical-chern-simons p.25
See more: freed-classical-chern-simons p.20
See more: freed-classical-chern-simons p.21
See more: standard notion (locally constant central gauge transformations)
Convention: the surface need not be connected, and each component has its own central element; on a connected surface this is the centre of `G`. -/
def IsLocallyConstantCentral (φ : P.Gauge) : Prop :=
  ∃ c : LocallyConstant P.surface.carrier G, (∀ x, c x ∈ Subgroup.center G) ∧
    ∀ q, φ.toDiffeomorph q = op (c (P.bundle.proj q)) • q

/-- The gauge transformation `φ` is joined to the identity by a smooth path of gauge
transformations that fix `A`: it lies in the identity component of the stabiliser of `A`.  For a
compact group `G`, as in the source, this is the connected component in the compact-open topology:
`ChernSimons.SurfaceBundle.isStabiliserHomotopic_iff_mem_connectedComponentIn`.

See more: freed-classical-chern-simons p.25
See more: freed-classical-chern-simons p.21
Convention: components of a stabiliser are path components for smooth paths. -/
def IsStabiliserHomotopic (A : P.Connection) (φ : P.Gauge) : Prop :=
  ∃ Φ : ℝ → P.Gauge, ContMDiff (𝓘(ℝ, ℝ).prod P.IQ) P.IQ ∞
      (fun z : ℝ × P.bundle.E => (Φ z.1).toDiffeomorph z.2) ∧
    (∀ t, P.IsPullback (Φ t) A A) ∧ (∀ q, (Φ 0).toDiffeomorph q = q) ∧
    ∀ q, (Φ 1).toDiffeomorph q = φ.toDiffeomorph q

/-- The variation `a` is exact at `A`: it is `d_A ξ = dξ + [A, ξ]` for a section `ξ` of the
adjoint bundle, read as an equivariant function on the total space. That is the covariant derivative
of `ξ`, its derivative along the horizontal vectors of `A`
(`ChernSimons.SurfaceBundle.isExactVariation_iff_horizontal`). For a compact group these are the
tangent vectors at `A` of its gauge orbit
(`ChernSimons.SurfaceBundle.isExactVariation_iff_exists_path`). The closed variations modulo the
exact ones are the tangent spaces of the part `M_*` of the moduli space of flat connections, that of
the smallest stabilisers (`ChernSimons.StarModuli.exists_moduli`).

See more: freed-classical-chern-simons p.20
See more: freed-classical-chern-simons p.21 -/
def IsExactVariation (A : P.Connection) (a : P.Variation) : Prop :=
  ∃ ξ : P.bundle.E → GroupLieAlgebra I G,
    ContMDiff P.IQ 𝓘(ℝ, E) ∞ (fun q => @id E (ξ q)) ∧
    (∀ (g : G) q, ξ (op g • q) = LieGroup.adjoint I G g⁻¹ (ξ q)) ∧
    ∀ q (w : TangentSpace P.IQ q),
      a.1 q w = @id (GroupLieAlgebra I G) (mfderiv P.IQ 𝓘(ℝ, E) (fun q => @id E (ξ q)) q w) +
        ⁅A.1 q w, ξ q⁆

end SurfaceBundle

end ChernSimons
