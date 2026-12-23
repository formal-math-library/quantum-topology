/-
Framed and oriented surfaces with corners.
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Compactness.Paracompact
import Canon.Manifold.Orientation
import Canon.Manifold.TangentFraming
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.FactorizationHomology.ModelDisk
import Canon.Lemmas.FactorizationHomology.FramingOpens
import Canon.Lemmas.FactorizationHomology.Orthant
import Canon.Lemmas.FactorizationHomology.ParacompactOpens

/-!
# Framed and oriented surfaces

Surfaces with corners that carry a framing or an orientation.

## Main definitions

* `FactorizationHomology.Surface s`: surfaces with corners that carry a framing (when `s` is
  `true`) or an orientation (when `s` is `false`).
* `FactorizationHomology.Surface.restrict M U`: an open subset of a surface, as a surface.
* `FactorizationHomology.Surface.disk s σ`, `FactorizationHomology.Surface.plane s`: the model
  disks, the plane, the half-planes and the quadrant, with their standard framing or
  orientation.
-/

universe u

open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology

/-- The tangential structures of the kind `s` on a manifold of dimension two: its framings
when `s` is `true`, its orientations when `s` is `false`. -/
def TangentialDatum (s : Bool) {H : Type} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H) (M : Type u) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] : Type u :=
  match s with
  | true => {F : (p : M) → EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace I p //
      Manifold.IsTangentFraming F}
  | false => Manifold.Orientation I M

/-- A *surface with corners* carrying a tangential structure of the kind `s`: a framing when
`s` is `true` (the surfaces written `fr`), an orientation when `s` is `false` (written `or`).

The underlying space is Hausdorff and paracompact.  It has a smooth atlas whose charts take
values in a model space `model` which `corners` identifies with a closed subset of the plane
of the form `{y | y i ≥ 0 for i ∈ σ}`, for a set `σ` of coordinates: the plane, a half-plane or
a quadrant.  The points whose chart coordinates have `k` vanishing coordinates among those of
`σ` form the boundary (`k = 1`) and the corners (`k = 2`).  A framing is a trivialisation of the
tangent bundle, `Manifold.IsTangentFraming`; an orientation is a `Manifold.Orientation`.

See more: bzbj-integrating-quantum-groups p.16
Convention: the kind `s` is a truth value, `true` for framings and `false` for orientations; all charts of one surface take values in one model, the plane, a half-plane or a quadrant, as a surface with charts in several of them has an atlas in the quadrant. -/
structure Surface (s : Bool) : Type (u + 1) where
  /-- The underlying set of points. -/
  carrier : Type u
  /-- The topology. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- The space is Hausdorff. -/
  [t2Space : T2Space carrier]
  /-- The space is paracompact. -/
  [paracompactSpace : ParacompactSpace carrier]
  /-- The model space in which the charts take values. -/
  model : Type
  /-- The topology of the model space. -/
  [topologicalSpaceModel : TopologicalSpace model]
  /-- The identification of the model space with a closed subset of the plane. -/
  corners : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) model
  /-- The model space is the plane, a half-plane or a quadrant. -/
  range_corners : ∃ σ : Finset (Fin 2), Set.range corners = {y | ∀ i ∈ σ, 0 ≤ y i}
  /-- The atlas. -/
  [chartedSpace : ChartedSpace model carrier]
  /-- The changes of charts are smooth. -/
  [isManifold : IsManifold corners ∞ carrier]
  /-- The framing or the orientation. -/
  tangential : TangentialDatum s corners carrier

namespace Surface

variable {s : Bool}

instance : CoeSort (Surface.{u} s) (Type u) := ⟨carrier⟩

instance (M : Surface.{u} s) : TopologicalSpace M := M.topologicalSpace

instance (M : Surface.{u} s) : T2Space M := M.t2Space

instance (M : Surface.{u} s) : ParacompactSpace M := M.paracompactSpace

instance (M : Surface.{u} s) : TopologicalSpace M.model := M.topologicalSpaceModel

instance (M : Surface.{u} s) : ChartedSpace M.model M := M.chartedSpace

instance (M : Surface.{u} s) : IsManifold M.corners ∞ M := M.isManifold

/-- A surface is locally compact. -/
instance locallyCompactSpace (M : Surface.{u} s) : LocallyCompactSpace M :=
  haveI : LocallyCompactSpace M.model := M.corners.locallyCompactSpace
  ChartedSpace.locallyCompactSpace M.model M

/-- The orientation of an oriented surface. -/
def orientation (M : Surface.{u} false) : Manifold.Orientation M.corners M :=
  M.tangential

/-- The framing of a framed surface: the linear isomorphisms from the plane onto the tangent
spaces. -/
def framing (M : Surface.{u} true) (p : M) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace M.corners p :=
  M.tangential.1 p

theorem isTangentFraming_framing (M : Surface.{u} true) : Manifold.IsTangentFraming M.framing :=
  M.tangential.2

/-- Every open subset of a surface is paracompact. -/
instance paracompactSpace_opens (M : Surface.{u} s) (U : TopologicalSpace.Opens M) :
    ParacompactSpace U :=
  haveI : LocallyCompactSpace M.model := M.corners.locallyCompactSpace
  haveI : SecondCountableTopology M.model := M.corners.secondCountableTopology
  FactorizationHomology.paracompactSpace_opens (H := M.model) U

/-- The framing of a framed surface restricts to a framing of each open subset. -/
theorem isTangentFraming_framing_opens (M : Surface.{u} true) (U : TopologicalSpace.Opens M) :
    Manifold.IsTangentFraming (I := M.corners) fun p : U => M.framing p :=
  isTangentFraming_opens M.isTangentFraming_framing U

/-- The restriction to an open subset of the framing or of the orientation of a surface. -/
def restrictTangential : {s : Bool} → (M : Surface.{u} s) →
    (U : TopologicalSpace.Opens M) → TangentialDatum s M.corners U
  | true, M, U => ⟨fun p => M.framing p, M.isTangentFraming_framing_opens U⟩
  | false, M, U => M.orientation.restrictOpens U

/-- The open subset `U` of the surface `M`, as a surface: its charts are the restrictions of
the charts of `M`, and its framing or orientation is the restriction of that of `M`. -/
def restrict (M : Surface.{u} s) (U : TopologicalSpace.Opens M) : Surface.{u} s where
  carrier := U
  model := M.model
  corners := M.corners
  range_corners := M.range_corners
  tangential := M.restrictTangential U

/-- The two coordinate vector fields are a framing of a model disk. -/
theorem isTangentFraming_disk (σ : Finset (Fin 2)) :
    Manifold.IsTangentFraming (I := orthantCorners σ) fun _ : ModelDisk.{u} (Orthant σ) =>
      LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ModelDisk.isTangentFraming_refl (orthantCorners σ)

/-- The standard framing or the standard orientation of a model disk. -/
def diskTangential : (s : Bool) → (σ : Finset (Fin 2)) →
    TangentialDatum s (orthantCorners σ) (ModelDisk.{u} (Orthant σ))
  | true, σ => ⟨fun _ => LinearEquiv.refl ℝ _, isTangentFraming_disk σ⟩
  | false, σ => ModelDisk.orientation (orthantCorners σ) ((Manifold.Orientation.euclidean 2).toFun 0)

/-- The model disk with corners in the coordinates `σ`: the subset of the plane where the
coordinates in `σ` are nonnegative, in the universe `u`, with its standard framing, given by
the two coordinate vector fields, or its standard orientation, for which these are a positive
basis.  For `σ = ∅` it is the plane `ℝ²`, for `σ = {1}` the half-plane `ℝ × ℝ≥0` and for
`σ = {0, 1}` the quadrant `ℝ≥0 × ℝ≥0`: the disks `ℝ^k × ℝ≥0^(2-k)` with `k = 2, 1, 0`.

See more: bzbj-integrating-quantum-groups p.16
Convention: the coordinates that are nonnegative are named by a set `σ` of indices; the value at `σ = {0}`, the half-plane `ℝ≥0 × ℝ`, is not among the disks of the source. -/
def disk (s : Bool) (σ : Finset (Fin 2)) : Surface.{u} s where
  carrier := ModelDisk.{u} (Orthant σ)
  t2Space :=
    haveI : T2Space (Orthant σ) := (orthantCorners σ).isClosedEmbedding.isEmbedding.t2Space
    inferInstance
  paracompactSpace :=
    haveI : ParacompactSpace (Orthant σ) :=
      (orthantCorners σ).isClosedEmbedding.paracompactSpace
    inferInstance
  model := Orthant σ
  corners := orthantCorners σ
  range_corners := ⟨σ, range_orthantCorners σ⟩
  tangential := diskTangential s σ

/-- The plane `ℝ²` with its standard framing, given by the two coordinate vector fields, or its
standard orientation, for which these are a positive basis.

See more: bzbj-integrating-quantum-groups p.16 -/
def plane (s : Bool) : Surface.{u} s :=
  disk s ∅

end Surface

end FactorizationHomology
