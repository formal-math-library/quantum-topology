/-
Every surface with corners is isomorphic to one modelled on the quadrant.
-/
import Canon.Manifold.Orientation.ModelChange
import Canon.Lemmas.FactorizationHomology.QuadrantChart
import Canon.Lemmas.FactorizationHomology.SurfaceIso

/-!
# Surfaces modelled on the quadrant

The plane and the half-planes are open subsets of the quadrant, smoothly.  So a framed or
oriented surface with corners whose charts take values in the plane or in a half-plane is
isomorphic to one whose charts take values in the quadrant; this puts two surfaces in a common
model, as needed for their disjoint union.

## Main definitions and results

* `FactorizationHomology.Surface.mkQuadrant X t`: the surface given by a manifold `X` modelled
  on the quadrant and a framing or an orientation `t` of it.
* `FactorizationHomology.Surface.toQuadrant M`: the surface `M`, charted over the quadrant.
* `FactorizationHomology.Surface.exists_iso_toQuadrant`: it is isomorphic to `M` by a strict
  isomorphism.
-/

universe u

open CategoryTheory Set
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology

namespace Surface

variable {s : Bool}

/-- The degree of smoothness `1` is at most `∞`. -/
theorem one_le_infty : (1 : WithTop ℕ∞) ≤ ∞ := by
  simp

/-- The degree of smoothness `∞` is not `0`. -/
theorem infty_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by
  simp

/-- The surface given by a manifold `X` modelled on the quadrant, with a framing or an
orientation. -/
abbrev mkQuadrant (X : Type u) [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    [ChartedSpace (Orthant (Finset.univ : Finset (Fin 2))) X]
    [IsManifold (orthantCorners Finset.univ) ∞ X]
    (t : TangentialDatum s (orthantCorners Finset.univ) X) : Surface.{u} s where
  carrier := X
  model := Orthant Finset.univ
  corners := orthantCorners Finset.univ
  range_corners := ⟨Finset.univ, range_orthantCorners _⟩
  tangential := t

/-- A set of coordinates such that the model space of a surface is the subset of the plane
where these coordinates are nonnegative. -/
def cornerSet (M : Surface.{u} s) : Finset (Fin 2) :=
  Classical.choose M.range_corners

/-- The range of the model with corners of a surface is the subset of the plane where the
coordinates in its corner set are nonnegative. -/
theorem range_corners_eq (M : Surface.{u} s) :
    range M.corners = {y | ∀ i ∈ M.cornerSet, 0 ≤ y i} :=
  Classical.choose_spec M.range_corners

/-- The image of a point of a surface under its chart lies in the source of the chart of the model
space in the quadrant. -/
theorem chartAt_mem_quadrantChart_source (M : Surface.{u} s) (x : M) :
    chartAt M.model x x ∈ (quadrantChart M.corners M.range_corners_eq).source :=
  mem_univ _

/-- The points of a surface, to be charted over the quadrant. -/
abbrev QuadrantCarrier (M : Surface.{u} s) : Type u :=
  Manifold.ModelChange (quadrantChart M.corners M.range_corners_eq) M
    M.chartAt_mem_quadrantChart_source

/-- The surface charted over the quadrant is paracompact. -/
instance (M : Surface.{u} s) : ParacompactSpace (QuadrantCarrier M) :=
  inferInstanceAs (ParacompactSpace M)

/-- The surface charted over the quadrant is a smooth manifold with corners modelled on the
quadrant. -/
instance (M : Surface.{u} s) :
    IsManifold (orthantCorners Finset.univ) ∞ (QuadrantCarrier M) :=
  Manifold.ModelChange.isManifold M.corners (orthantCorners Finset.univ)
    (contMDiffOn_quadrantChart M.corners M.range_corners_eq)
    (contMDiffOn_quadrantChart_symm M.corners M.range_corners_eq) M
    M.chartAt_mem_quadrantChart_source

/-- The identity of a surface, as a diffeomorphism onto the surface charted over the
quadrant. -/
def quadrantDiffeo (M : Surface.{u} s) :
    M ≃ₘ^∞⟮M.corners, orthantCorners Finset.univ⟯ QuadrantCarrier M :=
  Manifold.ModelChange.diffeomorph M.corners (orthantCorners Finset.univ)
    (contMDiffOn_quadrantChart M.corners M.range_corners_eq)
    (contMDiffOn_quadrantChart_symm M.corners M.range_corners_eq) M
    M.chartAt_mem_quadrantChart_source

/-- The framing or the orientation of a surface, on the surface charted over the quadrant. -/
def quadrantTangential : {s : Bool} → (M : Surface.{u} s) →
    TangentialDatum s (orthantCorners Finset.univ) (QuadrantCarrier M)
  | true, M => ⟨Manifold.mapFraming (quadrantDiffeo M) infty_ne_zero M.framing,
      Manifold.isTangentFraming_mapFraming (quadrantDiffeo M) one_le_infty
        M.isTangentFraming_framing⟩
  | false, M => Manifold.ModelChange.orientation
      ((contMDiffOn_quadrantChart M.corners M.range_corners_eq).of_le one_le_infty)
      ((contMDiffOn_quadrantChart_symm M.corners M.range_corners_eq).of_le one_le_infty)
      M.orientation

/-- A surface, charted over the quadrant: the same points, with the charts followed by the
open embedding of the model space in the quadrant, and the same framing or orientation. -/
abbrev toQuadrant (M : Surface.{u} s) : Surface.{u} s :=
  mkQuadrant (QuadrantCarrier M) (quadrantTangential M)

/-- A surface is isomorphic, by a strict isomorphism, to the same surface charted over the
quadrant. -/
theorem exists_iso_toQuadrant : {s : Bool} → (M : Surface.{u} s) →
    ∃ e : M ≅ M.toQuadrant, Hom.IsStrict e.hom
  | true, M => by
    obtain ⟨e, he, -⟩ := exists_iso_of_framed M M.toQuadrant (quadrantDiffeo M) fun p v =>
      Manifold.mapFraming_apply (quadrantDiffeo M) infty_ne_zero M.framing p v
    exact ⟨e, he⟩
  | false, M => by
    obtain ⟨e, he, -⟩ := exists_iso_of_oriented M M.toQuadrant (quadrantDiffeo M)
      (Manifold.ModelChange.preserves_equiv (I' := orthantCorners Finset.univ)
        ((contMDiffOn_quadrantChart M.corners M.range_corners_eq).of_le one_le_infty)
        ((contMDiffOn_quadrantChart_symm M.corners M.range_corners_eq).of_le one_le_infty)
        M.orientation)
    exact ⟨e, he⟩

end Surface

end FactorizationHomology
