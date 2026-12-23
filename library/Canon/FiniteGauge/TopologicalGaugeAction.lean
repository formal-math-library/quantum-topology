/-
Topological actions of a finite gauge group on three-manifolds with boundary.
-/
import Canon.Bordism.Ends
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Fields of a finite gauge group on three-manifolds

A field of a finite gauge group `G` on a three-manifold is a homomorphism to `G` from the
fundamental group of each connected component.

## Main definitions

* `FiniteGauge.BasedThreeManifold`: a compact oriented three-manifold with base points and paths.
* `FiniteGauge.BasedThreeManifold.IsBoundaryFunctional`: a function of fields that factors through
  their boundary values.
-/

open scoped Manifold ContDiff

noncomputable section

universe u

namespace FiniteGauge

/-- A compact oriented smooth three-manifold, possibly with boundary, together with a base point
in each connected component, a point in each component of the boundary and a path from that
point to the base point of its component. It is an auxiliary record of these data and nothing
more; the manifold lies in `Type`, and a component of the boundary is a connected component of
the boundary as a subspace. -/
structure BasedThreeManifold where
  /-- The set of points of the manifold. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 3) carrier]
  [isManifold : IsManifold (𝓡∂ 3) ∞ carrier]
  /-- The orientation of the manifold. -/
  orientation : Manifold.Orientation (𝓡∂ 3) carrier
  /-- The base point of each connected component. -/
  base : ConnectedComponents carrier → carrier
  mk_base : ∀ c, ConnectedComponents.mk (base c) = c
  /-- The chosen point of each component of the boundary. -/
  boundaryPoint : ConnectedComponents ((𝓡∂ 3).boundary carrier) → (𝓡∂ 3).boundary carrier
  mk_boundaryPoint : ∀ j, ConnectedComponents.mk (boundaryPoint j) = j
  /-- The chosen path from the point of a boundary component to the base point. -/
  boundaryPath : ∀ j, Path (boundaryPoint j : carrier)
    (base (ConnectedComponents.mk (boundaryPoint j : carrier)))

namespace BasedThreeManifold

variable (D : BasedThreeManifold) {G : Type u} [Group G]

instance : TopologicalSpace D.carrier := D.topologicalSpace

instance : T2Space D.carrier := D.t2Space

instance : CompactSpace D.carrier := D.compactSpace

instance : ChartedSpace (EuclideanHalfSpace 3) D.carrier := D.chartedSpace

instance : IsManifold (𝓡∂ 3) ∞ D.carrier := D.isManifold

/-- A field: a homomorphism from the fundamental group of every component, at its base point. -/
abbrev Field (G : Type u) [Group G] : Type u :=
  ∀ c : ConnectedComponents D.carrier, FundamentalGroup D.carrier (D.base c) →* G

variable {D}

/-- The restriction of a field to the boundary: at each component of the boundary, the composite
of the field with the map of fundamental groups given by the inclusion and the chosen path. -/
def restriction (fld : D.Field G) (j : ConnectedComponents ((𝓡∂ 3).boundary D.carrier)) :
    FundamentalGroup ((𝓡∂ 3).boundary D.carrier) (D.boundaryPoint j) →* G :=
  (fld _).comp ((FundamentalGroup.fundamentalGroupMulEquivOfPath
    (D.boundaryPath j)).toMonoidHom.comp
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (D.boundaryPoint j)))

/-- A function of fields is a boundary functional when fields with the same restriction to the
boundary have the same value. -/
def IsBoundaryFunctional {A : Type*} (f : D.Field G → A) : Prop :=
  ∀ ⦃fld fld' : D.Field G⦄, restriction fld = restriction fld' → f fld = f fld'

/-- The field conjugated on each component by an element of the group. -/
def Field.conj (g : ConnectedComponents D.carrier → G) (fld : D.Field G) : D.Field G :=
  fun c => (MulAut.conj (g c)).toMonoidHom.comp (fld c)

variable (D) in
/-- The same manifold with the base point of each component moved to the end of a path, and the
paths of the boundary components continued along these paths. -/
def rebase (x : ConnectedComponents D.carrier → D.carrier)
    (p : ∀ c, Path (D.base c) (x c)) : BasedThreeManifold where
  carrier := D.carrier
  orientation := D.orientation
  base := x
  mk_base c := by
    have h : IsPreconnected (Set.range (p c)) :=
      (isConnected_range (p c).continuous).isPreconnected
    exact ((ConnectedComponents.coe_eq_coe'.2
      (h.subset_connectedComponent ⟨0, (p c).source⟩ ⟨1, (p c).target⟩))).trans (D.mk_base c)
  boundaryPoint := D.boundaryPoint
  mk_boundaryPoint := D.mk_boundaryPoint
  boundaryPath j := (D.boundaryPath j).trans (p _)

/-- The field on the rebased manifold: the field read along the paths. -/
def Field.rebase {x : ConnectedComponents D.carrier → D.carrier}
    (p : ∀ c, Path (D.base c) (x c)) (fld : D.Field G) : (D.rebase x p).Field G :=
  fun c => (fld c).comp (FundamentalGroup.fundamentalGroupMulEquivOfPath (p c)).symm.toMonoidHom

variable (D) in
/-- An embedding of a manifold with choices as an open and closed part of another: an injective
orientation-preserving local diffeomorphism that carries base points to base points, and the
point and path of each boundary component to those of its image. -/
structure Embedding (D₁ : BasedThreeManifold) where
  /-- The map of points. -/
  toFun : D₁.carrier → D.carrier
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ toFun
  injective : Function.Injective toFun
  preserves : D₁.orientation.Preserves D.orientation toFun
  base_eq : ∀ c, D.base (ConnectedComponents.mk (toFun (D₁.base c))) = toFun (D₁.base c)
  boundaryPath_eq : ∀ j (h : toFun (D₁.boundaryPoint j) ∈ (𝓡∂ 3).boundary D.carrier) t,
    D.boundaryPath (ConnectedComponents.mk ⟨_, h⟩) t = toFun (D₁.boundaryPath j t)

/-- The restriction of a field to an embedded part. -/
def Embedding.pull {D₁ : BasedThreeManifold} (e : D.Embedding D₁) (fld : D.Field G) : D₁.Field G :=
  fun c => (fld _).comp (FundamentalGroup.mapOfEq
    ⟨e.toFun, e.isLocalDiffeomorph.contMDiff.continuous⟩ (e.base_eq c).symm)

end BasedThreeManifold

end FiniteGauge

open FiniteGauge
