/-
Closed oriented manifolds and collared oriented bordisms between them.
-/
import Canon.Bordism.HalfLine
import Canon.Manifold.Orientation.Prod
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Oriented bordisms

The objects and the morphism representatives of the oriented bordism category.

## Main definitions

* `BordismB.ClosedOrientedManifold m`: a closed oriented smooth manifold of dimension `m`.
* `BordismB M N`: an oriented bordism of dimension `m + 1` from `M` to `N`, with collars of its
  two ends.
* `BordismB.Equiv W W'`: the bordisms `W` and `W'` are diffeomorphic, by an orientation-preserving
  diffeomorphism which respects the collars near the boundary.

The oriented bordism category of dimension `m + 1` has the closed oriented `m`-manifolds as
objects and the classes of bordisms under `BordismB.Equiv` as morphisms.

## Implementation notes

Gluing two bordisms along a common end needs a smooth structure near the seam.  We follow the
first way of Remark 2.2 of Carqueville and Runkel: every bordism carries collars of its ends,
and the diffeomorphisms which identify bordisms respect the collars near the boundary.  No
manifold structure on the boundary is used; the collars carry the identification of the ends and
their orientations.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- A closed oriented smooth manifold of dimension `m`: a compact Hausdorff space with a smooth
atlas modelled on `ℝ^m` (so without boundary) and an orientation.  For `m = 0` this is a finite
set of points, each with a sign.

See more: carqueville-runkel-introductory-lectures-tqft p.9 -/
structure ClosedOrientedManifold (m : ℕ) where
  /-- The set of points of the manifold. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin m)) carrier]
  [isManifold : IsManifold (𝓡 m) ∞ carrier]
  /-- The orientation of the manifold. -/
  orientation : Manifold.Orientation (𝓡 m) carrier

namespace ClosedOrientedManifold

variable {m : ℕ} (M : ClosedOrientedManifold m)

instance : TopologicalSpace M.carrier := M.topologicalSpace

instance : T2Space M.carrier := M.t2Space

instance : CompactSpace M.carrier := M.compactSpace

instance : ChartedSpace (EuclideanSpace ℝ (Fin m)) M.carrier := M.chartedSpace

instance : IsManifold (𝓡 m) ∞ M.carrier := M.isManifold

end ClosedOrientedManifold

end BordismB

/-- An oriented bordism of dimension `m + 1` from the closed oriented `m`-manifold `M` to `N`:
a compact oriented smooth manifold with boundary `W`, with a collar of each end.  The collars
`inCollar : [0, ∞) × M → W` and `outCollar : [0, ∞) × N → W` are diffeomorphisms onto disjoint
open subsets of `W`, and the boundary of `W` consists of the points `inCollar (0, x)` and
`outCollar (0, y)`.  For the product orientation of `[0, ∞) × M`, the in-collar preserves
orientation and the out-collar reverses it.

See more: carqueville-runkel-introductory-lectures-tqft p.9
Convention: collars as in Remark 2.2, first way: the maps of (2.15) are the collars at half-line coordinate 0; the half-line comes first in the product orientation, so the boundary, oriented with the outward normal first, is `M` reversed together with `N`. -/
structure BordismB {m : ℕ} (M N : BordismB.ClosedOrientedManifold m) where
  /-- The set of points of the bordism. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace (m + 1)) carrier]
  [isManifold : IsManifold (𝓡∂ (m + 1)) ∞ carrier]
  /-- The orientation of the bordism. -/
  orientation : Manifold.Orientation (𝓡∂ (m + 1)) carrier
  /-- The collar of the incoming end; the first coordinate points into the bordism. -/
  inCollar : EuclideanHalfSpace 1 × M.carrier → carrier
  /-- The collar of the outgoing end; the first coordinate points into the bordism. -/
  outCollar : EuclideanHalfSpace 1 × N.carrier → carrier
  isLocalDiffeomorph_inCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ inCollar
  injective_inCollar : Function.Injective inCollar
  preserves_inCollar : (BordismB.halfLine.prod M.orientation).Preserves orientation inCollar
  isLocalDiffeomorph_outCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ outCollar
  injective_outCollar : Function.Injective outCollar
  reverses_outCollar : (BordismB.halfLine.prod N.orientation).Reverses orientation outCollar
  disjoint_range : Disjoint (Set.range inCollar) (Set.range outCollar)
  boundary_eq : (𝓡∂ (m + 1)).boundary carrier =
    inCollar '' {p | p.1.1 0 = 0} ∪ outCollar '' {p | p.1.1 0 = 0}

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N)

instance : TopologicalSpace W.carrier := W.topologicalSpace

instance : T2Space W.carrier := W.t2Space

instance : CompactSpace W.carrier := W.compactSpace

instance : ChartedSpace (EuclideanHalfSpace (m + 1)) W.carrier := W.chartedSpace

instance : IsManifold (𝓡∂ (m + 1)) ∞ W.carrier := W.isManifold

/-- Two bordisms from `M` to `N` are equivalent when there is an orientation-preserving
diffeomorphism between them which agrees with the collars near the boundary: it carries
`W.inCollar (t, x)` to `W'.inCollar (t, x)` and `W.outCollar (t, y)` to `W'.outCollar (t, y)`
whenever `t < ε`, for some `ε > 0`.

See more: carqueville-runkel-introductory-lectures-tqft p.9
Convention: with collars as data (Remark 2.2, first way), diagram (2.16) is asked of the collars near the boundary: the diffeomorphism carries collar to collar where the half-line coordinate is small. -/
def Equiv (W W' : BordismB M N) : Prop :=
  ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier,
    W.orientation.Preserves W'.orientation ψ ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (W.inCollar p) = W'.inCollar p) ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (W.outCollar p) = W'.outCollar p)

end BordismB
