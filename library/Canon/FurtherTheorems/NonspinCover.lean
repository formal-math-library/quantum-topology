/-
Spin structures on universal covers, and fundamental classes in spaces of type `K(π, 1)`.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Manifold.FundamentalCycle
import Canon.Manifold.SpinStructure
import Canon.Topology.EilenbergMacLane
import Canon.Topology.UniversalCover
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Homotopy.Equiv

/-!
# Spin structures on universal covers, and images of fundamental classes

The `S² × S²`-stable diffeomorphism class of a connected closed oriented 4-manifold `M` whose
universal cover has no spin structure is determined by its Euler characteristic, its signature,
its fundamental group and the image of its fundamental class in the homology of that group.  This
file defines what is said of `M` there.

A closed oriented manifold is, as in the theory of bordisms of the library, a bordism from the
empty manifold to itself.

## Main definitions

* `FurtherTheorems.NonspinCover.HasSpinUniversalCover I x`: the universal cover of the manifold `M` at
  the point `x` has a spin structure.
* `FurtherTheorems.NonspinCover.SameImageClass M N f g`: the maps `f : M → K` and `g : N → K` carry the
  fundamental classes of the closed manifolds `M` and `N` to the same homology class of `K`.
* `FurtherTheorems.NonspinCover.IsOrientationPreserving M N h`: the homotopy equivalence `h` of `M`
  and `N` carries the fundamental class of `M` to that of `N`.
* `FurtherTheorems.NonspinCover.IsClassifyingMap c`: the map `c` from `M` to a space of type
  `K(π₁(M), 1)` classifies the universal cover of `M`.
-/

open AlgebraicTopology CategoryTheory ContinuousMap Manifold MonoidalCategory
open scoped ContDiff

universe u

namespace FurtherTheorems.NonspinCover

/-- The universal cover of the smooth manifold `M` at the point `x` **has a spin structure**: there
is a universal covering `p : X → M` of the pointed space `(M, x)` by a smooth manifold `X`, with `p`
a local diffeomorphism, such that `X` with some orientation has a spin structure.

Convention: the base point `x` picks a component of `M`, and the covering is that of this component; for a connected `M` it is the universal cover of `M`.

See more: reutter-semisimple-4-dimensional p.2 -/
def HasSpinUniversalCover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type u} [TopologicalSpace M]
    [ChartedSpace H M] (x : M) : Prop :=
  ∃ (X : Type u) (_ : TopologicalSpace X) (_ : ChartedSpace H X) (_ : IsManifold I ∞ X)
    (_ : ConnectedSpace X) (p : X → M) (e : X) (o : Manifold.Orientation I X)
    (b : OrientedFrameBundle o),
    IsUniversalCovering p e x ∧ IsLocalDiffeomorph I I ∞ p ∧ Nonempty (SpinStructureB o b)

variable {m : ℕ} (M N : BordismB (𝟙_ (BordismB.ClosedOrientedManifold m))
  (𝟙_ (BordismB.ClosedOrientedManifold m)))

/-- The maps `f : M → K` and `g : N → K` of two closed oriented manifolds of the same dimension `n`
carry the fundamental classes to **the same class of `K`**: `f_*[M] = g_*[N]` in `Hₙ(K; ℤ)`.  In
terms of singular chains, the images of a fundamental cycle of `M` under `f` and of a fundamental
cycle of `N` under `g` differ by a boundary.

See more: reutter-semisimple-4-dimensional p.2 -/
def SameImageClass {K : Type} [TopologicalSpace K] (f : C(M.carrier, K)) (g : C(N.carrier, K)) :
    Prop :=
  ∃ (y : singularChain M.carrier (m + 1)) (z : singularChain N.carrier (m + 1))
    (w : singularChain K (m + 2)),
    IsFundamentalCycle M.orientation y ∧ IsFundamentalCycle N.orientation z ∧
      singularChainBoundary K (m + 2) w =
        singularChainPush (m + 1) f y - singularChainPush (m + 1) g z

/-- The homotopy equivalence `h` between the closed oriented manifolds `M` and `N` is **orientation
preserving**: `h_*[M] = [N]`.

See more: reutter-semisimple-4-dimensional p.2 -/
def IsOrientationPreserving (h : M.carrier ≃ₕ N.carrier) : Prop :=
  SameImageClass M N h.toFun (ContinuousMap.id N.carrier)

/-- The map `c` from the connected space `X` to `K` is a **classifying map of the universal cover**
of `X`: the space `K` is of type `K(π₁(X), 1)` and `c` induces an isomorphism of fundamental groups,
so that a universal covering of `K` pulls back to one of `X`.

See more: reutter-semisimple-4-dimensional p.2 -/
def IsClassifyingMap {X K : Type*} [TopologicalSpace X] [TopologicalSpace K] (c : C(X, K)) : Prop :=
  PathConnectedSpace X ∧ ∀ x : X, IsEilenbergMacLaneOneB (FundamentalGroup X x) K ∧
    Function.Bijective (FundamentalGroup.map c x)

end FurtherTheorems.NonspinCover
