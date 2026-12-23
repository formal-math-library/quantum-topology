import Canon.Bordism.Ends
import Canon.Manifold3.ConnectedSum
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Topology.Homotopy.Equiv

/-!
# Homotopy spheres

Homotopy `n`-spheres are closed oriented smooth `n`-manifolds homotopy equivalent to `S^n`. Their
classes up to h-cobordism form the group `Θ^n` of Kervaire and Milnor, in which the sum of two
classes is that of a connected sum.

## Main definitions

* `ComplementaryLemmas.IsHomotopySphere M`: the closed oriented manifold `M` is a homotopy sphere.
* `ComplementaryLemmas.IsHCobordant M N`: the closed oriented manifolds `M` and `N` are h-cobordant.
* `ComplementaryLemmas.HomotopySphereGroup n`: the group `Θ^n`.
-/

open BordismB
open scoped ContinuousMap

namespace ComplementaryLemmas

variable {n : ℕ}

/-- A homotopy `n`-sphere is a closed oriented smooth `n`-manifold that is homotopy equivalent to the
sphere `S^n`.

See more: watanabe-smale-conjecture-disproof p.8 -/
def IsHomotopySphere (M : ClosedOrientedManifold n) : Prop :=
  Nonempty (M.carrier ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- Closed oriented manifolds `M` and `N` are h-cobordant if there is an oriented bordism from `M` to
`N` for which the inclusions of both ends are homotopy equivalences.

See more: watanabe-smale-conjecture-disproof p.8 -/
def IsHCobordant (M N : ClosedOrientedManifold n) : Prop :=
  ∃ W : BordismB M N, (∃ e : M.carrier ≃ₕ W.carrier, e.toFun = W.inEnd) ∧
    ∃ e : N.carrier ≃ₕ W.carrier, e.toFun = W.outEnd

/-- The relations of the group `Θ^n`: `[P] = [M] + [N]` for all homotopy spheres `M`, `N` and `P` such
that `P` is h-cobordant to an oriented connected sum of `M` and `N`. -/
def HomotopySphereGroup.relations (n : ℕ) :
    AddSubgroup (FreeAbelianGroup {M : ClosedOrientedManifold n // IsHomotopySphere M}) :=
  .closure {x | ∃ (M N P : {M : ClosedOrientedManifold n // IsHomotopySphere M})
    (Q : ClosedOrientedManifold n),
      Manifold3.IsConnectedSum M.1.orientation N.1.orientation Q.orientation ∧
        IsHCobordant Q P.1 ∧ x = .of P - (.of M + .of N)}

/-- The group `Θ^n` of h-cobordism classes of homotopy `n`-spheres, with the connected sum as
addition. It is presented by a generator for every homotopy `n`-sphere and the relations
`HomotopySphereGroup.relations n`. Every element is the class of a homotopy sphere, since `M` with
its orientation reversed is an inverse of `M`.

See more: watanabe-smale-conjecture-disproof p.8 -/
abbrev HomotopySphereGroup (n : ℕ) : Type 1 :=
  FreeAbelianGroup {M : ClosedOrientedManifold n // IsHomotopySphere M} ⧸
    HomotopySphereGroup.relations n

end ComplementaryLemmas
