import Canon.AlgebraicTopology.SingularCohomology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Eilenberg–MacLane spaces with a fundamental class

A space `K` is an Eilenberg–MacLane space `K(A, n)` when its homotopy groups are trivial in all
dimensions but `n`, where the group is `A`. The isomorphism of `π_n(K)` with `A` is the evaluation
of a class of `H^n(K; A)`, the fundamental class. Here the evaluation is replaced by the pullback
to the `n`-sphere, so that no generator of the homology of the sphere has to be chosen.

## Main definitions

* `EilenbergMacLane.IsFundamentalClass`: a space `K(A, n)` and its fundamental class.
-/

open AlgebraicTopology Metric
open scoped Topology

namespace EilenbergMacLane

/-- A space `K` is an Eilenberg–MacLane space `K(A, n)` and `ι` is its fundamental class: the space
is not empty, its homotopy groups at all points are trivial in the dimensions `m ≠ n`, and every
class of `H^n(S^n; A)` is the pullback of `ι` along a map from the `n`-sphere to `K` that is unique
up to homotopy. For `m = 0` the homotopy group is the set of path components. -/
structure IsFundamentalClass {K : Type} [TopologicalSpace K] {A : Type} [AddCommGroup A] {n : ℕ}
    (ι : singularCohomologyB ℤ K A n) : Prop where
  nonempty : Nonempty K
  subsingleton : ∀ m ≠ n, ∀ k : K, Subsingleton (π_ m K k)
  exists_map_eq : ∀ a : singularCohomologyB ℤ (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) A n,
    ∃ f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, K), singularCohomologyB.map ℤ A n f ι = a
  homotopic : ∀ f g : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, K),
    singularCohomologyB.map ℤ A n f ι = singularCohomologyB.map ℤ A n g ι → f.Homotopic g

end EilenbergMacLane
