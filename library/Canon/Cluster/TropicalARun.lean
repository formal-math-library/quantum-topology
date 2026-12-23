import Canon.Cluster.ExchangeMatrix
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Int

/-!
# Tropical points of cluster `A`-varieties along paths of mutations

An integral tropical point of a cluster `A`-variety has integer coordinates in every seed, and
those in neighbouring seeds are related by the tropicalised exchange relation.

## Main definition

* `Cluster.tropicalARun ε ks a`: the coordinates after the mutations of the list `ks`.
-/

namespace Cluster

variable {I : Type*} [DecidableEq I] [Fintype I]

/-- The tropical exchange relation at `k`: the point with the coordinates `a` in the seed with
the matrix `ε` has in the mutated seed the coordinate
`-a k + min (∑ j, [ε k j]₊ * a j) (∑ j, [-ε k j]₊ * a j)` at `k` and `a i` at every other `i`. -/
def tropicalAMutation (ε : Matrix I I ℤ) (k : I) (a : I → ℤ) : I → ℤ :=
  Function.update a k
    (-a k + min (∑ j, max (ε k j) 0 * a j) (∑ j, max (-ε k j) 0 * a j))

/-- The **coordinates of an integral tropical point of the cluster `A`-variety after a sequence
of mutations**: the point with the coordinates `a` in the seed with the matrix `ε` is followed
through the mutations of the list, the first one first, each made with the matrix of the seed
that it is applied to.  One mutation changes the coordinate at `k` alone, to
`-a k + min (∑ j, [ε k j]₊ * a j) (∑ j, [-ε k j]₊ * a j)`.

See more: fock-goncharov-cluster-ensembles p.8
See more: goncharov-shen-donaldson-thomas-trasnsformations p.35
Convention: the tropical semifield is `ℤ` with the minimum as the sum, as for the X-variety in Goncharov and Shen; the maximum of Fock and Goncharov differs by the sign of all coordinates. -/
def tropicalARun : Matrix I I ℤ → List I → (I → ℤ) → I → ℤ
  | _, [], a => a
  | ε, k :: ks, a => tropicalARun (matrixMutation id ε k) ks (tropicalAMutation ε k a)

end Cluster
