import Canon.Cluster.ExchangeMatrix
import Canon.Cluster.XMutation

/-!
# Composites of cluster Poisson mutations

A path of mutations carries the coordinates of a point in one seed to its coordinates in
another, the exchange matrix changing along the path.

## Main definition

* `Cluster.xMutationRun ε ks x`: the coordinates after the mutations of the list `ks`.
-/

namespace Cluster

/-- The **cluster Poisson transformation of a sequence of mutations**: the coordinates of the
point with the coordinates `x` in the seed with the matrix `ε` after the mutations of the list,
the first one first, each made by `Cluster.xMutationValue` with the matrix of the seed that it is
applied to.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.35
Convention: the values are computed in any field, so at a pole, where a denominator is zero, they are junk; they are meant for the points where none is. -/
def xMutationRun {I : Type*} [DecidableEq I] {K : Type*} [Field K] :
    Matrix I I ℤ → List I → (I → K) → I → K
  | _, [], x => x
  | ε, k :: ks, x => xMutationRun (matrixMutation id ε k) ks (xMutationValue ε k x)

end Cluster
