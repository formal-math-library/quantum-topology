import Canon.Cluster.ExchangeMatrix
import Mathlib.Data.Int.Basic

/-!
# Cluster Donaldson–Thomas transformations

The tropical points of a cluster Poisson variety move under a mutation by a piecewise linear
rule.  Goncharov and Shen call a cluster transformation from a quiver to itself a cluster
Donaldson–Thomas transformation when its tropicalisation sends every positive basic point to
the negative one.

## Main definitions

* `Cluster.tropicalXMutation`: the tropical mutation of the coordinates of a tropical point.
* `Cluster.IsClusterDTSequence`: a sequence of mutations and a relabelling form a cluster
  Donaldson–Thomas transformation.
* `Cluster.HasClusterDTTransformation`: there is such a transformation.
-/

namespace Cluster

variable {I : Type*} [DecidableEq I]

/-- The **tropical cluster Poisson mutation** at `k`: the point with the coordinates `x` in the
seed with the matrix `ε` has, in the mutated seed, the coordinate `-x k` at `k` and the coordinate
`x i - ε i k * min 0 (-sgn (ε i k) * x k)` at every other `i`.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.35
Convention: the tropical semifield is `ℤ` with the minimum as the sum; any integer matrix is allowed. -/
def tropicalXMutation (ε : Matrix I I ℤ) (k : I) (x : I → ℤ) : I → ℤ :=
  fun i => if i = k then -x k else x i - ε i k * min 0 (-Int.sign (ε i k) * x k)

/-- The coordinates of a tropical point after the mutations of the list, the first one first, each
made with the matrix of the seed that it is applied to. -/
def tropicalXRun : Matrix I I ℤ → List I → (I → ℤ) → I → ℤ
  | _, [], x => x
  | ε, k :: ks, x => tropicalXRun (matrixMutation id ε k) ks (tropicalXMutation ε k x)

/-- The mutations `ks`, the first one first, followed by the relabelling that gives the name `i` to
the vertex `π i`, form a **cluster Donaldson–Thomas transformation** of the seed with the matrix
`ε`: they lead back to the matrix `ε`, and for every `l` they carry the tropical point with the
coordinates `δ_{i l}` to the one with the coordinates `-δ_{i l}`.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.39
See more: goncharov-shen-donaldson-thomas-trasnsformations p.16
Convention: a cluster transformation is given by mutations followed by one relabelling, to which every composite of mutations and seed isomorphisms reduces; the index set may be empty, and then the identity is one. -/
def IsClusterDTSequence (ε : Matrix I I ℤ) (ks : List I) (π : Equiv.Perm I) : Prop :=
  (∀ i j, ks.foldl (matrixMutation id) ε (π i) (π j) = ε i j) ∧
    ∀ l i, tropicalXRun ε ks (Pi.single l 1) (π i) = -(Pi.single l (1 : ℤ) : I → ℤ) i

/-- The cluster Poisson variety of the seed with the matrix `ε` has a **cluster
Donaldson–Thomas transformation**.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.39
Convention: stated in one seed, as in the source; that the choice of seed does not matter is a theorem. -/
def HasClusterDTTransformation (ε : Matrix I I ℤ) : Prop :=
  ∃ ks π, IsClusterDTSequence ε ks π

end Cluster
