/-
Quantum cluster coordinates and c-vectors along a sequence of mutations.
-/
import Canon.Cluster.CoordinateSeed.Mutation
import Canon.Cluster.QuantumXVariety
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor

/-!
# Sequences of mutations: exchange matrices, quantum coordinates, c-vectors

A sequence `k₁, …, k_N` of mutable vertices of a seed gives the seeds
`μ_{k_j} ⋯ μ_{k₁}` of the given one.  For these this file records the exchange matrix, the quantum
cluster `X`-coordinates in terms of those of the given seed, and the c-vectors.

## Main definitions

* `Cluster.mutatedExchange ε ks`: the exchange matrix after the mutations `ks`.
* `Cluster.coordinatesAlong q ε X ks`: the quantum coordinates after the mutations `ks`.
* `Cluster.cVectors ε ks`: the c-vectors of all the vertices after the mutations `ks`.
* `Cluster.cVectorsAlong ε ks`: for each mutation of the sequence, the c-vector of the mutated
  vertex in the seed to which it is applied.
-/

namespace Cluster

variable {I : Type*} [DecidableEq I]

/-- The exchange matrix of the seed `μ_{k_N} ⋯ μ_{k₁}` of a seed with exchange matrix `ε`, for the
sequence `ks = [k₁, …, k_N]`: the matrices of the successive mutations of
`Cluster.CoordinateSeed.mutate`, applied in the order of the list.

See more: schrader-shapiro-cluster-realization-u p.4 -/
def mutatedExchange (ε : I → I → ℚ) (ks : List I) : I → I → ℚ :=
  ks.foldl CoordinateSeed.mutateExchange ε

/-- The quantum cluster coordinates of the seed `μ_{k_N} ⋯ μ_{k₁}` in terms of the coordinates
`X` of a seed with exchange matrix `ε`, in a division ring with the central element `q`, for the
sequence `ks = [k₁, …, k_N]`.  One mutation at `k` sends `X k` to `(X k)⁻¹` and `X i`, for
`i ≠ k` and `e = ε k i`, to `X i` times the product over `r = 1, …, |e|` of the
`1 + q ^ (2 r - 1) X k` if `e < 0`, and of the `(1 + q ^ (2 r - 1) (X k)⁻¹)⁻¹` if `e > 0`; the
next mutation is made on the new coordinates with the matrix changed by the mutation rule of
exchange matrices: entries in row or column `k` change sign, another entry `ε i j` gains
`|ε i k| ε k j` when `ε i k ε k j > 0` and is kept otherwise.

See more: schrader-shapiro-cluster-realization-u p.5
Convention: matrices mutate by the rule of p.4, spelled out above; as on p.5 `X i X k = q ^ (2 ε k i) X k X i`; `ε k i` is an integer as `k` is unfrozen (else the floor is used); multipliers are `1`; as in any division ring here, the inverse of `0` is `0`. -/
def coordinatesAlong {D : Type*} [DivisionRing D] (q : D) :
    (I → I → ℚ) → (I → D) → List I → I → D
  | _, X, [] => X
  | ε, X, k :: ks =>
    coordinatesAlong q (CoordinateSeed.mutateExchange ε k)
      (fun i => if i = k then (X k)⁻¹
        else X i * IsQuantumXVariety.mutationFactor q (X k) ⌊ε k i⌋) ks

/-- The exchange matrix `(ε | 1)` of a seed with principal coefficients, as a matrix on two copies
of `I`: `ε` on the first copy, the identity from the first to the second, minus the identity back
and `0` on the second copy, whose indices are frozen. -/
def principalExtension (ε : I → I → ℚ) : I ⊕ I → I ⊕ I → ℚ
  | .inl i, .inl j => ε i j
  | .inl i, .inr j => if i = j then 1 else 0
  | .inr i, .inl j => if i = j then -1 else 0
  | .inr _, .inr _ => 0

/-- The c-vectors of the seed `μ_{k_N} ⋯ μ_{k₁}` relative to the seed with exchange matrix `ε`,
for the sequence `ks = [k₁, …, k_N]`: the rows of the right-hand square block of the matrix
obtained from `(ε | 1)`, the exchange matrix with principal coefficients, by these mutations.
The c-vector of the vertex `i` is the row of `i`.

See more: ghkk-canonical-bases-cluster p.53
Convention: `ε i j = {e i, e j} d j` as there, so this block mutates with `ε i k` as the exponent of the row of `i`; every vertex has a c-vector; its entries are integers when the rows and columns of the mutated vertices are (else their floors are taken). -/
def cVectors (ε : I → I → ℚ) (ks : List I) : I → I → ℤ := fun i j =>
  ⌊mutatedExchange (principalExtension ε) (ks.map Sum.inl) (.inl i) (.inr j)⌋

/-- The c-vectors of the vertices that are mutated along a sequence `ks = [k₁, …, k_N]`, relative
to the seed with exchange matrix `ε` to which the sequence is applied: the `j`-th is the c-vector
of `k_j` in the seed `μ_{k_{j-1}} ⋯ μ_{k₁}`.

See more: ghkk-canonical-bases-cluster p.53; schrader-shapiro-cluster-realization-u p.5
Convention: one c-vector per mutation, as p.5 has dilogarithms; `ε` is indexed as on p.5 (`X i` picks up `X k` with exponent `ε k i`), the transpose of GHKK's and of `cVectors`'; while all of them are nonnegative they are the exponents of p.5's `μ'_{k_{j-1}} ⋯ μ'_{k₁} (X_{k_j})`. -/
def cVectorsAlong (ε : I → I → ℚ) (ks : List I) : List (I → ℤ) :=
  ks.mapIdx fun j k => cVectors (fun a b => ε b a) (ks.take j) k

end Cluster
