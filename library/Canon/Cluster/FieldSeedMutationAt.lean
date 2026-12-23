import Canon.Cluster.ExchangeMatrix
import Canon.Cluster.FieldSeed
import Mathlib.Algebra.BigOperators.Fin

/-!
# Seed mutation in a field of rational functions

The mutation of a seed of Berenstein and Zelevinsky's account of cluster algebras of geometric
type in the direction of one of its exchangeable labels, as a map on the families and matrices
that give the seeds.

## Main definitions

* `Cluster.SkewSymmetrizableSeed.mutationAt`: the mutation of a family and a matrix at an
  exchangeable label.
-/

namespace Cluster

namespace SkewSymmetrizableSeed

variable {F : Type*} [Field F] {m : ℕ}

/-- **Seed mutation** at the exchangeable label `k`, written `μ_k`: it assigns to the family
`x = (x₁, …, x_m)` and the matrix `B = (b_ij)`, with columns labelled by the set `ex` of the
exchangeable labels, the pair `(x', B')` in which `x'` is `x` with the element `x_k` replaced by
the element `x'_k` of the exchange relation
`x_k x'_k = ∏_{b_ik > 0} x_i ^ b_ik + ∏_{b_ik < 0} x_i ^ (-b_ik)`,
and `B'` is the matrix mutation of `B` at `k`.

See more: berenstein-zelevinsky-quantum-cluster p.4
See more: berenstein-zelevinsky-quantum-cluster p.4
Convention: the new element is the quotient of the sum of the two monomials by `x_k`, so it is `0` if `x_k = 0`, which no seed presents; a map on labelled pairs, for every family in a field and every integer matrix, the seeds of `Cluster.SkewSymmetrizableSeed` being such pairs up to relabelling. -/
def mutationAt {ex : Finset (Fin m)} (k : ex) (x : Fin m → F) (B : Matrix (Fin m) ex ℤ) :
    (Fin m → F) × Matrix (Fin m) ex ℤ :=
  (Function.update x k ((∏ i, x i ^ (B i k).toNat + ∏ i, x i ^ (-B i k).toNat) / x k),
    matrixMutation (fun j : ex => (j : Fin m)) B k)

end SkewSymmetrizableSeed

end Cluster
