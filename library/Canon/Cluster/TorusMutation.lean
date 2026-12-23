import Canon.Cluster.Seed
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fintype.EquivFin

/-!
# Cluster mutations of the seed tori

A seed `i = (I, J, ε, d)` of Fock and Goncharov has a seed `X`-torus, with one coordinate `X_j`
for each `j` in `J`, and a seed `A`-torus, with one coordinate `A_j` for each `j` in `I`.  The
mutation of the seed in the direction of an index `k` in `J` keeps the sets `I` and `J`, and it
gives a positive rational map `μ_k` from each torus of `i` to the same torus of the mutated
seed: the cluster `X`-mutation and the cluster `A`-mutation.  The formulas for the pullbacks of
the coordinates use no subtraction, so the maps have values on the points of the tori in every
semifield; they are given here in this way.

## Main definitions

* `Cluster.Seed.torusMutation s k`: the cluster `X`-mutation and the cluster `A`-mutation of the
  seed `s` in the direction `k`, as maps of the families of coordinates of the points.
-/

namespace Cluster.Seed

variable {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Semifield K]

/-- The cluster `X`-mutation and the cluster `A`-mutation: the two positive rational maps `μ_k`
that the mutation of a seed `i = (I, J, ε, d)` in the direction of an index `k` of `J` induces,
from the seed `X`-torus of `i` to that of the mutated seed `i' = μ_k(i)`, and from the seed
`A`-torus of `i` to that of `i'`.  The seed `i'` has the index sets `I` and `J` of `i`.

* The first map is the `X`-mutation.  The seed `X`-torus has the coordinates `X_j` for `j` in
  `J`, and `μ_k^* X_k' = X_k⁻¹` and `μ_k^* X_j' = X_j * (1 + X_k ^ (-sgn ε_jk)) ^ (-ε_jk)` for
  `j ≠ k`, with `sgn 0 = 0`.
* The second map is the `A`-mutation.  The seed `A`-torus has the coordinates `A_j` for `j` in
  `I`, and `μ_k^* A_j' = A_j` for `j ≠ k`, while
  `A_k * μ_k^* A_k' = ∏_{j : ε_kj > 0} A_j ^ ε_kj + ∏_{j : ε_kj < 0} A_j ^ (-ε_kj)`, where an
  empty product is `1`.

See more: fock-goncharov-cluster-ensembles p.8
See more: fock-goncharov-moduli-local-systems p.154
Convention: a positive rational map of split tori is given on the points with values in any semifield `K`, a point being the family of its coordinates, by the formulas for the pullbacks of the coordinates of `i'`; `0⁻¹ = 0` where a denominator vanishes. -/
def torusMutation (s : Seed I) (k : s.J) : ((s.J → K) → s.J → K) × ((I → K) → I → K) :=
  (fun x j => if j = k then (x k)⁻¹ else x j * (1 + x k ^ (-Int.sign (s.ε j k))) ^ (-s.ε j k),
    fun a => Function.update a ↑k
      ((∏ j with 0 < s.ε k j, a j ^ s.ε k j + ∏ j with s.ε k j < 0, a j ^ (-s.ε k j)) / a k))

end Cluster.Seed
