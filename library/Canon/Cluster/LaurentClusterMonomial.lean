import Canon.Cluster.LogCanonical

/-!
# Cluster monomials with invertible frozen variables

On a cluster variety of type `A` the frozen variables are invertible, so a cluster monomial has
non-negative exponents at the exchangeable labels and any integer exponents at the frozen ones.

## Main definition

* `Cluster.SkewSymmetrizableSeed.laurentClusterMonomials`: these monomials.
-/

namespace Cluster.SkewSymmetrizableSeed

/-- The **cluster monomials** on the cluster variety with initial labelled seed `S`: the monomials
`∏ i, u i ^ a i` in the extended cluster `u` of one seed reached from `S` with `0 ≤ a i` for every
exchangeable label `i`; the exponents of the frozen variables are any integers.

See more: ghkk-canonical-bases-cluster p.49
Convention: a monomial of the torus of a seed is written as its value in the field of the initial seed; stated for every pair of a family and an integer matrix in a field, the source's case being a seed. -/
def laurentClusterMonomials {F : Type*} [Field F] {m : ℕ} {ex : Finset (Fin m)}
    (S : (Fin m → F) × Matrix (Fin m) ex ℤ) : Set F :=
  {z | ∃ T, LabelledReachable S T ∧ ∃ a : Fin m → ℤ, (∀ i ∈ ex, 0 ≤ a i) ∧
    ∏ i, T.1 i ^ a i = z}

end Cluster.SkewSymmetrizableSeed
