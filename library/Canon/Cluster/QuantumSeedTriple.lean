import Canon.Cluster.QuantumSeed

/-!
# Triples that are quantum seeds

Karuo and Korinman, after Muller and Berenstein–Zelevinsky, call a triple `(B, Λ, M)` of an
exchange matrix, a compatibility matrix and a toric frame a quantum seed when it meets three
requirements. The structure `Cluster.QuantumSeed` bundles such a triple with the proofs of the
requirements; this file states the condition on a bare triple.

## Main definitions

* `Cluster.IsQuantumSeed v ex B Λ M`: the triple `(B, Λ, M)` is a quantum seed in the skew
  field in which `M` takes its values, for the parameter `v` and the exchangeable indices `ex`.
-/

namespace Cluster

variable {k : Type*} [CommRing k] {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The triple `(B, Λ, M)` is a *quantum seed* in the skew field `F`, over the commutative ring
`k` with the unit `v` in the part of `A ^ (1 / 2)`, for the finite index set `ι` and its subset
`ex` of exchangeable indices. Here `B` is an integer matrix with rows `ι` and columns `ex`, `Λ` an
integer square matrix indexed by `ι`, and `M` a map from the lattice `ι → ℤ` to `F`. The triple
is a quantum seed when it is the triple of the three data of some `Cluster.QuantumSeed`, that
is when

* the rows of `B` in `ex` form a skew-symmetric matrix;
* `Λ` is skew-symmetric and `Λ * B` is the product of a diagonal matrix with positive diagonal
  and the matrix of the inclusion of `ex` in `ι`;
* `M α * M β = v ^ Λ(α, β) • M (α + β)` for all lattice vectors `α` and `β`, the `M α` are
  linearly independent over `k`, and every element of `F` is a fraction of two elements of
  their span.

See more: karuo-korinman-semi-weight p.33
See more: muller-skein-cluster-marked-surfaces p.28
See more: karuo-korinman-semi-weight p.33
See more: muller-skein-cluster-marked-surfaces p.28
Convention: the index set is any finite type in place of the numbers from `1` to `N`; the power of `v` is `v ^ Λ(α, β)` for `v = A ^ (1 / 2)`, the sign of the compatibility condition is `Λ * B = D * (inclusion)` with `D` positive, and the fractions have their denominator on the left. -/
def IsQuantumSeed (v : kˣ) (ex : Finset ι) (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ)
    (M : (ι → ℤ) → F) : Prop :=
  ∃ S : QuantumSeed v F ex, S.B = B ∧ S.Λ = Λ ∧ S.M = M

end Cluster
