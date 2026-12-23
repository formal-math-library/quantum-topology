import Canon.Cluster.ToricSeed
import Canon.Cluster.ExchangeMatrix
import Canon.QuantumGroup.QNumber

/-!
# Mutation of quantum seeds given by a toric frame and an exchange matrix

The mutation of a quantum seed of Berenstein and Zelevinsky in the direction of an exchangeable
index `k`: the exchange matrix is mutated at `k`, and the new toric frame is given on the
vectors with a nonnegative entry at `k` by a sum of values of the old frame with Gaussian
binomial coefficients, and on the other vectors by inversion.

## Main definitions

* `Cluster.ToricSeed.signedE B k ε`: the matrix `E_ε` of the mutation at `k`.
* `Cluster.ToricSeed.Labelling.mutationFrame S k ε`: the map `M'` built with the sign `ε`.
* `Cluster.ToricSeed.Labelling.mutation S k`: the mutation of the pair `S` in the direction
  `k`, the pair of the map `M'` and the mutated exchange matrix.
-/

namespace Cluster

open Skein Matrix

variable {L : Type*} [AddCommGroup L] [UniqueSums L] {ω : L →+ L →+ ℤ} {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The matrix `E_ε` of Berenstein and Zelevinsky for an integer matrix `B` with rows labelled
by `ι` and columns labelled by a subset `ex` of `ι`, an index `k` in `ex` and a sign `ε`. Its
entries outside the column of `k` are those of the identity matrix; in the column of `k`, the
entry in the row of `k` is `-1` and the entry in any other row `i` is `max 0 (-ε * B i k)`. -/
def ToricSeed.signedE {ex : Finset ι} (B : Matrix ι ex ℤ) (k : ex) (ε : ℤˣ) : Matrix ι ι ℤ :=
  Matrix.of fun i j =>
    if j = (k : ι) then (if i = (k : ι) then -1 else max 0 (-(ε : ℤ) * B i k))
    else if i = j then 1 else 0

/-- The sum `∑ p, (c k choose p)_t • M (E_ε c + ε p bᵏ)` over the natural numbers `p` from `0`
to `c k`, for a pair `(M, B)` of a toric frame and an exchange matrix, an exchangeable index
`k`, a sign `ε` and an integer vector `c`. Here `bᵏ` is the column of `B` at `k`, the
coefficients are the Gaussian binomial coefficients in `t = q ^ (d k / 2)`, the power `d k` of
`q ^ (1 / 2)`, and `d k` is the integer of the compatibility condition of the pair at `k`. The
entry `c k` is read as a natural number, negative entries as `0`. -/
noncomputable def ToricSeed.Labelling.mutationSum (S : ToricSeed.Labelling ω ι) (k : S.ex)
    (ε : ℤˣ) (c : ι → ℤ) :
    QuantumTorus.FractionField (LaurentPolynomial ℤ) ToricSeed.qHalf ω :=
  ∑ p ∈ Finset.range ((c k).toNat + 1),
    QuantumGroup.qBinomial (ToricSeed.qHalf ^ S.d k) (c k).toNat p •
      S.M (ToricSeed.signedE S.B k ε *ᵥ c + ((ε : ℤ) * (p : ℤ)) • fun i => S.B i k)

/-- The map `M'` of the mutation of a pair `(M, B)` of a toric frame and an exchange matrix in
the direction of the exchangeable index `k`, built with the sign `ε`. On a vector `c` with
`0 ≤ c k` it is the sum `∑ p, (c k choose p)_t • M (E_ε c + ε p bᵏ)` over `p` from `0` to `c k`,
with `t = q ^ (d k / 2)`; on the other vectors it is given by `M' (-c) = (M' c)⁻¹`. -/
noncomputable def ToricSeed.Labelling.mutationFrame (S : ToricSeed.Labelling ω ι) (k : S.ex)
    (ε : ℤˣ) (c : ι → ℤ) :
    QuantumTorus.FractionField (LaurentPolynomial ℤ) ToricSeed.qHalf ω :=
  if 0 ≤ c k then S.mutationSum k ε c else (S.mutationSum k ε (-c))⁻¹

/-- The mutation of a quantum seed of Berenstein and Zelevinsky in the direction of an
exchangeable index `k`. For a pair `(M, B)` of a toric frame `M` and an exchange matrix `B`
with rows labelled by `ι` and columns labelled by the subset `ex`, it is the pair `(M', B')`
where `B'` is the matrix mutation of `B` at `k`, and `M'` is the map with
`M' c = ∑ p, (c k choose p)_t • M (E_ε c + ε p bᵏ)`, the sum over `p` from `0` to `c k`, for
the vectors `c` with `0 ≤ c k`, and with `M' (-c) = (M' c)⁻¹` for these `c`. Here `bᵏ` is the
column of `B` at `k`, `E_ε` is the matrix that agrees with the identity matrix outside the
column of `k` and has there the entry `-1` in the row of `k` and `max 0 (-ε * B i k)` in any
other row `i`, the coefficients are the Gaussian binomial coefficients in `t = q ^ (d k / 2)`,
and `d k` is the positive entry of `Bᵀ * Λ_M` in the row and the column of `k`. The sign `ε` is
taken to be `1`.

See more: berenstein-zelevinsky-quantum-cluster p.12
See more: berenstein-zelevinsky-quantum-cluster p.11
See more: berenstein-zelevinsky-quantum-cluster p.11
Convention: the sign `ε` is `1`, the sign `-1` giving the same map; the ground ring `ℤ[q ^ (± 1 / 2)]` is the ring of Laurent polynomials over the integers, its variable standing for `q ^ (1 / 2)`, so that `q ^ (d k / 2)` is the power `d k` of the variable; the result is the pair of the new map and the new matrix, which is again a pair of a toric frame and a compatible exchange matrix. -/
noncomputable def ToricSeed.Labelling.mutation (S : ToricSeed.Labelling ω ι) (k : S.ex) :
    ((ι → ℤ) → QuantumTorus.FractionField (LaurentPolynomial ℤ) ToricSeed.qHalf ω) ×
      Matrix ι S.ex ℤ :=
  (S.mutationFrame k 1, matrixMutation (fun j : S.ex => (j : ι)) S.B k)

end Cluster
