import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Cluster `X`-mutation of coordinates with quadratic Poisson brackets

A rational Poisson variety may have rational coordinates `X_i`, indexed by a set `I`, whose
brackets are `{X_i, X_j} = ε_ij X_i X_j` for integers `ε_ij`.  The mutation in the direction of
an index `k` is the rational automorphism `μ_k` of the variety with `μ_k^* X_k = X_k⁻¹` and
`μ_k^* X_i = X_i (1 + X_k ^ (-sgn ε_ik)) ^ (-ε_ik)` for `i ≠ k`.  The functions `μ_k^* X_i` are
again rational coordinates indexed by `I`, and their brackets have the same form for the matrix
obtained from `ε` by matrix mutation in the direction `k`, so mutations can be iterated.

## Main definitions

* `Cluster.xMutationValue ε k x`: the rational functions `X_k⁻¹` and
  `X_i (1 + X_k ^ (-sgn ε_ik)) ^ (-ε_ik)` of the coordinates `x`.
* `Cluster.IsXMutation P ε x k μ`: the automorphism `μ` of the field of rational functions is
  the pullback by the mutation in the direction `k`, for the coordinates `x` with the brackets
  given by `ε`.
-/

namespace Cluster

/-- The family of the rational functions `X_k⁻¹` and, for `i ≠ k`,
`X_i * (1 + X_k ^ (-sgn ε_ik)) ^ (-ε_ik)` of a family `x` of elements `X_i` of a field, for an
integer matrix `ε` and an index `k`. -/
def xMutationValue {I : Type*} [DecidableEq I] {K : Type*} [Field K] (ε : Matrix I I ℤ) (k : I)
    (x : I → K) : I → K :=
  fun i => if i = k then (x k)⁻¹ else x i * (1 + x k ^ (-Int.sign (ε i k))) ^ (-ε i k)

/-- The cluster `X`-mutation in the direction `k`, as a relation: the automorphism `μ` is the
mutation `μ_k`, through its pullback of rational functions, of the rational Poisson variety with
the coordinates `x` and the matrix `ε`.

Here `K` is the field of rational functions of the variety over the field `F` of characteristic
zero, with its Poisson bracket `P`.  The relation holds when

* the functions `X_i = x i`, `i ∈ I`, are rational coordinates: they are algebraically
  independent over `F` and generate the field `K` over `F`;
* their brackets are `{X_i, X_j} = ε_ij X_i X_j`, with the integers `ε_ij`, which are
  then determined by the brackets and form a skew-symmetric matrix;
* the automorphism `μ` of `K` over `F` sends `X_k` to `X_k⁻¹` and `X_i`, for `i ≠ k`, to
  `X_i * (1 + X_k ^ (-sgn ε_ik)) ^ (-ε_ik)`.

Such an automorphism is unique, and it exists when `I` is finite.  The functions
`X_i' = μ X_i` are again rational coordinates; their brackets are
`{X_i', X_j'} = ε_ij' X_i' X_j'` for the matrix `ε'` obtained from `ε` by matrix mutation in the
direction `k`, and for them and `ε'` the mutation in the direction `k` is the inverse of `μ`.

See more: fock-goncharov-moduli-local-systems p.31
See more: fock-goncharov-cluster-ensembles p.8
See more: fock-goncharov-quantum-dilogarithm p.12
Convention: the ground field has characteristic zero, as in the sources, so that the brackets determine the integers `ε_ij`; the variety enters through its field `K` of rational functions with bracket `P`, and `μ_k` through its pullback `μ = μ_k^*`, an automorphism of `K` over `F`. -/
structure IsXMutation {F K : Type*} [Field F] [CharZero F] [Field K] [Algebra F K]
    (P : PoissonAlgebra F K)
    {I : Type*} [DecidableEq I] (ε : Matrix I I ℤ) (x : I → K) (k : I) (μ : K ≃ₐ[F] K) :
    Prop where
  /-- The coordinates are algebraically independent over the ground field. -/
  algebraicIndependent : AlgebraicIndependent F x
  /-- The coordinates generate the field of rational functions. -/
  adjoin_eq_top : IntermediateField.adjoin F (Set.range x) = ⊤
  /-- The brackets of the coordinates are quadratic, with the integer coefficients `ε_ij`. -/
  bracket_eq (i j : I) : P.bracket (x i) (x j) = (ε i j : K) * (x i * x j)
  /-- The automorphism sends the coordinates to their mutations in the direction `k`. -/
  apply_eq (i : I) : μ (x i) = xMutationValue ε k x i

end Cluster
