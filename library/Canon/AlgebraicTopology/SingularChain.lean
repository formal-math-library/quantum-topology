import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Singular chains as finite integer combinations of singular simplices

The integral singular `n`-chains of a topological space `X` are taken here as the finitely
supported integer functions on the singular `n`-simplices of `X`, the `n`-simplices of Mathlib's
singular simplicial set `TopCat.toSSet`.  This is the free abelian group on the singular
simplices, the group of `n`-chains of the singular chain complex with integer coefficients, in a
form in which single chains can be written down and evaluated on cochains: a cochain
`φ`, a function on singular simplices, takes the value `Finsupp.linearCombination ℤ φ z` on the
chain `z`.

## Main definitions

* `AlgebraicTopology.singularChain X n`: the group of integral singular `n`-chains.
* `AlgebraicTopology.singularChainBoundary X n`: the boundary from `n`-chains to
  `(n - 1)`-chains, the alternating sum of the faces.
* `AlgebraicTopology.singularChainsIn X S n`: the chains carried by a subset `S`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable (X : Type u) [TopologicalSpace X]

/-- The integral singular `n`-chains of `X`: the finitely supported integer functions on the
singular `n`-simplices of `X`, that is, the formal finite sums of singular simplices with integer
coefficients. -/
abbrev singularChain (n : ℕ) : Type u :=
  (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ ℤ

/-- The boundary of singular chains, from `n`-chains to `(n - 1)`-chains: a singular simplex
`σ` of dimension `m + 1` goes to `∑ i, (-1) ^ i • d_i σ`, the alternating sum of its `m + 2`
faces, and the boundary of a `0`-chain is zero. -/
noncomputable def singularChainBoundary (n : ℕ) :
    singularChain X n →ₗ[ℤ] singularChain X (n - 1) :=
  match n with
  | 0 => 0
  | m + 1 => ∑ i : Fin (m + 2), ((-1 : ℤ) ^ (i : ℕ)) •
      Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.obj (TopCat.of X)).δ i)

/-- The singular `n`-chains of `X` carried by the subset `S`: the combinations of singular
simplices lying in `S`, that is, the image of the chains of the subspace `S` under the
inclusion. -/
noncomputable def singularChainsIn (S : Set X) (n : ℕ) : Submodule ℤ (singularChain X n) :=
  LinearMap.range (Finsupp.lmapDomain ℤ ℤ
    ((TopCat.toSSet.map (TopCat.ofHom ((ContinuousMap.id X).restrict S))).app (op ⦋n⦌)))

end AlgebraicTopology
