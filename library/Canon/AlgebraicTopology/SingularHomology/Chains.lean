/-
Singular chains of a topological space with integer coefficients.
-/
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Singular chains

The singular chains of a space with integer coefficients, given by their values on the singular
simplices.  Chains with coefficients in a commutative ring are those of the complex
`TopCat.singularChainComplexOver`.

## Main definitions

* `TopCat.SingularChain X n`: the `n`-chains.
* `TopCat.singularBoundary X n`: the boundary of `(n + 1)`-chains.
* `TopCat.pushChain f n`: the map of `n`-chains that a continuous map induces.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace TopCat

variable (X : TopCat.{u})

/-- The *singular `n`-chains* of `X` with integer coefficients: the free abelian group on the
singular `n`-simplices, the continuous maps from the standard `n`-simplex to `X`.

See more: schwede-symmetric-spectra p.336
Convention: the integers are the only coefficients; `TopCat.singularChainComplexOver` has those of any commutative ring. A chain is a finitely supported function on the simplices. -/
abbrev SingularChain (n : ℕ) : Type u := (toSSet.obj X) _⦋n⦌ →₀ ℤ

/-- The *boundary* of singular chains: it takes each simplex to the alternating sum of its faces,
the one opposite to the first vertex with the sign `1`.

See more: schwede-symmetric-spectra p.336
Convention: the integers are the only coefficients; `TopCat.singularChainComplexOver` has the boundary over any commutative ring. -/
def singularBoundary (n : ℕ) : X.SingularChain (n + 1) →ₗ[ℤ] X.SingularChain n :=
  Finsupp.linearCombination ℤ fun σ =>
    ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single ((toSSet.obj X).δ i σ) 1

variable {X} in
/-- The map of singular chains that a continuous map `f` induces: it takes each simplex `σ` to
`f ∘ σ`.

See more: schwede-symmetric-spectra p.336
Convention: the integers are the only coefficients; `TopCat.singularChainComplexOver` has the map over any commutative ring. -/
def pushChain {Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    X.SingularChain n →ₗ[ℤ] Y.SingularChain n :=
  Finsupp.lmapDomain ℤ ℤ ((toSSet.map f).app (op ⦋n⦌))

end TopCat
