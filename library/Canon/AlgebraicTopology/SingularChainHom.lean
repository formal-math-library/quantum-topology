/-
Integral singular chains, given by their coefficients, as chains of Mathlib's singular complex.
-/
import Canon.AlgebraicTopology.SingularChain
import Canon.AlgebraicTopology.SingularChainComplex

/-!
# Singular chains given by their coefficients, in Mathlib's singular chain complex

An integral singular chain of the library is a finitely supported integer function on the
singular simplices.  Mathlib's singular chain complex with coefficients in the `ℤ`-module `ℤ` has
as chains in each degree a coproduct of copies of `ℤ` indexed by the singular simplices, and its
elements are reached through morphisms from the coefficient module.

## Main definitions

* `AlgebraicTopology.singularChainHom z`: the chain `∑ z σ • σ` of Mathlib's singular chain
  complex given by a finitely supported integer function `z` on the singular simplices, as a
  morphism from the coefficient module.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {d : ℕ}

/-- The integral singular `d`-chain `z` of `X`, a finitely supported integer function on the
singular `d`-simplices, as a chain of Mathlib's singular chain complex with coefficients in `ℤ`:
the morphism from the coefficient module to the module of `d`-chains that picks the chain
`∑ z σ • σ`. -/
noncomputable def singularChainHom (z : singularChain X d) :
    ModuleCat.of ℤ (ULift.{u} ℤ) ⟶
      ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).X d :=
  z.sum fun σ n => n • (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ

end AlgebraicTopology
