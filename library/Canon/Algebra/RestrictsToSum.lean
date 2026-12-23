import Mathlib.Algebra.Algebra.Hom
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Restriction of a matrix representation to a direct sum

## Main definition

* `AlgHom.RestrictsToSum f σ ρ`: the representation `σ`, restricted along `f`, is isomorphic to
  the direct sum of the representations `ρ ν`, each once.
-/

namespace AlgHom

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  {p : Type*} [Fintype p] [DecidableEq p] {ι : Type*} {n : ι → Type*} [∀ ν, Fintype (n ν)]
  [∀ ν, DecidableEq (n ν)]

/-- The *restriction* along `f : A →ₐ[R] B` of the matrix representation `σ` of `B` is the
direct sum of the matrix representations `ρ ν` of `A`, one summand for each index `ν`: some linear isomorphism from `R^p` to the product of the spaces `R^(n ν)`
carries the action of `f x` through `σ` to the action of `x` through `ρ ν` in each component.
This is how the branching of modules along an inclusion of algebras is stated.

See more: standard textbooks
Convention: the index type is not asked to be finite, the sum being read as the product of the spaces; the branching families in use are finite. -/
def RestrictsToSum (f : A →ₐ[R] B) (σ : B →ₐ[R] Matrix p p R)
    (ρ : ∀ ν, A →ₐ[R] Matrix (n ν) (n ν) R) : Prop :=
  ∃ e : (p → R) ≃ₗ[R] (∀ ν, n ν → R),
    ∀ x v ν, e ((σ (f x)).mulVec v) ν = (ρ ν x).mulVec (e v ν)

end AlgHom
