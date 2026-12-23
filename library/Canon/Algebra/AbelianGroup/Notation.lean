import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

open scoped TensorProduct

namespace AddCommGroup

section TwoTorsion

/-- `₂M` is the 2-torsion subgroup `ker(2 : M → M)` of an abelian group `M`: the elements `x`
with `2 • x = 0`. It expands to Mathlib's `AddSubgroup.torsionBy M 2` (`M[2]`), the underlying
additive subgroup of the `ℤ`-submodule `Submodule.torsionBy ℤ M 2`. This is the kernel of
multiplication by 2, not its image `2M`, and not the 2-primary torsion `⋃ₖ ker 2^k`.

See more: Bruner–Rognes, *The Adams spectral sequence for topological modular forms*, §12.1,
p. 503, prose.
Catalogue: ht-not-notation-m-for-the-2-torsion-subgroup-of-an-abelian-group-m. -/
scoped notation:max "₂" M:max => AddSubgroup.torsionBy M 2

end TwoTorsion

section MvPolynomialOver

/-- Polynomials over an abelian group `A` in the indeterminates `(X_i)_{i ∈ σ}`: the abelian group
`A ⊗_ℤ ℤ[X_i : i ∈ σ]`. Hazewinkel's polynomials in `n` indeterminates `X_1, …, X_n` over `A` are
`MvPolynomialOver (Fin n) A`. The tensor product is over `ℤ`, so torsion in `A` is kept:
`MvPolynomialOver σ (ZMod 2)` is `(ℤ/2)[X_i]`, not `0`. For `σ` empty it is `A ⊗ ℤ ≅ A`, the
constant polynomials.

See more: Hazewinkel, *Formal groups and applications*, §4.3, unnumbered (p. 22).
Catalogue: ht-not-polynomial-in-n-indeterminates-over-an-abelian-group. -/
abbrev MvPolynomialOver (σ : Type*) (A : Type*) [AddCommGroup A] : Type _ :=
  A ⊗[ℤ] MvPolynomial σ ℤ

namespace MvPolynomialOver

variable {σ : Type*} {A : Type*} [AddCommGroup A]

/-- The monomial `a X^m = a ⊗ X^m` with coefficient `a ∈ A` and exponent `m : σ →₀ ℕ`, as a
`ℤ`-linear map `A → A ⊗_ℤ ℤ[X_i : i ∈ σ]`. Every polynomial over `A` is a finite sum
`∑ₘ a_m X^m` of these; this is how Hazewinkel writes polynomials over an abelian group.

See more: Hazewinkel, *Formal groups and applications*, §4.3, unnumbered (p. 22).
Catalogue: ht-not-polynomial-in-n-indeterminates-over-an-abelian-group. -/
noncomputable def monomial (m : σ →₀ ℕ) : A →ₗ[ℤ] MvPolynomialOver σ A :=
  (TensorProduct.mk ℤ A _).flip (MvPolynomial.monomial m 1)

end MvPolynomialOver

end MvPolynomialOver

end AddCommGroup
