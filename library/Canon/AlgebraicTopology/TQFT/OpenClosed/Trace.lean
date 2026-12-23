import Canon.RingTheory.Frobenius.Gorenstein
import Mathlib.Algebra.MvPolynomial.Equiv

open TensorProduct

noncomputable section

universe u w

namespace MvPolynomial

variable {σ K : Type*} [Field K] [Fintype σ] [DecidableEq σ]

/-- `τ` is the Grothendieck residue trace `Res_0[· dx / (∂₁w⋯∂ₙw)]` on the Milnor algebra
`A = 𝒪₀/(∂ᵢw)` of `w`, by the Scheja–Storch characterisation. For some Bezoutian matrix `D` of
`(∂ᵢw)`, that is `∂ᵢw(x) − ∂ᵢw(y) = Σⱼ Dᵢⱼ(x, y)(xⱼ − yⱼ)` in `K[x, y]`, `(τ ⊗ id)(det D) = 1`
in `A`. Here `K[x, y] = MvPolynomial (σ ⊕ σ) K` is read by `sumAlgEquiv` as polynomials in `x`
with coefficients in `K[y]`, and `τ` is applied to the `x`-monomials. The condition does not
depend on the choice of `D`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, prose, eq. (2).
See more: Kock, Frobenius algebras and 2D topological quantum field theories, Example 2.3.7.
Catalogue: qt-con-grothendieck-residue-pairing. -/
def IsGrothendieckResidue (w : MvPolynomial σ K) (τ : MilnorAlgebra w →ₗ[K] K) : Prop :=
  ∃ D : Matrix σ σ (MvPolynomial (σ ⊕ σ) K),
    (∀ i, rename Sum.inl (pderiv i w) - rename Sum.inr (pderiv i w) =
      ∑ j, D i j * (X (Sum.inl j) - X (Sum.inr j))) ∧
    algebraMap (MvPolynomial σ K) (MilnorAlgebra w)
      ((AddMonoidAlgebra.coeff (sumAlgEquiv K σ σ D.det)).sum fun m c =>
        τ (algebraMap (MvPolynomial σ K) (MilnorAlgebra w) (monomial m 1)) • c) = 1

open scoped Classical in
/-- The Grothendieck residue trace `Tr(a) = Res_0[a dx / (∂₁w⋯∂ₙw)]` on the Milnor algebra of
`w`: the unique `K`-linear form satisfying `IsGrothendieckResidue w`. It exists and is unique
(and is a non-degenerate trace) when `0` is an isolated critical point of `w`. It is `0` when no
unique such form exists.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, prose, eq. (2).
See more: Kock, Frobenius algebras and 2D topological quantum field theories, Example 2.3.7.
Catalogue: qt-con-grothendieck-residue-pairing. -/
def grothendieckResidue (w : MvPolynomial σ K) : MilnorAlgebra w →ₗ[K] K :=
  if h : ∃! τ, IsGrothendieckResidue w τ then h.exists.choose else 0

end MvPolynomial

end
