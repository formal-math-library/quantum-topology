import Canon.AlgebraicGeometry.DModule.InverseImage
import Mathlib.Algebra.MvPolynomial.PDeriv

noncomputable section

open CategoryTheory MulOpposite

universe u

namespace MvPolynomial

variable (k σ : Type u) [CommRing k]

/-- The principal antiautomorphism `P ↦ P^t` of `D_X = D(k^σ)` (Grothendieck operators on
`k[x_σ]`, for a finite set `σ`): the formal adjoint for the volume form `dx`, an involutive
anti-automorphism fixing functions, in particular `x_i^t = x_i`, with `∂_i^t = -∂_i`. This is `ρ`
for `Ω_X = O_X · dx`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §11, unnumbered, paragraph defining
D_{Y←X} and F_+.
Catalogue: rt-def-direct-image-functor-f-d-modules-via-bimodule-d-y-x. -/
structure PrincipalAntiautomorphism extends Algebra.SideChange k (MvPolynomial σ k) where
  /-- `∂_i^t = -∂_i`. -/
  adjoint_pderiv (i : σ) : adjoint (op (pderiv (R := k) i).toDiffOp) = -(pderiv i).toDiffOp

variable {k σ} {τ : Type u}

/-- The transfer bimodule `D_{Y←X}` of a polynomial map `F : X = k^σ → Y = k^τ`: the
`(D_X, D_Y)`-bimodule `D_{X→Y}` with both actions transposed by the principal antiautomorphisms.
`Q ∈ D_Y` acts by `P ↦ P ∘ Q^t` and `R ∈ D_X` by `P ↦ R^t ∘ P`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §11, unnumbered, paragraph defining
D_{Y←X} and F_+.
Catalogue: rt-def-direct-image-functor-f-d-modules-via-bimodule-d-y-x. -/
abbrev transferBimoduleLeft (tX : PrincipalAntiautomorphism k σ)
    (tY : PrincipalAntiautomorphism k τ) (F : τ → MvPolynomial σ k) : Type u :=
  Algebra.TransferLeft tX.toSideChange tY.toSideChange (aeval F)

/-- The direct image `F_+ M = D_{Y←X} ⊗_{D_X} M` of a left `D_X`-module along a polynomial map
`F : k^σ → k^τ`, a left `D_Y`-module: a functor `M_L(D_X) ⥤ M_L(D_Y)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §11, unnumbered, paragraph defining
D_{Y←X} and F_+.
Catalogue: rt-def-direct-image-functor-f-d-modules-via-bimodule-d-y-x. -/
abbrev dModuleDirectImage (tX : PrincipalAntiautomorphism k σ)
    (tY : PrincipalAntiautomorphism k τ) (F : τ → MvPolynomial σ k) :
    ModuleCat.{u} (Algebra.diffOp k (MvPolynomial σ k)) ⥤
      ModuleCat.{u} (Algebra.diffOp k (MvPolynomial τ k)) :=
  Algebra.directImage tX.toSideChange tY.toSideChange (aeval F)

end MvPolynomial
