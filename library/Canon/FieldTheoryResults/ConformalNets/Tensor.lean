/-
Spatial tensor products of morphisms, and the symmetry and associativity maps between them.
-/
import Canon.VonNeumann.SpatialTensor
import Canon.ConformalNet.Net

/-!
# Tensor products of morphisms

Nets, defects and sectors are tensored objectwise, by the spatial tensor product of von Neumann
algebras and by the Hilbert tensor product of spaces. Here the maps that this induces are
described on the two factors: the tensor product of two maps, the exchange of the factors, the
reassociation of three factors and the removal of a trivial factor, for algebras and for operators.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsTensorMap`, `FieldTheoryResults.ConformalNets.IsExchangeMap`,
  `FieldTheoryResults.ConformalNets.IsReassociationMap`, `FieldTheoryResults.ConformalNets.IsRightUnitMap`: for
  algebras.
* `FieldTheoryResults.ConformalNets.IsTensorOperator`, `FieldTheoryResults.ConformalNets.IsExchangeOperator`,
  `FieldTheoryResults.ConformalNets.IsReassociationOperator`,
  `FieldTheoryResults.ConformalNets.IsRightUnitOperator`: for Hilbert spaces.
-/

open VonNeumannAlgebra
open scoped InnerProductSpace

noncomputable section

namespace FieldTheoryResults.ConformalNets

section Algebras

variable {M M' N N' R S T T' U P P' : VonNeumannAlgCat.{0}}

/-- `χ` is the **spatial tensor product** of `φ` and `ψ`: the isomorphisms `ι` and `ι'` identify its
source and its target with spatial tensor products, and there it carries `x ⊗ 1` to `φ x ⊗ 1` and
`1 ⊗ y` to `1 ⊗ ψ y`.

See more: bdh-conformal-nets-iv p.7 -/
structure IsTensorMap (ι : NormalStarAlgHom T.alg (spatialTensor M.alg N.alg))
    (ι' : NormalStarAlgHom T'.alg (spatialTensor M'.alg N'.alg))
    (φ : NormalStarAlgHom M.alg M'.alg) (ψ : NormalStarAlgHom N.alg N'.alg)
    (χ : NormalStarAlgHom T.alg T'.alg) : Prop where
  /-- On the first factor it is `φ`. -/
  left : ∀ z x, ι z = leftFactor _ x → ι' (χ z) = leftFactor _ (φ x)
  /-- On the second factor it is `ψ`. -/
  right : ∀ z y, ι z = rightFactor _ y → ι' (χ z) = rightFactor _ (ψ y)
  /-- The source is a spatial tensor product. -/
  source : Function.Bijective ι.toStarAlgHom
  /-- The target is a spatial tensor product. -/
  target : Function.Bijective ι'.toStarAlgHom

/-- `χ` **exchanges the two factors**: the isomorphisms `ι` and `ι'` identify its source and its
target with the spatial tensor products in the two orders, and there it carries `x ⊗ 1` to `1 ⊗ x`
and `1 ⊗ y` to `y ⊗ 1`.

See more: bdh-conformal-nets-iv p.7 -/
structure IsExchangeMap (ι : NormalStarAlgHom T.alg (spatialTensor M.alg N.alg))
    (ι' : NormalStarAlgHom T'.alg (spatialTensor N.alg M.alg))
    (χ : NormalStarAlgHom T.alg T'.alg) : Prop where
  /-- The first factor becomes the second. -/
  left : ∀ z x, ι z = leftFactor _ x → ι' (χ z) = rightFactor _ x
  /-- The second factor becomes the first. -/
  right : ∀ z y, ι z = rightFactor _ y → ι' (χ z) = leftFactor _ y
  /-- The source is a spatial tensor product. -/
  source : Function.Bijective ι.toStarAlgHom
  /-- The target is a spatial tensor product. -/
  target : Function.Bijective ι'.toStarAlgHom

/-- `χ` **moves the brackets** and keeps each of the three factors. The isomorphisms `ι`, `π`, `κ`
and `π'` identify `T` with the spatial tensor product of `M` and `N`, the source `P` with that of
`T` and `R`, `U` with that of `N` and `R`, and the target `P'` with that of `M` and `U`.

See more: bdh-conformal-nets-iv p.7 -/
structure IsReassociationMap (ι : NormalStarAlgHom T.alg (spatialTensor M.alg N.alg))
    (π : NormalStarAlgHom P.alg (spatialTensor T.alg R.alg))
    (κ : NormalStarAlgHom U.alg (spatialTensor N.alg R.alg))
    (π' : NormalStarAlgHom P'.alg (spatialTensor M.alg U.alg))
    (χ : NormalStarAlgHom P.alg P'.alg) : Prop where
  /-- The first factor is kept. -/
  left : ∀ x a p, ι a = leftFactor _ x → π p = leftFactor _ a → π' (χ p) = leftFactor _ x
  /-- The second factor is kept. -/
  middle : ∀ y a p b, ι a = rightFactor _ y → π p = leftFactor _ a → κ b = leftFactor _ y →
    π' (χ p) = rightFactor _ b
  /-- The third factor is kept. -/
  right : ∀ z p b, π p = rightFactor _ z → κ b = rightFactor _ z → π' (χ p) = rightFactor _ b
  /-- The first two factors have a spatial tensor product. -/
  source_left : Function.Bijective ι.toStarAlgHom
  /-- The source is its spatial tensor product with the third. -/
  source : Function.Bijective π.toStarAlgHom
  /-- The last two factors have a spatial tensor product. -/
  target_right : Function.Bijective κ.toStarAlgHom
  /-- The target is the spatial tensor product of the first with it. -/
  target : Function.Bijective π'.toStarAlgHom

/-- `χ` **removes a trivial factor** on the right: the isomorphism `ι` identifies its source with
the spatial tensor product of `M` with an algebra `S` of scalars, and there it carries `x ⊗ 1` to
`x`.

See more: bdh-conformal-nets-iv p.7 -/
structure IsRightUnitMap (ι : NormalStarAlgHom T.alg (spatialTensor M.alg S.alg))
    (χ : NormalStarAlgHom T.alg M.alg) : Prop where
  /-- The first factor is kept. -/
  left : ∀ z x, ι z = leftFactor _ x → χ z = x
  /-- The second factor consists of the scalars. -/
  scalar : ∀ y : S.Elements, ∃ c : ℂ, y = c • 1
  /-- The source is a spatial tensor product. -/
  source : Function.Bijective ι.toStarAlgHom

end Algebras

section Operators

variable {H H' K K' L L' G E P P' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [NormedAddCommGroup L]
  [InnerProductSpace ℂ L] [NormedAddCommGroup L'] [InnerProductSpace ℂ L'] [NormedAddCommGroup G]
  [InnerProductSpace ℂ G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup P]
  [InnerProductSpace ℂ P] [NormedAddCommGroup P'] [InnerProductSpace ℂ P']

/-- `c` is the tensor product of the operators `a` and `b`, between spaces identified with Hilbert
tensor products: it carries `ξ ⊗ η` to `a ξ ⊗ b η`.

See more: bdh-conformal-nets-iv p.9 -/
def IsTensorOperator (u : L ≃ₗᵢ[ℂ] HilbertTensor H K) (u' : L' ≃ₗᵢ[ℂ] HilbertTensor H' K')
    (a : H →L[ℂ] H') (b : K →L[ℂ] K') (c : L →L[ℂ] L') : Prop :=
  ∀ ξ η, u' (c (u.symm (tensorVector ξ η))) = tensorVector (a ξ) (b η)

/-- `c` exchanges the factors: it carries `ξ ⊗ η` to `η ⊗ ξ`.

See more: bdh-conformal-nets-iv p.9 -/
def IsExchangeOperator (u : L ≃ₗᵢ[ℂ] HilbertTensor H K) (u' : L' ≃ₗᵢ[ℂ] HilbertTensor K H)
    (c : L →L[ℂ] L') : Prop :=
  ∀ ξ η, u' (c (u.symm (tensorVector ξ η))) = tensorVector η ξ

/-- `c` moves the brackets: it carries `(ξ ⊗ η) ⊗ ζ` to `ξ ⊗ (η ⊗ ζ)`.

See more: bdh-conformal-nets-iv p.9 -/
def IsReassociationOperator (u : L ≃ₗᵢ[ℂ] HilbertTensor H K) (v : P ≃ₗᵢ[ℂ] HilbertTensor L E)
    (u' : G ≃ₗᵢ[ℂ] HilbertTensor K E) (v' : P' ≃ₗᵢ[ℂ] HilbertTensor H G)
    (c : P →L[ℂ] P') : Prop :=
  ∀ ξ η ζ, v' (c (v.symm (tensorVector (u.symm (tensorVector ξ η)) ζ))) =
    tensorVector ξ (u'.symm (tensorVector η ζ))

/-- `c` removes a line on the right, spanned by the vector `o`: it carries `ξ ⊗ o` to `ξ`.

See more: bdh-conformal-nets-iv p.9
Convention: it is used with a unit vector spanning the second space, where the condition determines the operator. -/
def IsRightUnitOperator (u : L ≃ₗᵢ[ℂ] HilbertTensor H K) (o : K) (c : L →L[ℂ] H) : Prop :=
  ∀ ξ, c (u.symm (tensorVector ξ o)) = ξ

end Operators

end FieldTheoryResults.ConformalNets
