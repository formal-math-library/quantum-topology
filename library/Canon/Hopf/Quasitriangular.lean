/-
Quasitriangular Hopf algebras: universal R-matrices, triangular structures and the
Drinfeld element, over Mathlib's `HopfAlgebra`.
-/
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Universal R-matrices

For a Hopf algebra `A` over a commutative ring `k`, an element `R` of `A ⊗[k] A` is a
universal R-matrix when it is invertible, intertwines the coproduct with the opposite
coproduct, and satisfies the two hexagon identities `(Δ ⊗ id) R = R₁₃ R₂₃` and
`(id ⊗ Δ) R = R₁₃ R₁₂`. A Hopf algebra together with such an `R` is a quasitriangular
Hopf algebra.

## Main definitions

* `Hopf.IsUniversalRMatrix k R`: `R` is a universal R-matrix.
* `Hopf.IsTriangular k R`: moreover `R₂₁ R = 1`.
* `Hopf.drinfeldElement k R`: the element `u = ∑ S(β) α` for `R = ∑ α ⊗ β`.

The three tensor legs live in `(A ⊗[k] A) ⊗[k] A`, with its algebra structure from Mathlib.
-/

open TensorProduct

namespace Hopf

variable (k : Type*) {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- The embedding `α ⊗ β ↦ α ⊗ β ⊗ 1` of `A ⊗ A` into the triple tensor power: it sends a
two-tensor `R` to `R₁₂`. -/
def leg12 : A ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A :=
  Algebra.TensorProduct.includeLeft

/-- The embedding `α ⊗ β ↦ α ⊗ 1 ⊗ β` of `A ⊗ A` into the triple tensor power: it sends a
two-tensor `R` to `R₁₃`. -/
def leg13 : A ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A :=
  Algebra.TensorProduct.map Algebra.TensorProduct.includeLeft (AlgHom.id k A)

/-- The embedding `α ⊗ β ↦ 1 ⊗ α ⊗ β` of `A ⊗ A` into the triple tensor power: it sends a
two-tensor `R` to `R₂₃`. -/
def leg23 : A ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A :=
  Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id k A)

/-- A universal R-matrix for a Hopf algebra `A` over `k`: an invertible element `R` of
`A ⊗ A` with `R Δ(x) = Δᵒᵖ(x) R` for all `x` (that is, `R Δ(x) R⁻¹ = Δᵒᵖ(x)`),
`(Δ ⊗ id)(R) = R₁₃ R₂₃` and `(id ⊗ Δ)(R) = R₁₃ R₁₂`. A Hopf algebra equipped with a
universal R-matrix is a quasitriangular Hopf algebra.

See more: habiro-bottom-tangles p.41
See more: egno-tensor-categories p.215
See more: habiro-le-unified-simple-lie p.15 -/
structure IsUniversalRMatrix (R : A ⊗[k] A) : Prop where
  /-- `R` is invertible in the algebra `A ⊗ A`. -/
  isUnit : IsUnit R
  /-- `R Δ(x) = Δᵒᵖ(x) R`, where `Δᵒᵖ` is `Δ` followed by the flip of the two factors. -/
  mul_comul : ∀ x : A,
    R * Coalgebra.comul (R := k) x = TensorProduct.comm k A A (Coalgebra.comul (R := k) x) * R
  /-- `(Δ ⊗ id)(R) = R₁₃ R₂₃`. -/
  comul_fst : (Coalgebra.comul (R := k) (A := A)).rTensor A R = leg13 k R * leg23 k R
  /-- `(id ⊗ Δ)(R) = R₁₃ R₁₂`, read in `(A ⊗ A) ⊗ A` through the associator. -/
  comul_snd : (TensorProduct.assoc k A A A).symm
      ((Coalgebra.comul (R := k) (A := A)).lTensor A R) = leg13 k R * leg12 k R

/-- A triangular structure: a universal R-matrix `R` that is unitary, `R₂₁ R = 1`, that is,
`R⁻¹ = R₂₁`, where `R₂₁` is the flip of `R`.

See more: egno-tensor-categories p.215 -/
structure IsTriangular (R : A ⊗[k] A) : Prop extends IsUniversalRMatrix k R where
  /-- `R₂₁ R = 1`. -/
  flip_mul : TensorProduct.comm k A A R * R = 1

/-- The Drinfeld element `u = ∑ S(β) α` of a two-tensor `R = ∑ α ⊗ β`, where `S` is the
antipode.

See more: habiro-bottom-tangles p.42
See more: habiro-le-unified-simple-lie p.15 -/
def drinfeldElement (R : A ⊗[k] A) : A :=
  LinearMap.mul' k A (TensorProduct.comm k A A ((HopfAlgebra.antipode k).lTensor A R))

end Hopf
