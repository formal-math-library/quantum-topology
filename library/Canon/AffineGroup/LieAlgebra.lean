/-
The Lie algebra of an affine group scheme, as the point derivations of its coordinate ring.
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.Bialgebra.Basic

/-!
# The Lie algebra of an affine group scheme

Let `G` be an affine group scheme over a commutative ring `k`, with coordinate ring the
commutative Hopf algebra `A`, so that `G(R)` is the group of `k`-algebra maps `A → R` under
convolution. A point of the kernel of `G(k[t]/t²) → G(k)` is a map `a ↦ ε(a) + t D(a)` for a
`k`-linear form `D` on `A` with `D(ab) = ε(a) D(b) + D(a) ε(b)`, a point derivation at the unit
section `ε`. These forms are a Lie subalgebra of the algebra of all linear forms on `A` under
convolution, `(D * D')(a) = ∑ D(a₁) D'(a₂)` for `Δ(a) = ∑ a₁ ⊗ a₂`: this is the Lie algebra of
`G`. A representation `G → GL_n` carries its bracket to the commutator of matrices.

## Main definition

* `AffineGroup.lieAlgebra k A`: the Lie algebra of the affine group scheme with coordinate ring
  `A`.
-/

open Coalgebra
open scoped TensorProduct

namespace AffineGroup

variable {k A : Type*} [CommRing k] [CommRing A] [Bialgebra k A]

/-- For two linear forms `D`, `D'` on a bialgebra that are point derivations at the counit, the
value of `x ↦ ∑ D(x₁) D'(x₂)` on a product of two tensors. -/
theorem mul'_map_mul {D D' : A →ₗ[k] k}
    (hD : ∀ a b, D (a * b) = counit a * D b + D a * counit b)
    (hD' : ∀ a b, D' (a * b) = counit a * D' b + D' a * counit b) (x y : A ⊗[k] A) :
    LinearMap.mul' k k (TensorProduct.map D D' (x * y)) =
      LinearMap.mul' k k (TensorProduct.map counit counit x) *
          LinearMap.mul' k k (TensorProduct.map D D' y) +
        LinearMap.mul' k k (TensorProduct.map counit D' x) *
          LinearMap.mul' k k (TensorProduct.map D counit y) +
        LinearMap.mul' k k (TensorProduct.map D counit x) *
          LinearMap.mul' k k (TensorProduct.map counit D' y) +
        LinearMap.mul' k k (TensorProduct.map D D' x) *
          LinearMap.mul' k k (TensorProduct.map counit counit y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a₁ a₂ =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b₁ b₂ =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
        LinearMap.mul'_apply, hD, hD']
      ring
    | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]; ring
  | add x₁ x₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]; ring

/-- The convolution `a ↦ ∑ D(a₁) D'(a₂)` of two point derivations at the counit, on a
product. -/
theorem mul'_map_comul_mul {D D' : A →ₗ[k] k}
    (hD : ∀ a b, D (a * b) = counit a * D b + D a * counit b)
    (hD' : ∀ a b, D' (a * b) = counit a * D' b + D' a * counit b) (a b : A) :
    LinearMap.mul' k k (TensorProduct.map D D' (comul (a * b))) =
      counit a * LinearMap.mul' k k (TensorProduct.map D D' (comul b)) + D' a * D b +
        D a * D' b + LinearMap.mul' k k (TensorProduct.map D D' (comul a)) * counit b := by
  have h₂ : ∀ (f : A →ₗ[k] k) (c : A),
      LinearMap.mul' k k (TensorProduct.map counit f (comul (R := k) c)) = f c := by
    intro f c
    rw [← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, rTensor_counit_comul,
      LinearMap.lTensor_tmul, LinearMap.mul'_apply, one_mul]
  have h₃ : ∀ (f : A →ₗ[k] k) (c : A),
      LinearMap.mul' k k (TensorProduct.map f counit (comul (R := k) c)) = f c := by
    intro f c
    rw [← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, lTensor_counit_comul,
      LinearMap.rTensor_tmul, LinearMap.mul'_apply, mul_one]
  rw [Bialgebra.comul_mul, mul'_map_mul hD hD']
  simp only [h₂, h₃]

variable (k A)

attribute [local instance] LieRing.ofAssociativeRing in
/-- The **Lie algebra** of the affine group scheme `G` over `k` whose coordinate ring is the
commutative Hopf algebra `A`, with comultiplication `Δ` and counit `ε`: the `k`-linear forms `D`
on `A` with `D (a * b) = ε a * D b + D a * ε b`, as a Lie subalgebra of the algebra of all
`k`-linear forms on `A` under convolution, in which `(D * D') a = ∑ D a₁ * D' a₂` for
`Δ a = ∑ a₁ ⊗ a₂`, so that `⁅D, D'⁆ = D * D' - D' * D`. Such a form `D` is the point
`a ↦ ε a + t * D a` of the kernel of `G(k[t]/t²) → G(k)`, and a representation of `G` by
matrices sends `D` to a matrix and the bracket to the commutator of matrices. Only the
bialgebra structure of `A` is used, so `G` may be an affine monoid scheme.

See more: getz-hahn p.10
See more: clay-harmonic-analysis-trace-formula p.292
Convention: `G` is given by its coordinate ring `A`; the point `ε + t D` of the kernel of `G(k[t]/t²) → G(k)` is given by the linear form `D`; the bracket is the commutator for convolution, which every representation `G → GL_n` carries to `XY - YX`, so no faithful one is chosen. -/
def lieAlgebra : LieSubalgebra k (WithConv (A →ₗ[k] k)) where
  carrier := {D | ∀ a b : A, D (a * b) = counit a * D b + D a * counit b}
  add_mem' := by
    intro D D' hD hD' a b
    show D (a * b) + D' (a * b) = counit a * (D b + D' b) + (D a + D' a) * counit b
    rw [hD, hD']
    ring
  zero_mem' := by
    intro a b
    show (0 : k) = counit a * 0 + 0 * counit b
    ring
  smul_mem' := by
    intro c D hD a b
    show c * D (a * b) = counit a * (c * D b) + c * D a * counit b
    rw [hD]
    ring
  lie_mem' := by
    intro D D' hD hD' a b
    show LinearMap.mul' k k (TensorProduct.map D.ofConv D'.ofConv (comul (a * b))) -
        LinearMap.mul' k k (TensorProduct.map D'.ofConv D.ofConv (comul (a * b))) =
      counit a * (LinearMap.mul' k k (TensorProduct.map D.ofConv D'.ofConv (comul b)) -
        LinearMap.mul' k k (TensorProduct.map D'.ofConv D.ofConv (comul b))) +
      (LinearMap.mul' k k (TensorProduct.map D.ofConv D'.ofConv (comul a)) -
        LinearMap.mul' k k (TensorProduct.map D'.ofConv D.ofConv (comul a))) * counit b
    rw [mul'_map_comul_mul hD hD', mul'_map_comul_mul hD' hD]
    ring

end AffineGroup
