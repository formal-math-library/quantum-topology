import Canon.Lemmas.AffineGroup.InfinitesimalAction
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The multiplicative group: its Lie algebra and its standard character

The coordinate ring of the multiplicative group is the ring of Laurent polynomials.  The linear
form with the value `n` at `T ^ n` is the element of its Lie algebra dual to the coordinate `T`,
and the line with the coaction `1 ↦ 1 ⊗ T` is its standard character.  As the group is
commutative, it fixes every tensor in the square of its Lie algebra.

## Main definitions

* `AffineGroup.weightDerivation`: the linear form `T ^ n ↦ n`, in the Lie algebra.
* `AffineGroup.weightCharacter`: the standard character.
-/

open Coalgebra WithConv LaurentPolynomial
open scoped TensorProduct

universe u

attribute [local instance] LieRing.ofAssociativeRing

namespace AffineGroup

/-- A commutative group fixes every tensor in the square of its Lie algebra. -/
theorem isFixedTensor_of_commutative {k O : Type u} [Field k] [CommRing O] [Bialgebra k O]
    [IsCocomm k O] (t : lieAlgebra k O ⊗[k] lieAlgebra k O) : IsFixedTensor t :=
  mul_comm _ _

variable (k : Type u) [Field k]

/-- The linear form `T ^ n ↦ n` on the Laurent polynomials. -/
noncomputable def weightForm : WithConv (k[T;T⁻¹] →ₗ[k] k) :=
  toConv (Finsupp.linearCombination k (fun n : ℤ => (n : k)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap)

theorem weightForm_C_mul_T (a : k) (n : ℤ) : weightForm k (C a * T n) = a * n := by
  rw [← single_eq_C_mul_T]
  show Finsupp.linearCombination k (fun n : ℤ => (n : k)) (Finsupp.single n a) = _
  rw [Finsupp.linearCombination_single, smul_eq_mul]

theorem weightForm_mem_lieAlgebra : weightForm k ∈ lieAlgebra k k[T;T⁻¹] := by
  intro f g
  have hε : ∀ (a : k) (n : ℤ), counit (R := k) (C a * T n : k[T;T⁻¹]) = a := fun a n => by
    rw [← smul_eq_C_mul, map_smul, counit_T, smul_eq_mul, mul_one]
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, hp, hq, map_add, map_add]; ring
  | C_mul_T m a =>
    induction g using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, map_add]; ring
    | C_mul_T n b =>
      have h : C a * T m * (C b * T n) = C (a * b) * T (m + n) := by
        rw [T_add, map_mul]
        ring
      rw [h, weightForm_C_mul_T, weightForm_C_mul_T, weightForm_C_mul_T, hε, hε]
      push_cast
      ring

/-- The element `D` of the Lie algebra of the multiplicative group with `D (T ^ n) = n`. -/
noncomputable def weightDerivation : lieAlgebra k k[T;T⁻¹] :=
  ⟨weightForm k, weightForm_mem_lieAlgebra k⟩

theorem weightDerivation_apply_T : (weightDerivation k).1.ofConv (T 1) = 1 := by
  have h := weightForm_C_mul_T k 1 1
  rw [map_one, one_mul, one_mul, Int.cast_one] at h
  exact h

/-- The standard character of the multiplicative group: the line with coaction `1 ↦ 1 ⊗ T`. -/
noncomputable def weightCharacter : FDComod k k[T;T⁻¹] where
  carrier := k
  coact := (TensorProduct.mk k k k[T;T⁻¹]).flip (T 1)
  coassoc := LinearMap.ext_ring (by simp)
  counit := LinearMap.ext_ring (by simp)

/-- The tensor `D ⊗ D` acts as the identity on the square of the standard character. -/
theorem pairAction_weightCharacter :
    pairAction k[T;T⁻¹] (weightCharacter k) (weightCharacter k)
        (weightDerivation k ⊗ₜ weightDerivation k) = LinearMap.id := by
  refine TensorProduct.ext' fun x y => ?_
  change ((weightDerivation k).1.ofConv (T 1) • x) ⊗ₜ[k]
    ((weightDerivation k).1.ofConv (T 1) • y) = x ⊗ₜ[k] y
  rw [weightDerivation_apply_T, one_smul, one_smul]

end AffineGroup
