/-
Tensor products of finite-dimensional semisimple algebras over a perfect field.
-/
import Canon.Lemmas.Frobenius.ClassicallySeparable

/-!
# Tensor products of semisimple algebras over a perfect field

Let `k` be a field.  The tensor product `A ⊗[k] B` of two finite-dimensional semisimple
`k`-algebras need not be semisimple: for an inseparable extension `K / k` the ring `K ⊗[k] K`
has nilpotent elements.  Over a perfect field it is semisimple.  The proof goes through
separability in the sense of `Frobenius.IsSeparableAlgebra`: the tensor product of two separable
algebras over a commutative ring is separable, a separable algebra over a field is a semisimple
ring, and over a perfect field every finite-dimensional semisimple algebra is separable.

## Main results

* `Frobenius.IsCentralElement.tensor`: if `e = ∑ xᵢ ⊗ yᵢ` is `A`-central and `f = ∑ sⱼ ⊗ tⱼ` is
  `B`-central, then `∑ (xᵢ ⊗ sⱼ) ⊗ (yᵢ ⊗ tⱼ)` is central for `A ⊗[k] B`.
* `Frobenius.IsSeparableAlgebra.tensorProduct`: the tensor product of two separable algebras
  over a commutative ring is separable.
* `IsSemisimpleRing.tensorProduct_of_perfectField`: the tensor product of two finite-dimensional
  semisimple algebras over a perfect field is a semisimple ring.
-/

open scoped TensorProduct

namespace Frobenius

variable {k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- If `e = ∑ xᵢ ⊗ yᵢ` is an `A`-central element of `A ⊗[k] A` and `f = ∑ sⱼ ⊗ tⱼ` a
`B`-central element of `B ⊗[k] B`, then `∑ (xᵢ ⊗ sⱼ) ⊗ (yᵢ ⊗ tⱼ)`, the image of `e ⊗ f` under
the exchange of the two middle factors, is a central element for the algebra `A ⊗[k] B`. -/
theorem IsCentralElement.tensor {e : A ⊗[k] A} {f : B ⊗[k] B} (he : IsCentralElement e)
    (hf : IsCentralElement f) :
    IsCentralElement
      (Algebra.TensorProduct.tensorTensorTensorComm k k k k A A B B (e ⊗ₜ[k] f)) := by
  intro w
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have h1 : (a ⊗ₜ[k] b) ⊗ₜ[k] (1 : A ⊗[k] B) =
        Algebra.TensorProduct.tensorTensorTensorComm k k k k A A B B
          ((a ⊗ₜ[k] (1 : A)) ⊗ₜ[k] (b ⊗ₜ[k] (1 : B))) := rfl
    have h2 : (1 : A ⊗[k] B) ⊗ₜ[k] (a ⊗ₜ[k] b) =
        Algebra.TensorProduct.tensorTensorTensorComm k k k k A A B B
          (((1 : A) ⊗ₜ[k] a) ⊗ₜ[k] ((1 : B) ⊗ₜ[k] b)) := rfl
    rw [h1, h2, ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, he a, hf b]
  | add w₁ w₂ h₁ h₂ =>
    rw [TensorProduct.add_tmul, add_mul, h₁, h₂, TensorProduct.tmul_add, mul_add]

/-- The multiplication of `A ⊗[k] B` takes the image of `e ⊗ f` under the exchange of the two
middle factors to the tensor product of the products of `e` and of `f`. -/
theorem mul'_tensorTensorTensorComm_tmul (e : A ⊗[k] A) (f : B ⊗[k] B) :
    LinearMap.mul' k (A ⊗[k] B)
        (Algebra.TensorProduct.tensorTensorTensorComm k k k k A A B B (e ⊗ₜ[k] f)) =
      LinearMap.mul' k A e ⊗ₜ[k] LinearMap.mul' k B f := by
  induction e using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    induction f using TensorProduct.induction_on with
    | zero => simp
    | tmul s t => simp
    | add f₁ f₂ h₁ h₂ => rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂, map_add,
        TensorProduct.tmul_add]
  | add e₁ e₂ h₁ h₂ => rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂, map_add,
      TensorProduct.add_tmul]

/-- The tensor product of two separable algebras over a commutative ring is separable: if
`∑ xᵢ ⊗ yᵢ` and `∑ sⱼ ⊗ tⱼ` are separability elements of `A` and of `B`, then
`∑ (xᵢ ⊗ sⱼ) ⊗ (yᵢ ⊗ tⱼ)` is one of `A ⊗[k] B`. -/
theorem IsSeparableAlgebra.tensorProduct (hA : IsSeparableAlgebra k A)
    (hB : IsSeparableAlgebra k B) : IsSeparableAlgebra k (A ⊗[k] B) := by
  obtain ⟨e, hec, he⟩ := hA
  obtain ⟨f, hfc, hf⟩ := hB
  refine ⟨Algebra.TensorProduct.tensorTensorTensorComm k k k k A A B B (e ⊗ₜ[k] f),
    hec.tensor hfc, ?_⟩
  rw [mul'_tensorTensorTensorComm_tmul, he, hf, Algebra.TensorProduct.one_def]

end Frobenius

/-- **Tensor products of semisimple algebras over a perfect field.**  If `A` and `B` are
finite-dimensional semisimple algebras over a perfect field `k`, then `A ⊗[k] B` is a semisimple
ring. -/
theorem IsSemisimpleRing.tensorProduct_of_perfectField (k : Type*) [Field k] [PerfectField k]
    (A B : Type*) [Ring A] [Ring B] [Algebra k A] [Algebra k B] [Module.Finite k A]
    [Module.Finite k B] [IsSemisimpleRing A] [IsSemisimpleRing B] :
    IsSemisimpleRing (A ⊗[k] B) :=
  ((Frobenius.IsSeparableAlgebra.of_isSemisimpleRing_of_perfectField k A).tensorProduct
    (Frobenius.IsSeparableAlgebra.of_isSemisimpleRing_of_perfectField k B)).isSemisimpleRing
