/-
Sweedler powers by the iterated comultiplication.
-/
import Canon.RingTheory.HopfAlgebra.SweedlerPower
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# Sweedler powers as products of the factors of the iterated comultiplication

Linchenko and Montgomery define the power map of a Hopf algebra by `h^[m] = ∑ h₁ h₂ ⋯ hₘ`, where
`∑ h₁ ⊗ ⋯ ⊗ hₘ` is the comultiplication applied `m - 1` times to `h`.  The library takes the power
of the identity for the convolution product.  The two agree.

## Main definitions

* `Checks.SweedlerFactors.iteratedComul R A n`: the comultiplication applied `n` times.

## Main results

* `Checks.SweedlerFactors.sweedlerPower_eq`: the Sweedler power is the product of the factors of
  the iterated comultiplication.
* `Checks.SweedlerFactors.sweedlerPower_eq_sum`: the same for any decomposition into pure tensors.
-/

open Coalgebra PiTensorProduct WithConv
open scoped TensorProduct

noncomputable section

namespace Checks.SweedlerFactors

variable (R A : Type*) [CommSemiring R] [Semiring A]

section Comul

variable [Bialgebra R A]

/-- The comultiplication applied `n` times, a tensor with `n + 1` factors: for `n = 0` the element
itself, and then the first of the two factors of `Δ h` is split `n` times more. -/
def iteratedComul : (n : ℕ) → A →ₗ[R] ⨂[R]^(n + 1) A
  | 0 => (subsingletonEquiv (R := R) (s := fun _ : Fin 1 => A) 0).symm.toLinearMap
  | n + 1 => TensorPower.mulEquiv.toLinearMap ∘ₗ TensorProduct.map (iteratedComul n)
      (subsingletonEquiv (R := R) (s := fun _ : Fin 1 => A) 0).symm.toLinearMap ∘ₗ comul

end Comul

variable [Algebra R A]

/-- The product of the factors of a tensor, in their order. -/
def mulFactors (n : ℕ) : ⨂[R]^n A →ₗ[R] A :=
  lift (MultilinearMap.mkPiAlgebraFin R n A)

variable {R A}

/-- The product of the factors of a pure tensor. -/
theorem mulFactors_tprod {n : ℕ} (x : Fin n → A) :
    mulFactors R A n (tprod R x) = (List.ofFn x).prod := by
  simp [mulFactors]

/-- The factors of two tensors side by side. -/
theorem mulFactors_mulEquiv {m n : ℕ} (u : ⨂[R]^m A) (v : ⨂[R]^n A) :
    mulFactors R A (m + n) (TensorPower.mulEquiv (u ⊗ₜ v)) =
      mulFactors R A m u * mulFactors R A n v := by
  induction u using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    induction v using PiTensorProduct.induction_on with
    | smul_tprod s y =>
      have h := TensorPower.tprod_mul_tprod R x y
      rw [TensorPower.gMul_def] at h
      rw [TensorProduct.smul_tmul_smul, map_smul, map_smul, h, map_smul, map_smul,
        mulFactors_tprod, mulFactors_tprod, mulFactors_tprod, List.ofFn_fin_append,
        List.prod_append, smul_mul_smul_comm]
    | add v w hv hw => rw [TensorProduct.tmul_add, map_add, map_add, hv, hw, map_add, mul_add]
  | add u w hu hw => rw [TensorProduct.add_tmul, map_add, map_add, hu, hw, map_add, add_mul]

section Power

variable {R A : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]

/-- **The Sweedler power as its source has it.**  The power `h^[n + 1]` is the product, in their
order, of the `n + 1` factors of the comultiplication applied `n` times to `h`. -/
theorem sweedlerPower_eq (n : ℕ) :
    Hopf.sweedlerPower R A (n + 1) = mulFactors R A (n + 1) ∘ₗ iteratedComul R A n := by
  induction n with
  | zero =>
    ext h
    simp [Hopf.sweedlerPower, iteratedComul, mulFactors_tprod]
  | succ n ih =>
    have h1 : Hopf.sweedlerPower R A (n + 1 + 1) = LinearMap.mul' R A ∘ₗ
        TensorProduct.map (Hopf.sweedlerPower R A (n + 1)) LinearMap.id ∘ₗ comul := by
      rw [Hopf.sweedlerPower, pow_succ, LinearMap.convMul_def]
      rfl
    have h2 : ∀ x y : A, mulFactors R A (n + 1 + 1) (TensorPower.mulEquiv (iteratedComul R A n x ⊗ₜ
        (subsingletonEquiv (R := R) (s := fun _ : Fin 1 => A) 0).symm y)) =
          mulFactors R A (n + 1) (iteratedComul R A n x) * y := fun x y => by
      rw [mulFactors_mulEquiv, subsingletonEquiv_symm_apply', mulFactors_tprod]
      simp
    rw [h1, ih, iteratedComul, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
      ← LinearMap.comp_assoc]
    congr 1
    exact TensorProduct.ext' fun x y => (h2 x y).symm

/-- If the comultiplication applied `n` times to `h` is the sum of the pure tensors of the families
`x i`, then `h^[n + 1]` is the sum of the products of these families. -/
theorem sweedlerPower_eq_sum {ι : Type*} {n : ℕ} {h : A} (s : Finset ι) (x : ι → Fin (n + 1) → A)
    (hx : iteratedComul R A n h = ∑ i ∈ s, tprod R (x i)) :
    Hopf.sweedlerPower R A (n + 1) h = ∑ i ∈ s, (List.ofFn (x i)).prod := by
  rw [sweedlerPower_eq, LinearMap.comp_apply, hx, map_sum]
  exact Finset.sum_congr rfl fun i _ => mulFactors_tprod (x i)

end Power

end Checks.SweedlerFactors
