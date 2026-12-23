/-
Ordered convolution products as composites with iterated comultiplications.
-/
import Canon.Agreement.Hopf.Integral
import Canon.RingTheory.HopfAlgebra.SweedlerPower
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Multiplying after the iterated comultiplication

Comultiplying `n` times, applying a linear map to each leg and multiplying the legs in order is
the ordered convolution product of these maps; for identity maps it is the `n`-th Sweedler power.
-/

open Coalgebra WithConv
open scoped TensorProduct

namespace RefAgreement

variable {R A : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]

/-- Multiplying the legs of a tensor with one leg appended, after maps on the legs: the product of
the first legs times the last one. -/
theorem lift_mkPiAlgebraFin_map_mulEquiv {n : ℕ} (f : Fin (n + 1) → A →ₗ[R] A) (x : ⨂[R]^n A)
    (b : A) :
    PiTensorProduct.lift (MultilinearMap.mkPiAlgebraFin R (n + 1) A) (PiTensorProduct.map f
        (TensorPower.mulEquiv (x ⊗ₜ[R]
          (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 => A) 0).symm b))) =
      PiTensorProduct.lift (MultilinearMap.mkPiAlgebraFin R n A)
        (PiTensorProduct.map (fun i => f i.castSucc) x) * f (Fin.last n) b := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    simp only [← TensorProduct.smul_tmul', map_smul, smul_mul_assoc]
    congr 1
    rw [PiTensorProduct.subsingletonEquiv_symm_apply', ← TensorPower.gMul_def,
      TensorPower.tprod_mul_tprod]
    simp only [PiTensorProduct.map_tprod, PiTensorProduct.lift.tprod,
      MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ', List.prod_concat,
      Fin.append_right_eq_snoc, Fin.snoc_castSucc, Fin.snoc_last]
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy, add_mul]

/-- Comultiplying `n` times, applying `f i` to the `i`-th leg and multiplying the legs in order is
the ordered convolution product of the maps `f i`. -/
theorem lift_mkPiAlgebraFin_map_iterComul :
    ∀ (n : ℕ) (f : Fin n → A →ₗ[R] A) (h : A),
      PiTensorProduct.lift (MultilinearMap.mkPiAlgebraFin R n A)
          (PiTensorProduct.map f (iterComul R A n h)) =
        (List.ofFn fun i => toConv (f i)).prod.ofConv h := by
  intro n
  induction n with
  | zero =>
    intro f h
    simp [iterComul, LinearMap.convOne_apply, Algebra.algebraMap_eq_smul_one]
  | succ n ih =>
    intro f h
    simp only [List.ofFn_succ', List.prod_concat, iterComul, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    rw [(ℛ R h).convMul_apply, ← (ℛ R h).eq]
    simp only [map_sum, TensorProduct.map_tmul, LinearEquiv.coe_coe,
      lift_mkPiAlgebraFin_map_mulEquiv, ih]

/-- The `n`-th Sweedler power is multiplication after the `n`-fold iterated comultiplication. -/
theorem sweedlerPower_eq_lift_comp_iterComul (n : ℕ) :
    Hopf.sweedlerPower R A n =
      PiTensorProduct.lift (MultilinearMap.mkPiAlgebraFin R n A) ∘ₗ iterComul R A n := by
  ext h
  have := lift_mkPiAlgebraFin_map_iterComul n (fun _ => LinearMap.id (R := R) (M := A)) h
  rw [PiTensorProduct.map_id, List.ofFn_const, List.prod_replicate] at this
  exact this.symm

end RefAgreement
