/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.Steenrod.MilnorAction
import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The pairing of the Steenrod algebra with its dual

The Steenrod algebra at the prime two, presented by the Adem relations, pairs with Milnor's dual
`𝔽₂[ξ₁, ξ₂, …]`, in which the square of degree `n` picks the coefficient of `ξ₁ⁿ`. The pairing
carries products to coproducts.

## Main results

* `ComplementaryLemmas.Steenrod.pairing`: the pairing.
* `ComplementaryLemmas.Steenrod.pairing_mul`: products and coproducts.
-/

open Polynomial SteenrodAlgebra TensorProduct

noncomputable section

namespace ComplementaryLemmas.Steenrod

/-- The total square on the second factor of the square of the dual. -/
def totalRight : DualTwo ⊗[ZMod 2] DualTwo →ₐ[ZMod 2] (DualTwo ⊗[ZMod 2] DualTwo)[X] :=
  Algebra.TensorProduct.productMap (S := (DualTwo ⊗[ZMod 2] DualTwo)[X])
    (CAlgHom.comp Algebra.TensorProduct.includeLeft)
    ((mapAlgHom Algebra.TensorProduct.includeRight).comp total)

theorem coeff_totalRight (n : ℕ) (z : DualTwo ⊗[ZMod 2] DualTwo) :
    (totalRight z).coeff n = (square n).lTensor DualTwo z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, coeff_add, hx, hy, map_add]
  | tmul x y => simp [totalRight, square_apply]

theorem comul_xi (n : ℕ) : DualTwo.comul (DualTwo.xi n) =
    ∑ j ∈ Finset.range (n + 1), (DualTwo.xi (n - j) ^ 2 ^ j) ⊗ₜ DualTwo.xi j := by
  cases n with
  | zero => simp [DualTwo.xi, milnorXi, Algebra.TensorProduct.one_def]
  | succ n => simp [DualTwo.xi, milnorXi, DualTwo.comul]

theorem total_xi (n : ℕ) : total (DualTwo.xi n) =
    C (DualTwo.xi n) + X * C (if n = 0 then 0 else DualTwo.xi (n - 1) ^ 2) := by
  cases n with
  | zero => simp [DualTwo.xi, milnorXi]
  | succ n => exact MvPolynomial.aeval_X _ n

/-- The total square is compatible with the coproduct. -/
theorem mapAlgHom_comul_total (f : DualTwo) :
    mapAlgHom DualTwo.comul (total f) = totalRight (DualTwo.comul f) := by
  suffices h : (mapAlgHom DualTwo.comul).comp total = totalRight.comp DualTwo.comul from
    AlgHom.congr_fun h f
  refine MvPolynomial.algHom_ext fun n => ?_
  have h (x y : DualTwo ⊗[ZMod 2] DualTwo) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
    have h₂ : (2 : DualTwo ⊗[ZMod 2] DualTwo) = 0 := by
      rw [← map_ofNat (algebraMap (ZMod 2) (DualTwo ⊗[ZMod 2] DualTwo)) 2]
      exact map_zero _
    linear_combination x * y * h₂
  have h' (m : ℕ) (F : ℕ → DualTwo ⊗[ZMod 2] DualTwo) :
      (∑ j ∈ Finset.range m, F j) ^ 2 = ∑ j ∈ Finset.range m, F j ^ 2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, h, ih, Finset.sum_range_succ]
  have hx : (MvPolynomial.X n : DualTwo) = DualTwo.xi (n + 1) := rfl
  have ht (a : DualTwo) (j : ℕ) : totalRight (a ⊗ₜ DualTwo.xi j) = C (a ⊗ₜ DualTwo.xi j) +
      X * C (a ⊗ₜ (if j = 0 then 0 else DualTwo.xi (j - 1) ^ 2)) := by
    simp [totalRight, total_xi, mul_add, ← C_mul, ← mul_assoc]
  rw [AlgHom.comp_apply, AlgHom.comp_apply, hx, comul_xi, total_xi, map_sum]
  simp only [ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum]
  rw [← comul_xi, Finset.sum_range_succ' _ (n + 1)]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel, if_true,
    tmul_zero, add_zero, coe_mapAlgHom, Polynomial.map_add, Polynomial.map_mul, map_C, map_X,
    RingHom.coe_coe]
  rw [map_pow, comul_xi n, h']
  simp only [Algebra.TensorProduct.tmul_pow, ← pow_mul, pow_succ 2, Nat.add_sub_add_right]

theorem comul_square (n : ℕ) (f : DualTwo) :
    DualTwo.comul (square n f) = (square n).lTensor DualTwo (DualTwo.comul f) := by
  rw [← coeff_totalRight, ← mapAlgHom_comul_total, coe_mapAlgHom, coeff_map]
  rfl

/-- The action of the Steenrod algebra is compatible with the coproduct. -/
theorem comul_action (a : SteenrodAlgebra 2) (f : DualTwo) :
    DualTwo.comul (action a f) = (action a).lTensor DualTwo (DualTwo.comul f) := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective (ZMod 2) _ a
  induction a using FreeAlgebra.induction generalizing f with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one, LinearMap.lTensor_smul,
      Module.End.one_eq_id]
  | grade1 x =>
    obtain ⟨n, hn⟩ : ∃ n, action (RingQuot.mkAlgHom (ZMod 2) (AdemRel 2) (FreeAlgebra.ι _ x)) =
        square n := by
      cases x with
      | bockstein => exact ⟨1, by simp [action]⟩
      | power i => exact ⟨i, by simp [action]⟩
    rw [hn, comul_square]
  | mul a b ha hb => rw [map_mul, map_mul, Module.End.mul_apply, ha, hb, Module.End.mul_eq_comp,
      LinearMap.lTensor_comp, LinearMap.comp_apply]
  | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, map_add, ha, hb,
      LinearMap.lTensor_add, LinearMap.add_apply]

/-- The right counit law of the dual. -/
theorem rid_lTensor_comul (f : DualTwo) :
    TensorProduct.rid (ZMod 2) DualTwo
      (DualTwo.counit.toLinearMap.lTensor DualTwo (DualTwo.comul f)) = f := by
  suffices h : ((Algebra.TensorProduct.rid (ZMod 2) (ZMod 2) DualTwo).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id _ _) DualTwo.counit)).comp DualTwo.comul =
        AlgHom.id _ _ from AlgHom.congr_fun h f
  refine MvPolynomial.algHom_ext fun n => ?_
  have hx : (MvPolynomial.X n : DualTwo) = DualTwo.xi (n + 1) := rfl
  have hc (j : ℕ) : DualTwo.counit (DualTwo.xi (j + 1)) = 0 := MvPolynomial.aeval_X _ j
  have h₀ : DualTwo.xi 0 = 1 := rfl
  rw [AlgHom.comp_apply, hx, comul_xi, map_sum, Finset.sum_range_succ']
  simp [hc, h₀]

/-- The pairing of the Steenrod algebra with its dual. -/
def pairing : SteenrodAlgebra 2 →ₗ[ZMod 2] DualTwo →ₗ[ZMod 2] ZMod 2 :=
  DualTwo.counit.toLinearMap.compRight (ZMod 2) ∘ₗ action.toLinearMap

theorem pairing_apply (a : SteenrodAlgebra 2) :
    pairing a = DualTwo.counit.toLinearMap ∘ₗ action a := rfl

/-- The action is contraction of the coproduct with the pairing. -/
theorem action_eq (a : SteenrodAlgebra 2) (f : DualTwo) :
    action a f = TensorProduct.rid (ZMod 2) DualTwo
      ((pairing a).lTensor DualTwo (DualTwo.comul f)) := by
  rw [pairing_apply, LinearMap.lTensor_comp, LinearMap.comp_apply, ← comul_action,
    rid_lTensor_comul]

/-- **The pairing carries products to coproducts.** -/
theorem pairing_mul (a b : SteenrodAlgebra 2) (f : DualTwo) :
    pairing (a * b) f = LinearMap.mul' (ZMod 2) (ZMod 2)
      (TensorProduct.map (pairing a) (pairing b) (DualTwo.comul f)) := by
  have h (z : DualTwo ⊗[ZMod 2] DualTwo) :
      pairing a (TensorProduct.rid (ZMod 2) DualTwo ((pairing b).lTensor DualTwo z)) =
        LinearMap.mul' (ZMod 2) (ZMod 2) (TensorProduct.map (pairing a) (pairing b) z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [mul_comm]
  rw [← h, ← action_eq, pairing_apply, map_mul]
  rfl

theorem pairing_one (a : SteenrodAlgebra 2) : pairing a 1 = augmentation 2 a := by
  suffices h : ∀ a, action a 1 = augmentation 2 a • (1 : DualTwo) by
    rw [pairing_apply, LinearMap.comp_apply, h]
    simp
  intro a
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective (ZMod 2) _ a
  induction a using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 x =>
    cases x with
    | bockstein => simp [action, augmentation, square_apply, coeff_one]
    | power i =>
      by_cases h : i = 0 <;> simp [action, augmentation, square_apply, coeff_one, h]
  | mul a b ha hb =>
    rw [map_mul, map_mul, Module.End.mul_apply, hb, map_smul, ha, map_mul, smul_smul, mul_comm]
  | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb, map_add, add_smul]

/-- The square of degree `n` picks the coefficient of `ξ₁ⁿ`. -/
theorem pairing_power_xi_one (n m : ℕ) :
    pairing (power 2 n) (DualTwo.xi 1 ^ m) = if n = m then 1 else 0 := by
  have h : (total (DualTwo.xi 1 ^ m)).map DualTwo.counit.toRingHom = X ^ m := by
    have h₁ : total (DualTwo.xi 1) = C (DualTwo.xi 1) + X := by
      rw [total_xi]
      simp [DualTwo.xi, milnorXi]
    have h₂ : DualTwo.counit (DualTwo.xi 1) = 0 := MvPolynomial.aeval_X _ 0
    rw [map_pow, h₁, Polynomial.map_pow, Polynomial.map_add, map_C, map_X]
    simp [h₂]
  rw [← coeff_X_pow, ← h, coeff_map, pairing_apply, LinearMap.comp_apply, action_power,
    square_apply]
  rfl

end ComplementaryLemmas.Steenrod
