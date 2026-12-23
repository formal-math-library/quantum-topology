/-
The invariant form on the weight lattice is determined by its invariance.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.CartanFactor

/-!
# The invariant form on weights

The source defines the form on the root lattice as the invariant one with `(α_i, α_i) = 2 d_i`, and
uses it on weights. There is exactly one biadditive form on the weight lattice with rational values
that has these squares and is invariant under the simple reflections, and it is `weightPairing`.

## Main statements

* `Checks.WeightForm.weightPairing_simpleReflection`: the form is invariant.
* `Checks.WeightForm.eq_weightPairing`: it is the only one.
-/

open QuantumGroup QuantumGroup.QuantumAffine GarsideBaxter.Transfer

namespace Checks.WeightForm

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- A simple root is the weight of a unit vector of the root lattice. -/
theorem simpleRoot_eq_toWeight (i : I) : C.simpleRoot i = C.toWeight (Pi.single i 1) := by
  simp [CartanDatum.toWeight, Pi.single_apply]

/-- The value `(α_i, λ) = d_i λ_i`. -/
theorem weightPairing_simpleRoot (hC : C.IsFiniteType) (i : I) (z : I → ℤ) :
    weightPairing C (C.simpleRoot i) z = C.d i * z i := by
  rw [simpleRoot_eq_toWeight, weightPairing_toWeight hC,
    Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- The value `(λ, α_i) = d_i λ_i`. -/
theorem weightPairing_simpleRoot_right (hC : C.IsFiniteType) (i : I) (y : I → ℤ) :
    weightPairing C y (C.simpleRoot i) = C.d i * y i := by
  rw [simpleRoot_eq_toWeight, weightPairing_toWeight_right hC,
    Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- **The form on weights is invariant** under the simple reflections. -/
theorem weightPairing_simpleReflection (hC : C.IsFiniteType) (i : I) (y z : I → ℤ) :
    weightPairing C (C.simpleReflection i y) (C.simpleReflection i z) = weightPairing C y z := by
  have hl (n : ℤ) (x z : I → ℤ) : weightPairing C (n • x) z = n * weightPairing C x z := by
    simpa using (AddMonoidHom.mk' (weightPairing C · z) fun a b =>
      weightPairing_add_left a b z).map_zsmul n x
  have hr (n : ℤ) (y x : I → ℤ) : weightPairing C y (n • x) = n * weightPairing C y x := by
    simpa using (AddMonoidHom.mk' (weightPairing C y) fun a b =>
      weightPairing_add_right y a b).map_zsmul n x
  have h2 : (C.simpleRoot i i : ℚ) = 2 := by simp [CartanDatum.simpleRoot, C.cartan_diag]
  rw [CartanDatum.simpleReflection, CartanDatum.simpleReflection, sub_eq_add_neg y, ← neg_smul,
    sub_eq_add_neg z, ← neg_smul, weightPairing_add_left, weightPairing_add_right,
    weightPairing_add_right, hl, hl, hr, hr, weightPairing_simpleRoot hC,
    weightPairing_simpleRoot hC, weightPairing_simpleRoot_right hC, h2]
  push_cast
  ring

/-- **There is only one invariant form** on the weight lattice with `(α_i, α_i) = 2 d_i`. -/
theorem eq_weightPairing (hC : C.IsFiniteType) {B : (I → ℤ) →+ (I → ℤ) →+ ℚ}
    (hs : ∀ i y z, B (C.simpleReflection i y) (C.simpleReflection i z) = B y z)
    (hd : ∀ i, B (C.simpleRoot i) (C.simpleRoot i) = 2 * C.d i) (y z : I → ℤ) :
    B y z = weightPairing C y z := by
  have hroot (i : I) (z : I → ℤ) : B (C.simpleRoot i) z = C.d i * z i := by
    have h := hs i (C.simpleRoot i) z
    rw [CartanDatum.simpleReflection, CartanDatum.simpleReflection,
      show C.simpleRoot i i = 2 from C.cartan_diag i, two_smul, sub_add_cancel_left, map_neg,
      AddMonoidHom.neg_apply, map_sub, map_zsmul, hd] at h
    simp only [zsmul_eq_mul] at h
    linarith
  have hβ (β z : I → ℤ) : B (C.toWeight β) z = weightPairing C (C.toWeight β) z := by
    rw [weightPairing_toWeight hC, CartanDatum.toWeight, map_sum, AddMonoidHom.finsetSum_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, AddMonoidHom.coe_smul, Pi.smul_apply, hroot, zsmul_eq_mul]
    ring
  have hy : C.toWeight (C.cartan.adjugate.mulVec y) = C.cartan.det • y := by
    rw [C.toWeight_eq_mulVec, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  have hN : (C.cartan.det : ℚ) ≠ 0 := Int.cast_ne_zero.2 hC.det_cartan_pos.ne'
  have h := hβ (C.cartan.adjugate.mulVec y) z
  rw [hy, map_zsmul, AddMonoidHom.coe_smul, Pi.smul_apply, zsmul_eq_mul] at h
  have hl : weightPairing C (C.cartan.det • y) z = C.cartan.det * weightPairing C y z := by
    simpa using (AddMonoidHom.mk' (weightPairing C · z) fun a b =>
      weightPairing_add_left a b z).map_zsmul C.cartan.det y
  exact mul_left_cancel₀ hN (h.trans hl)

end Checks.WeightForm
