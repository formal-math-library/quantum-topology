import Canon.Hopf.Ribbon
import Canon.Other.Proofs.HopfAlgebra.Ribbon

/-!
# Ribbon Hopf algebras of the two parts of the library

The universal R-matrices, ribbon elements and balancing elements of `Canon.Hopf.Ribbon` are
those of the other part of the library, whose triple tensor power is bracketed to the right.

## Main results

* `Hopf.IsUniversalRMatrix.toOther`: a universal R-matrix is one in the other part of the library.
* `Hopf.IsRibbonElement.toOther`: a ribbon element is one in the other part of the library.
* `Hopf.balancingElement_eq_balancedElement`: the balancing elements are equal.
-/

open scoped TensorProduct
open Coalgebra

namespace Hopf

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}

/-- The associator of the tensor cube as an algebra map, evaluated on the legs `R₁₂`. -/
theorem assoc_leg12_eq_tensorLeg12 (R : A ⊗[k] A) :
    Algebra.TensorProduct.assoc k k k A A A (leg12 k R) = Canon.tensorLeg12 k R := by
  refine R.induction_on (by simp) (fun x y => rfl) (fun x y hx hy => ?_)
  simp only [map_add, hx, hy]

/-- The associator of the tensor cube as an algebra map, evaluated on the legs `R₁₃`. -/
theorem assoc_leg13_eq_tensorLeg13 (R : A ⊗[k] A) :
    Algebra.TensorProduct.assoc k k k A A A (leg13 k R) = Canon.tensorLeg13 k R := by
  refine R.induction_on (by simp) (fun x y => rfl) (fun x y hx hy => ?_)
  simp only [map_add, hx, hy]

/-- The associator of the tensor cube as an algebra map, evaluated on the legs `R₂₃`. -/
theorem assoc_leg23_eq_tensorLeg23 (R : A ⊗[k] A) :
    Algebra.TensorProduct.assoc k k k A A A (leg23 k R) = Canon.tensorLeg23 k R := by
  refine R.induction_on (by simp) (fun x y => rfl) (fun x y hx hy => ?_)
  simp only [map_add, hx, hy]

/-- A universal R-matrix is a universal R-matrix of the other part of the library. -/
theorem IsUniversalRMatrix.toOther (h : IsUniversalRMatrix k R) : Canon.IsUniversalRMatrix R where
  isUnit := h.isUnit
  flip_comul_mul x := (h.mul_comul x).symm
  comul_rTensor := by
    rw [h.comul_fst]
    exact (map_mul (Algebra.TensorProduct.assoc k k k A A A) _ _).trans
      (congrArg₂ (· * ·) (assoc_leg13_eq_tensorLeg13 R) (assoc_leg23_eq_tensorLeg23 R))
  comul_lTensor := by
    refine ((LinearEquiv.symm_apply_eq _).mp h.comul_snd).trans ?_
    exact (map_mul (Algebra.TensorProduct.assoc k k k A A A) _ _).trans
      (congrArg₂ (· * ·) (assoc_leg13_eq_tensorLeg13 R) (assoc_leg12_eq_tensorLeg12 R))

/-- The monodromy of a universal R-matrix commutes with every coproduct. -/
theorem IsUniversalRMatrix.commute_monodromy_comul (h : IsUniversalRMatrix k R) (x : A) :
    Commute (Canon.monodromy R) (comul (R := k) x) := by
  have h₁ : Canon.tensorFlip k (comul x) * R = R * comul x := (h.mul_comul x).symm
  have h₂ : comul x * Canon.tensorFlip k R =
      Canon.tensorFlip k R * Canon.tensorFlip k (comul x) := by
    have := congrArg (Canon.tensorFlip k) h₁
    rw [map_mul, map_mul] at this
    have hinv : ∀ z : A ⊗[k] A, Canon.tensorFlip k (Canon.tensorFlip k z) = z := fun z =>
      TensorProduct.comm_comm k A A z
    rwa [hinv] at this
  show Canon.tensorFlip k R * R * comul x = comul x * (Canon.tensorFlip k R * R)
  rw [mul_assoc, ← h₁, ← mul_assoc, ← h₂, mul_assoc]

/-- The Drinfeld elements of the two parts of the library are equal. -/
theorem drinfeldElement_eq_other (R : A ⊗[k] A) :
    drinfeldElement k R = Canon.drinfeldElement R := by
  refine R.induction_on (by simp [drinfeldElement, Canon.drinfeldElement])
    (fun x y => by simp [drinfeldElement, Canon.drinfeldElement]) (fun x y hx hy => ?_)
  simp only [drinfeldElement, Canon.drinfeldElement, map_add] at hx hy ⊢
  rw [hx, hy]

/-- A ribbon element is a ribbon element of the other part of the library. -/
theorem IsRibbonElement.toOther (hv : IsRibbonElement k R v) : Canon.IsRibbonElement R v where
  isUniversalRMatrix := hv.toIsUniversalRMatrix.toOther
  mem_center := hv.central
  mul_self := by rw [← drinfeldElement_eq_other]; exact hv.sq
  antipode_eq := hv.antipode_eq
  counit_eq := hv.counit_eq
  monodromy_mul_comul :=
    (hv.toIsUniversalRMatrix.commute_monodromy_comul v).eq.trans hv.comul_mul

/-- The balancing element is the balanced element of the other part of the library. -/
theorem balancingElement_eq_balancedElement (hv : IsRibbonElement k R v) :
    balancingElement k R v = Canon.balancedElement hv.toOther := by
  rw [balancingElement, Canon.balancedElement, drinfeldElement_eq_other]
  congr 1
  exact Ring.inverse_of_isUnit hv.toOther.isUnit

/-- The inverse of a ribbon element is the inverse of its unit in the other part of the library. -/
theorem IsRibbonElement.ringInverse_eq (hv : IsRibbonElement k R v) :
    Ring.inverse v = ((hv.toOther.isUnit.unit⁻¹ : Aˣ) : A) :=
  Ring.inverse_of_isUnit hv.toOther.isUnit

end Hopf
