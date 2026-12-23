import Canon.DerivedGeometry.DifferentialOperator
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Differential operators on a tensor product of algebras

For algebras `A`, `B` over `k` an operator of order at most `m` on `A` and one of order at most `n`
on `B` give one of order at most `m + n` on `A ⊗ B`. This is the map of rings of operators behind
the external product of D-modules on a product of affine schemes.

* `DerivedGeometry.IsDifferentialOperatorLE.tensor`: the order of `P ⊗ Q`.
* `DerivedGeometry.tensorOperator`: the map `D(A) ⊗ D(B) → D(A ⊗ B)`.
-/

open scoped TensorProduct

namespace DerivedGeometry

variable {k A B : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- An operator whose commutators with pure tensors have order at most `n` has order at most
`n + 1`. -/
theorem isDifferentialOperatorLE_succ_of_tmul {n : ℕ} {P : Module.End k (A ⊗[k] B)}
    (h : ∀ (a : A) (b : B),
      IsDifferentialOperatorLE (A ⊗[k] B) n (scalarCommutator P (a ⊗ₜ[k] b))) :
    IsDifferentialOperatorLE (A ⊗[k] B) (n + 1) P := fun t => by
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [show scalarCommutator P (0 : A ⊗[k] B) = 0 by ext; simp]
    exact IsDifferentialOperatorLE.zero n
  | tmul a b => exact h a b
  | add s t hs ht =>
    rw [show scalarCommutator P (s + t) = scalarCommutator P s + scalarCommutator P t by
      refine LinearMap.ext fun x => ?_
      simp only [scalarCommutator_apply, LinearMap.add_apply, add_smul, map_add]
      abel]
    exact hs.add ht

namespace IsDifferentialOperatorLE

/-- An operator on `A` extended to `A ⊗ B` has the same order. -/
theorem rTensor {n : ℕ} {P : Module.End k A} (hP : IsDifferentialOperatorLE A n P) :
    IsDifferentialOperatorLE (A ⊗[k] B) n (LinearMap.rTensor B P) := by
  induction n generalizing P with
  | zero =>
    intro s x
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [add_smul, map_add, hs, ht]
    | tmul a b =>
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [smul_add, map_add, hx, hy]
      | tmul a' b' =>
        simpa only [smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul]
          using congrArg (· ⊗ₜ[k] (b * b')) (hP a a')
  | succ n ih =>
    refine isDifferentialOperatorLE_succ_of_tmul fun a b => ?_
    have e : scalarCommutator (LinearMap.rTensor B P) (a ⊗ₜ[k] b) =
        LinearMap.rTensor B (scalarCommutator P a) ∘ₗ
          Algebra.lsmul k k (A ⊗[k] B) ((1 : A) ⊗ₜ[k] b) := by
      refine TensorProduct.ext' fun a' b' => ?_
      simp [TensorProduct.sub_tmul]
    rw [e]
    exact (ih (hP a)).comp (lsmul _)

/-- An operator on `B` extended to `A ⊗ B` has the same order. -/
theorem lTensor {n : ℕ} {Q : Module.End k B} (hQ : IsDifferentialOperatorLE B n Q) :
    IsDifferentialOperatorLE (A ⊗[k] B) n (LinearMap.lTensor A Q) := by
  induction n generalizing Q with
  | zero =>
    intro s x
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [add_smul, map_add, hs, ht]
    | tmul a b =>
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [smul_add, map_add, hx, hy]
      | tmul a' b' =>
        simpa only [smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul]
          using congrArg ((a * a') ⊗ₜ[k] ·) (hQ b b')
  | succ n ih =>
    refine isDifferentialOperatorLE_succ_of_tmul fun a b => ?_
    have e : scalarCommutator (LinearMap.lTensor A Q) (a ⊗ₜ[k] b) =
        LinearMap.lTensor A (scalarCommutator Q b) ∘ₗ
          Algebra.lsmul k k (A ⊗[k] B) (a ⊗ₜ[k] (1 : B)) := by
      refine TensorProduct.ext' fun a' b' => ?_
      simp [TensorProduct.tmul_sub]
    rw [e]
    exact (ih (hQ b)).comp (lsmul _)

/-- The tensor product of operators of orders at most `m` and `n` has order at most `m + n`. -/
theorem tensor {m n : ℕ} {P : Module.End k A} {Q : Module.End k B}
    (hP : IsDifferentialOperatorLE A m P) (hQ : IsDifferentialOperatorLE B n Q) :
    IsDifferentialOperatorLE (A ⊗[k] B) (m + n) (TensorProduct.map P Q) := by
  rw [← LinearMap.rTensor_comp_lTensor]
  exact hP.rTensor.comp hQ.lTensor

end IsDifferentialOperatorLE

variable (k A B) in
/-- The algebra map `D(A) ⊗ D(B) → D(A ⊗ B)`. -/
noncomputable def tensorOperator :
    differentialOperators k A ⊗[k] differentialOperators k B →ₐ[k]
      differentialOperators k (A ⊗[k] B) :=
  ((Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := A) (N := B)).comp
    (Algebra.TensorProduct.map (differentialOperators k A).val
      (differentialOperators k B).val)).codRestrict _ fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => rw [map_add]; exact add_mem hs ht
    | tmul P Q =>
      obtain ⟨m, hm⟩ := P.2
      obtain ⟨n, hn⟩ := Q.2
      exact ⟨m + n, hm.tensor hn⟩

/-- The algebra map sends `P ⊗ Q` to the tensor product of the two operators. -/
theorem tensorOperator_tmul (P : differentialOperators k A) (Q : differentialOperators k B)
    (a : A) (b : B) :
    (tensorOperator k A B (P ⊗ₜ[k] Q) : Module.End k (A ⊗[k] B)) (a ⊗ₜ[k] b) =
      (P : Module.End k A) a ⊗ₜ[k] (Q : Module.End k B) b :=
  rfl

end DerivedGeometry
