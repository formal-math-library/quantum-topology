/-
The iterated comultiplication applied to the first leg of an R-matrix.
-/
import Canon.Agreement.Hopf.Integral
import Canon.RingTheory.HopfAlgebra.Quasitriangular.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Iterated comultiplication of an R-matrix

If `R = ∑ a j ⊗ b j` satisfies `(Δ ⊗ id) R = R₁₃ R₂₃` and `(ε ⊗ id) R = 1`, then `(Δ_n ⊗ id) R` is
`R_{1,n+1} ⋯ R_{n,n+1}`: the sum over the words `J` in the indices of the tensor of the `a (J i)`
with the ordered product of the `b (J i)`.

## Main results

* `RefAgreement.sum_iterComul_tmul`: the identity for a family of tensors.
* `RefAgreement.sum_iterComul_tmul_of_isQuasitriangular`: the identity for a universal R-matrix.
-/

open Coalgebra
open scoped TensorProduct

namespace RefAgreement

/-- If the first legs of `∑ a j ⊗ b j` comultiply as `R₁₃ R₂₃` and have counit `1`, their iterated
comultiplication is the sum over words, with the second legs multiplied in the order of the
word. -/
theorem sum_iterComul_tmul {R C B ι : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] [Semiring B] [Algebra R B] [Fintype ι] (a : ι → C) (b : ι → B)
    (hΔ : ∑ j, comul (R := R) (a j) ⊗ₜ[R] b j = ∑ j, ∑ k, (a j ⊗ₜ[R] a k) ⊗ₜ[R] (b j * b k))
    (hε : ∑ j, counit (R := R) (a j) • b j = 1) :
    ∀ n : ℕ, ∑ j, iterComul R C n (a j) ⊗ₜ[R] b j =
      ∑ J : Fin n → ι, PiTensorProduct.tprod R (fun i => a (J i)) ⊗ₜ[R]
        (List.ofFn fun i => b (J i)).prod
  | 0 => by
    have h0 : ∀ c : C, iterComul R C 0 c =
        counit (R := R) c • PiTensorProduct.tprod R (fun i : Fin 0 => (i.elim0 : C)) := fun c => by
      simp only [iterComul, LinearMap.comp_apply, LinearEquiv.coe_coe,
        PiTensorProduct.isEmptyEquiv_symm_apply]
      exact congrArg (fun v => counit (R := R) c • PiTensorProduct.tprod R v)
        (funext fun i => i.elim0)
    simp only [h0, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, hε, List.ofFn_zero,
      List.prod_nil, Finset.univ_unique, Finset.sum_singleton]
    congr 2
    exact funext fun i => i.elim0
  | n + 1 => by
    let leg : C →ₗ[R] ⨂[R]^1 C :=
      (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 => C) 0).symm.toLinearMap
    have app : ∀ (J : Fin n → C) (c : C),
        TensorPower.mulEquiv (PiTensorProduct.tprod R J ⊗ₜ[R] leg c) =
          PiTensorProduct.tprod R (Fin.snoc J c) := fun J c => by
      simp only [leg, LinearEquiv.coe_coe, PiTensorProduct.subsingletonEquiv_symm_apply']
      rw [← TensorPower.gMul_def, TensorPower.tprod_mul_tprod, Fin.append_right_eq_snoc]
    let f : C ⊗[R] C →ₗ[R] ⨂[R]^(n + 1) C :=
      TensorPower.mulEquiv.toLinearMap ∘ₗ TensorProduct.map (iterComul R C n) leg
    have hleft : ∀ j, iterComul R C (n + 1) (a j) = f (comul (a j)) := fun _ => rfl
    let g : ι → (⨂[R]^n C) ⊗[R] B →ₗ[R] (⨂[R]^(n + 1) C) ⊗[R] B := fun k =>
      TensorProduct.map
        (TensorPower.mulEquiv.toLinearMap ∘ₗ (TensorProduct.mk R _ _).flip (leg (a k)))
        (LinearMap.mulRight R (b k))
    calc ∑ j, iterComul R C (n + 1) (a j) ⊗ₜ[R] b j
        = TensorProduct.map f LinearMap.id (∑ j, comul (R := R) (a j) ⊗ₜ[R] b j) := by
          simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, hleft]
      _ = ∑ k, g k (∑ j, iterComul R C n (a j) ⊗ₜ[R] b j) := by
          rw [hΔ]
          simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, f, g,
            LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.flip_apply, TensorProduct.mk_apply,
            LinearMap.mulRight_apply]
          rw [Finset.sum_comm]
      _ = ∑ k, ∑ J : Fin n → ι,
          PiTensorProduct.tprod R (a ∘ (Fin.snoc J k : Fin (n + 1) → ι)) ⊗ₜ[R]
            (List.ofFn (b ∘ (Fin.snoc J k : Fin (n + 1) → ι))).prod := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [sum_iterComul_tmul a b hΔ hε n, map_sum]
          refine Finset.sum_congr rfl fun J _ => ?_
          simp only [g, TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
            LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.mulRight_apply, app,
            List.ofFn_succ', List.prod_concat, Function.comp_apply, Fin.snoc_castSucc,
            Fin.snoc_last]
          congr 2
          exact (Fin.comp_snoc a J k).symm
      _ = _ := by
          rw [← Fintype.sum_prod_type']
          exact Fintype.sum_equiv (Fin.snocEquiv fun _ => ι) _ _ fun _ => rfl

/-- A universal R-matrix `∑ a j ⊗ b j` goes to `R_{1,n+1} ⋯ R_{n,n+1}` under `Δ_n ⊗ id`. -/
theorem sum_iterComul_tmul_of_isQuasitriangular {k H ι : Type*} [CommRing k] [Ring H]
    [HopfAlgebra k H] [Fintype ι] (a b : ι → H)
    (hR : HopfAlgebra.IsQuasitriangular (∑ j, a j ⊗ₜ[k] b j)) (n : ℕ) :
    ∑ j, iterComul k H n (a j) ⊗ₜ[k] b j =
      ∑ J : Fin n → ι, PiTensorProduct.tprod k (fun i => a (J i)) ⊗ₜ[k]
        (List.ofFn fun i => b (J i)).prod := by
  have hΔ : ∑ j, comul (R := k) (a j) ⊗ₜ[k] b j =
      ∑ j, ∑ l, (a j ⊗ₜ[k] a l) ⊗ₜ[k] (b j * b l) := by
    have h := hR.comul_left
    simp [map_sum, Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul] at h
    exact h.trans Finset.sum_comm
  refine sum_iterComul_tmul a b hΔ ?_ n
  have h := congrArg (TensorProduct.map
    ((TensorProduct.lid k H).toLinearMap ∘ₗ (counit (R := k) (A := H)).rTensor H)
      (LinearMap.id (R := k) (M := H))) hΔ
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    rTensor_counit_comul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, one_smul,
    LinearMap.id_coe, id_eq] at h
  have h1 : (1 : H) ⊗ₜ[k] (∑ j, counit (R := k) (a j) • b j) = 1 := by
    refine hR.isUnit.mul_right_cancel ((?_ : _ = _).trans (h.symm.trans (one_mul _).symm))
    simp only [TensorProduct.tmul_sum, Finset.sum_mul, Finset.mul_sum,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, smul_mul_assoc, TensorProduct.smul_tmul]
    exact Finset.sum_comm
  have h2 := congrArg ((TensorProduct.lid k H).toLinearMap ∘ₗ
    (counit (R := k) (A := H)).rTensor H) h1
  simpa [Algebra.TensorProduct.one_def] using h2

end RefAgreement
