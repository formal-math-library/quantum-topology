/-
Comodules over a finite-dimensional coalgebra as modules over its dual algebra.
-/
import Canon.Comodule.Basic
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# Comodules and modules over the dual algebra

The linear functionals on a coalgebra, with their convolution product, act on every comodule.
Over a finite-dimensional coalgebra every module over the algebra of functionals arises in
this way, from exactly one coaction (Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*,
Exercise 1.9.3).

## Main statements

* `Checks.Comodules.existsUnique_coaction`: an action of the algebra of functionals on a
  finite-dimensional coalgebra comes from exactly one coaction.
-/

open scoped TensorProduct

universe u v w

namespace Checks.Comodules

variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
  {V : Type w} [AddCommGroup V] [Module k V] {ι : Type*} [Fintype ι] (b : Module.Basis ι k A)

/-- An element of `V ⊗ A` is recovered from its contractions with the dual basis of `A`. -/
private theorem sum_contract_tmul (t : V ⊗[k] A) :
    ∑ i, TensorProduct.rid k V ((b.coord i).lTensor V t) ⊗ₜ[k] b i = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v a =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, TensorProduct.smul_tmul,
      ← TensorProduct.tmul_sum, Module.Basis.coord_apply, b.sum_repr]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]

/-- An element of `A ⊗ A` is recovered from its values on pairs of dual basis vectors. -/
private theorem sum_values_smul_tmul (t : A ⊗[k] A) :
    ∑ j, ∑ i, LinearMap.mul' k k (TensorProduct.map (b.coord j) (b.coord i) t) •
      (b j ⊗ₜ[k] b i) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, Module.Basis.coord_apply,
      TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul]
    exact Finset.sum_comm
  | add x y hx hy =>
    simp only [map_add, add_smul, Finset.sum_add_distrib, hx, hy]

variable [Coalgebra k A] (ρ : WithConv (A →ₗ[k] k) →ₐ[k] Module.End k V)

/-- The coaction `v ↦ ∑ (bᵢ* v) ⊗ bᵢ` that an action of the functionals gives. -/
private noncomputable def coaction : V →ₗ[k] V ⊗[k] A :=
  ∑ i, (TensorProduct.mk k V A).flip (b i) ∘ₗ ρ (WithConv.toConv (b.coord i))

private theorem coaction_apply (v : V) :
    coaction b ρ v = ∑ i, ρ (WithConv.toConv (b.coord i)) v ⊗ₜ[k] b i := by
  simp [coaction]

/-- A functional is the combination of the dual basis with its values as coefficients. -/
private theorem sum_smul_coord (φ : WithConv (A →ₗ[k] k)) (v : V) :
    ∑ i, φ.ofConv (b i) • ρ (WithConv.toConv (b.coord i)) v = ρ φ v := by
  have h : φ = ∑ i, φ.ofConv (b i) • WithConv.toConv (b.coord i) := by
    apply WithConv.ofConv_injective
    rw [WithConv.ofConv_sum]
    exact (b.sum_dual_apply_smul_coord φ.ofConv).symm
  conv_rhs => rw [h]
  simp

private theorem contract_coaction (φ : WithConv (A →ₗ[k] k)) (v : V) :
    TensorProduct.rid k V (φ.ofConv.lTensor V (coaction b ρ v)) = ρ φ v := by
  rw [coaction_apply, ← sum_smul_coord b ρ φ v]
  simp

private theorem coassoc_coaction :
    (TensorProduct.assoc k V A A).toLinearMap ∘ₗ (coaction b ρ).rTensor A ∘ₗ coaction b ρ =
      (Coalgebra.comul (R := k) (A := A)).lTensor V ∘ₗ coaction b ρ := by
  ext v
  have hmul (j i : ι) : ρ (WithConv.toConv (b.coord j)) (ρ (WithConv.toConv (b.coord i)) v) =
      ∑ l, LinearMap.mul' k k (TensorProduct.map (b.coord j) (b.coord i)
        (Coalgebra.comul (R := k) (b l))) • ρ (WithConv.toConv (b.coord l)) v := by
    rw [← Module.End.mul_apply, ← map_mul, ← sum_smul_coord b ρ]
    rfl
  simp only [LinearMap.comp_apply, coaction_apply, map_sum, LinearMap.lTensor_tmul,
    LinearMap.rTensor_tmul, TensorProduct.sum_tmul, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
    hmul]
  conv_rhs =>
    enter [2, l]
    rw [← sum_values_smul_tmul b (Coalgebra.comul (R := k) (b l))]
  simp only [TensorProduct.tmul_sum, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private theorem counit_coaction :
    (Coalgebra.counit (R := k) (A := A)).lTensor V ∘ₗ coaction b ρ =
      (TensorProduct.mk k V k).flip 1 := by
  ext v
  apply (TensorProduct.rid k V).injective
  have h := contract_coaction b ρ 1 v
  rw [map_one] at h
  simpa using! h

/-- Over a finite-dimensional coalgebra an action of the algebra of functionals, with the
convolution product, comes from exactly one coaction. -/
theorem existsUnique_coaction [Module.Finite k A] :
    ∃! c : V →ₗ[k] V ⊗[k] A,
      (∃ (M : Comod.{u, v, w} k A) (e : M ≃ₗ[k] V),
        c ∘ₗ e.toLinearMap = e.toLinearMap.rTensor A ∘ₗ M.coact) ∧
      ∀ φ v, TensorProduct.rid k V (φ.ofConv.lTensor V (c v)) = ρ φ v := by
  let b := Module.finBasis k A
  refine ⟨coaction b ρ, ⟨⟨⟨V, coaction b ρ, coassoc_coaction b ρ, counit_coaction b ρ⟩,
    LinearEquiv.refl k V, ?_⟩, contract_coaction b ρ⟩, fun c ⟨_, hc⟩ ↦ ?_⟩
  · exact congrArg (· ∘ₗ coaction b ρ) (LinearMap.rTensor_id A V).symm
  · ext v
    rw [← sum_contract_tmul b (c v), coaction_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← hc]

end Checks.Comodules
