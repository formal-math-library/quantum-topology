/-
The coefficients of the elements of a module after an extension of the scalars.
-/
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.Derivation.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Submodules after an extension of the scalars

Let `A` be a free algebra over `k`, and `V` a module over `k`.  An element of `A ⊗ V` has
coefficients in `V` with respect to a basis of `A`.  It lies in `A ⊗ W`, for a submodule `W` of `V`,
exactly when its coefficients lie in `W`.

## Main definitions

* `ComplementaryLemmas.Coefficients.component`: the coefficients.

## Main results

* `ComplementaryLemmas.Coefficients.mem_baseChange_iff`: the elements of `A ⊗ W`.
* `ComplementaryLemmas.Coefficients.lie_mem_baseChange`: brackets.
-/

noncomputable section

open TensorProduct

namespace ComplementaryLemmas.Coefficients

section BaseChange

variable {k A V : Type*} [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup V] [Module k V]
  [Module.Free k A]

/-- The coefficients of an element of `A ⊗ V` with respect to a basis of `A`. -/
def component (j : Module.Free.ChooseBasisIndex k A) : A ⊗[k] V →ₗ[k] V :=
  (TensorProduct.lid k V).toLinearMap ∘ₗ ((Module.Free.chooseBasis k A).coord j).rTensor V

theorem component_tmul (j : Module.Free.ChooseBasisIndex k A) (a : A) (v : V) :
    component j (a ⊗ₜ[k] v) = (Module.Free.chooseBasis k A).repr a j • v := rfl

omit [Module.Free k A] in
theorem mem_baseChange_range_iff {V' : Type*} [AddCommGroup V'] [Module k V'] (f : V' →ₗ[k] V)
    {x : A ⊗[k] V} : x ∈ (LinearMap.range f).baseChange A ↔ x ∈ LinearMap.range (f.lTensor A) := by
  constructor
  · rintro ⟨x, rfl⟩
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simpa only [map_add] using add_mem hx hy
    | tmul a w =>
      obtain ⟨w, v, rfl⟩ := w
      exact ⟨a ⊗ₜ v, rfl⟩
  · rintro ⟨x, rfl⟩
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simpa only [map_add] using add_mem hx hy
    | tmul a v => exact Submodule.tmul_mem_baseChange_of_mem a ⟨v, rfl⟩

theorem mem_baseChange_iff {W : Submodule k V} {x : A ⊗[k] V} :
    x ∈ W.baseChange A ↔ ∀ j, component j x ∈ W := by
  classical
  let b := Module.Free.chooseBasis k A
  constructor
  · rintro ⟨y, rfl⟩ j
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simpa only [map_add] using add_mem hy hz
    | tmul a w => exact W.smul_mem _ w.2
  · intro h
    have e := (TensorProduct.equivFinsuppOfBasisLeft b).symm_apply_apply x
    rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply] at e
    rw [← e]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.tmul_mem_baseChange_of_mem _ ?_
    rw [TensorProduct.equivFinsuppOfBasisLeft_apply]
    exact h j

end BaseChange

section Lie

variable {k A L : Type*} [CommRing k] [CommRing A] [Algebra k A] [LieRing L] [LieAlgebra k L]

theorem lie_mem_baseChange {W W' W'' : Submodule k L} (h : ∀ x ∈ W, ∀ y ∈ W', ⁅x, y⁆ ∈ W'')
    {x y : A ⊗[k] L} (hx : x ∈ W.baseChange A) (hy : y ∈ W'.baseChange A) :
    ⁅x, y⁆ ∈ W''.baseChange A := by
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  change LieAlgebra.ad A (A ⊗[k] L) _ _ ∈ _
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, zero_mem]
  | add x x' hx hx' => simpa only [map_add, LinearMap.add_apply] using add_mem hx hx'
  | tmul a x =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, zero_mem]
    | add y y' hy hy' => simpa only [map_add] using add_mem hy hy'
    | tmul b y => exact Submodule.tmul_mem_baseChange_of_mem _ (h _ x.2 _ y.2)

theorem ofDerivation_mem_baseChange {W : Submodule k L} (d : Derivation k A A) {x : A ⊗[k] L}
    (hx : x ∈ W.baseChange A) : Lie.Derivation.ofDerivation L d x ∈ W.baseChange A := by
  obtain ⟨x, rfl⟩ := hx
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa only [map_add] using add_mem hx hy
  | tmul a x => exact Submodule.tmul_mem_baseChange_of_mem _ x.2

variable [Module.Free k A]

theorem component_lie (j : Module.Free.ChooseBasisIndex k A) (x : A ⊗[k] L) (y : L) :
    component j ⁅x, (1 : A) ⊗ₜ[k] y⁆ = ⁅component j x, y⁆ := by
  change component j (LieAlgebra.ad A (A ⊗[k] L) x _) = _
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, zero_lie]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, add_lie, hx, hx']
  | tmul a x =>
    change component j ((a * 1) ⊗ₜ[k] ⁅x, y⁆) = _
    rw [component_tmul, component_tmul, mul_one, smul_lie]

end Lie

end ComplementaryLemmas.Coefficients
