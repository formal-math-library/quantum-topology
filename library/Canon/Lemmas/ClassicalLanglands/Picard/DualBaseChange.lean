import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.RingTheory.Finiteness.Projective

/-!
# The dual of a finite projective module commutes with change of base

Mathlib proves this for finite free modules; both sides are natural in the module, so it passes
to their direct summands.
-/

open scoped TensorProduct

namespace ClassicalLanglands.Picard

variable {R : Type*} [CommRing R] (A : Type*) [CommRing A] [Algebra R A]

/-- Forms on a module, extended along `R → A`, as forms on the extended module. -/
noncomputable def dualBaseChange (V : Type*) [AddCommGroup V] [Module R V] :
    A ⊗[R] Module.Dual R V →ₗ[A] Module.Dual A (A ⊗[R] V) :=
  (Module.Dual.baseChange A).liftBaseChange A

theorem dualBaseChange_tmul {V : Type*} [AddCommGroup V] [Module R V] (a : A)
    (f : Module.Dual R V) (b : A) (v : V) :
    dualBaseChange A V (a ⊗ₜ f) (b ⊗ₜ v) = a * (f v • b) := by
  simp [dualBaseChange]

theorem dualBaseChange_dualMap {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W]
    [Module R W] (g : V →ₗ[R] W) (z : A ⊗[R] Module.Dual R W) :
    dualBaseChange A V (g.dualMap.baseChange A z) =
      (dualBaseChange A W z).comp (g.baseChange A) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp [hz, hz', LinearMap.add_comp]
  | tmul a f => ext v; simp [dualBaseChange_tmul]

/-- The dual of a finite projective module commutes with every change of base. -/
theorem bijective_dualBaseChange (V : Type*) [AddCommGroup V] [Module R V] [Module.Finite R V]
    [Module.Projective R V] : Function.Bijective (dualBaseChange (R := R) A V) := by
  obtain ⟨n, π, s, -, -, hπs⟩ := Module.Finite.exists_comp_eq_id_of_projective R V
  let ibc := TensorProduct.isBaseChange R (Fin n → R) A
  have hfree : dualBaseChange (R := R) A (Fin n → R) = ibc.toDualBaseChange.toLinearMap :=
    TensorProduct.AlgebraTensorModule.ext fun a f ↦ TensorProduct.AlgebraTensorModule.ext
      fun b v ↦ by
        have h : b ⊗ₜ[R] v = b • (TensorProduct.mk R A (Fin n → R) 1 v) := by
          simp [TensorProduct.smul_tmul']
        rw [dualBaseChange_tmul, LinearEquiv.coe_coe, h, _root_.map_smul,
          ibc.toDualBaseChange_tmul, smul_eq_mul, Algebra.smul_def]
        ring
  have hid : ∀ z, s.dualMap.baseChange A (π.dualMap.baseChange A z) = z := fun z ↦ by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
      LinearMap.dualMap_comp_dualMap, hπs, LinearMap.dualMap_id, LinearMap.baseChange_id,
      LinearMap.id_apply]
  refine ⟨fun z w h ↦ ?_, fun g ↦ ?_⟩
  · rw [← hid z, ← hid w]
    congr 1
    refine ibc.toDualBaseChange.injective ?_
    rw [← LinearEquiv.coe_coe, ← hfree, dualBaseChange_dualMap, dualBaseChange_dualMap, h]
  · obtain ⟨z, hz⟩ := ibc.toDualBaseChange.surjective (g.comp (π.baseChange A))
    refine ⟨s.dualMap.baseChange A z, ?_⟩
    rw [dualBaseChange_dualMap, hfree, LinearEquiv.coe_coe, hz, LinearMap.comp_assoc,
      ← LinearMap.baseChange_comp, hπs, LinearMap.baseChange_id, LinearMap.comp_id]

end ClassicalLanglands.Picard
