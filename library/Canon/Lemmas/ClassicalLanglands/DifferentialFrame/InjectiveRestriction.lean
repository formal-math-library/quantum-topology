import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Induced
import Mathlib.Algebra.Module.Injective
import Mathlib.RingTheory.Flat.Basic

/-!
# Injective modules over the operators are injective over the functions

The operators are free as a right module over the functions. So the module induced from a module
over the functions is exact in it, and injective modules over the operators restrict to injective
modules over the functions.

## Main results

* `ClassicalLanglands.DifferentialFrame.injective_of_injective`
-/

universe u

open scoped TensorProduct

namespace ClassicalLanglands.DifferentialFrame

variable {R D : Type u} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)

/-- **Injective modules over the operators** are injective over the functions. -/
theorem injective_of_injective {J : Type u} [AddCommGroup J] [Module D J] [Module R J]
    (hJ : ∀ (r : R) (x : J), Φ.coeff r • x = r • x) [Module.Injective D J] :
    Module.Injective R J := by
  refine ⟨fun X Y _ _ _ _ f hf g => ?_⟩
  have : Module.Free R Φ.RightModule := .of_basis Φ.rightBasis
  let L {Z : Type u} [AddCommGroup Z] [Module R Z] (f : X →ₗ[R] Z) :
      Φ.Induced X →ₗ[D] Φ.Induced Z :=
    { toFun := f.lTensor Φ.RightModule
      map_add' := map_add _
      map_smul' := fun P x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul Q m => rfl
        | add x y hx hy =>
          simp only [RingHom.id_apply] at hx hy ⊢
          rw [smul_add, map_add, map_add, hx, hy, smul_add] }
  obtain ⟨H, hH⟩ := Module.Injective.out (L f)
    (Module.Flat.lTensor_preserves_injective_linearMap f hf) ((Φ.actionMap J hJ).comp (L g))
  refine ⟨⟨⟨fun y => H (Φ.toRight 1 ⊗ₜ y), fun x y => ?_⟩, fun r y => ?_⟩, fun x => ?_⟩
  · rw [TensorProduct.tmul_add, map_add]
  · have h1 : Φ.toRight 1 ⊗ₜ[R] (r • y) = Φ.coeff r • (Φ.toRight 1 ⊗ₜ[R] y) := by
      rw [← TensorProduct.smul_tmul, Φ.smul_toRight, TensorProduct.smul_tmul']
      congr 1
      change (1 * Φ.coeff r : D) = Φ.coeff r * 1
      rw [one_mul, mul_one]
    exact (congrArg H h1).trans ((map_smul H _ _).trans (hJ r _))
  · exact (hH (Φ.toRight 1 ⊗ₜ x)).trans (one_smul D (g x))

end ClassicalLanglands.DifferentialFrame
