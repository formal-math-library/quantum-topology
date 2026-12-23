/-
Nondegenerate maps to the tensor square of a semisimple Lie algebra, by the Killing form.
-/
import Canon.Algebra.Lie.YangBaxter.Spectral
import Mathlib.Algebra.Lie.CartanCriterion

/-!
# Nondegeneracy by the Killing form

The Killing form identifies the tensor square of a simple complex Lie algebra with its linear
endomorphisms.  A map `r` to the tensor square is nondegenerate when the determinant of the
endomorphism `r u` is not identically zero.

## Main results

* `Checks.SpectralYangBaxter.isNondegenerateOn_iff_det_killingForm`
-/

open TensorProduct Module LieAlgebra

namespace Checks.SpectralYangBaxter

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

/-- The endomorphism `z ↦ κ(x, z) y` of a tensor `x ⊗ y` is the map `φ ↦ φ(x) y` of the dual space
after the Killing form `κ`. -/
private theorem dualTensorHom_killingForm (t : g ⊗[ℂ] g) :
    dualTensorHom ℂ g g ((killingForm ℂ g).rTensor g t) =
      dualTensorHom ℂ (Dual ℂ g) g ((Dual.eval ℂ g).rTensor g t) ∘ₗ killingForm ℂ g := by
  ext z
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [LieModule.traceForm_comm ℂ g g x z]
  | add x y hx hy => simp_all

/-- **Nondegeneracy by the Killing form.** A map to `g ⊗ g`, read by the Killing form as a map to the
endomorphisms of `g`, is nondegenerate exactly when its determinant is not identically zero. -/
theorem isNondegenerateOn_iff_det_killingForm [FiniteDimensional ℂ g] [HasTrivialRadical ℂ g]
    (r : ℂ → g ⊗[ℂ] g) (U : Set ℂ) : IsNondegenerateOn r U ↔ ∃ u ∈ U, IsRegularAt r u ∧
      (dualTensorHom ℂ g g ((killingForm ℂ g).rTensor g (r u))).det ≠ 0 := by
  have hκ : Function.Bijective (killingForm ℂ g) := by
    have h : Function.Injective (killingForm ℂ g) :=
      LinearMap.ker_eq_bot.1 (IsKilling.ker_killingForm_eq_bot ℂ g)
    exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 h⟩
  refine exists_congr fun u => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det, Module.End.isUnit_iff,
    dualTensorHom_killingForm]
  exact (Function.Bijective.of_comp_iff _ hκ).symm

end Checks.SpectralYangBaxter
