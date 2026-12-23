import Canon.Lemmas.Khovanov.Frobenius
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The coproduct of Khovanov's Frobenius algebra is dual to its product

The trace form of `A = R[ε]` turns circles at one end of a surface into circles at the other end.
Turning a circle of the pair of pants of the product gives the pair of pants of the coproduct: the
coproduct is the only linear map `A → A ⊗ A` dual to the product under the trace form.
-/

open scoped TensorProduct DualNumber

namespace Checks.CoproductDual

open KhovanovB

variable {R : Type*} [CommRing R]

/-- The product of the traces of the two factors of a tensor. -/
noncomputable def tensorTrace : R[ε] ⊗[R] R[ε] →ₗ[R] R :=
  LinearMap.mul' R R ∘ₗ TensorProduct.map (counit R) (counit R)

/-- The product of the traces on a simple tensor. -/
@[simp]
theorem tensorTrace_tmul (a b : R[ε]) :
    tensorTrace (a ⊗ₜ[R] b) = counit R a * counit R b :=
  rfl

/-- A tensor is determined by its traces with the products of `1` and `ε`. -/
theorem eq_sum_tensorTrace (z : R[ε] ⊗[R] R[ε]) :
    z = tensorTrace (z * ε ⊗ₜ ε) • (1 : R[ε]) ⊗ₜ[R] (1 : R[ε]) +
      tensorTrace (z * ε ⊗ₜ 1) • (1 : R[ε]) ⊗ₜ[R] (ε : R[ε]) +
      tensorTrace (z * 1 ⊗ₜ ε) • (ε : R[ε]) ⊗ₜ[R] (1 : R[ε]) +
      tensorTrace (z * 1 ⊗ₜ 1) • (ε : R[ε]) ⊗ₜ[R] (ε : R[ε]) := by
  let t : R[ε] ⊗[R] R[ε] → R[ε] ⊗[R] R[ε] →ₗ[R] R := fun w => tensorTrace ∘ₗ LinearMap.mulRight R w
  have h : LinearMap.id = (t (ε ⊗ₜ ε)).smulRight ((1 : R[ε]) ⊗ₜ[R] (1 : R[ε])) +
      (t (ε ⊗ₜ 1)).smulRight ((1 : R[ε]) ⊗ₜ[R] (ε : R[ε])) +
      (t (1 ⊗ₜ ε)).smulRight ((ε : R[ε]) ⊗ₜ[R] (1 : R[ε])) +
      (t (1 ⊗ₜ 1)).smulRight ((ε : R[ε]) ⊗ₜ[R] (ε : R[ε])) := by
    apply dualNumber_tensor_linearMap_ext <;> simp [t]
  exact LinearMap.congr_fun h z

/-- **The coproduct is dual to the product.**  The coproduct is the only linear map `D` for which
the trace of `D a` with `b ⊗ c` is the trace of `a b c`. -/
theorem eq_comul_iff {D : R[ε] →ₗ[R] R[ε] ⊗[R] R[ε]} :
    D = comul R ↔ ∀ a b c, tensorTrace (D a * b ⊗ₜ c) = counit R (a * b * c) := by
  have hc : ∀ a b c : R[ε], tensorTrace (comul R a * b ⊗ₜ c) = counit R (a * b * c) := by
    intro a b c
    change (tensorTrace ∘ₗ LinearMap.mulRight R (b ⊗ₜ[R] c)) (comul R a) = _
    rw [comul_apply, map_add, map_smul, map_smul, map_add]
    simp [counit_apply]
    ring
  refine ⟨fun h => h ▸ hc, fun h => LinearMap.ext fun a => ?_⟩
  rw [eq_sum_tensorTrace (D a), eq_sum_tensorTrace (comul R a)]
  simp only [h, hc]

end Checks.CoproductDual
