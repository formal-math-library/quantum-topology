import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil.Universal.Widening.CheckInvariantFormsDiag
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

namespace LieGroup.invariantForms

open scoped Manifold ContDiff

/-- Degenerate case (`ℝˣ` is abelian, so `Ad` is the identity): the product form
`(x, y) ↦ x y` on `Lie(ℝˣ) = ℝ` lies in `invariantForms` in degree `2`. -/
theorem exists_units_real_prodForm :
    ∃ P : invariantForms 𝓘(ℝ, ℝ) ℝˣ 2,
      (P : MultilinearMap ℝ (fun _ : Fin 2 => GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) ℝ) =
        MultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ := by
  have hAd : ∀ g : ℝˣ,
      adjoint 𝓘(ℝ, ℝ) ℝˣ g = ContinuousLinearMap.id ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) := by
    intro g
    have h : (fun h : ℝˣ => g * h * g⁻¹) = id :=
      funext fun h => by rw [mul_comm g h, mul_inv_cancel_right]; rfl
    rw [adjoint, h, mfderiv_id]
  refine ⟨⟨MultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ, fun σ x => ?_, fun g x => ?_⟩, rfl⟩
  · show ∏ i, @id ℝ (x (σ i)) = ∏ i, @id ℝ (x i)
    exact Equiv.prod_comp σ fun i => @id ℝ (x i)
  · simp [hAd]

/-- Degenerate case (`ℝˣ` is abelian, so `Ad` is the identity and invariance goes untested): for
the product form `(x, y) ↦ x y` on `Lie(ℝˣ) = ℝ`, the polynomial `diag P` is `x ↦ x²`, with no
normalising factor such as `1/2!`.
Catalogue: qt-def-ring-of-adjoint-invariant-polynomials-on-a-lie-algebra. -/
theorem diag_units_real_prodForm (P : invariantForms 𝓘(ℝ, ℝ) ℝˣ 2)
    (hP : (P : MultilinearMap ℝ (fun _ : Fin 2 => GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) ℝ) =
      MultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ) (x : ℝ) :
    diag 𝓘(ℝ, ℝ) ℝˣ 2 P x = x ^ 2 := by
  show (P : MultilinearMap ℝ (fun _ : Fin 2 => GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) ℝ) (fun _ => x) = _
  rw [hP]
  show ∏ _i : Fin 2, x = x ^ 2
  simp [sq]

end LieGroup.invariantForms
