import Canon.Lemmas.Bicategory.DualPairModels
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# The plane paired with itself by a form that is not symmetric

The bilinear form `B(x, y) = x₀ y₀ + x₀ y₁ + x₁ y₁` on the plane `ℚ²` is non-degenerate and not
symmetric: `B(e₀, e₁) = 1` and `B(e₁, e₀) = 0`. It identifies the plane with its dual, and so
makes the plane dual to itself in the category of finite-dimensional rational vector spaces, with
the evaluation `x ⊗ y ↦ B(x, y)`. In this dual pair the two objects are the same, and the order
of the two arguments of the pairing is seen in its values.

* `CategoryTheory.LocallyDiscrete.shearForm`: the form `B`, with `shearForm_apply` and
  `shearForm_nondegenerate`.
* `CategoryTheory.LocallyDiscrete.shearPlaneIso`: the isomorphism `x ↦ B(x, ·)` of the plane
  with its dual.
* `CategoryTheory.LocallyDiscrete.shearPlaneDualPair`: the dual pair `left = right = ℚ²` of the
  locally discrete monoidal bicategory of rational vector spaces, with
  `shearPlaneDualPair_ev_apply`: its evaluation is `x ⊗ y ↦ B(x, y)`.
-/

open CategoryTheory Bicategory MonoidalCategory TensorProduct

namespace CategoryTheory.LocallyDiscrete

/-- The bilinear form `B(x, y) = x₀ y₀ + x₀ y₁ + x₁ y₁` on the plane `ℚ²`, with matrix
`!![1, 1; 0, 1]`. -/
noncomputable def shearForm : LinearMap.BilinForm ℚ (Fin 2 → ℚ) :=
  Matrix.toBilin' !![1, 1; 0, 1]

theorem shearForm_apply (x y : Fin 2 → ℚ) :
    shearForm x y = x 0 * y 0 + x 0 * y 1 + x 1 * y 1 := by
  simp [shearForm, Matrix.toBilin'_apply, Fin.sum_univ_two]

theorem shearForm_nondegenerate : shearForm.Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ (by simp [Matrix.det_fin_two])

/-- The isomorphism `x ↦ B(x, ·)` of the plane with its dual given by the form `B`. -/
noncomputable def shearPlaneIso : FGModuleCat.of ℚ (Fin 2 → ℚ) ≅
    FGModuleCat.FGModuleCatDual ℚ (FGModuleCat.of ℚ (Fin 2 → ℚ)) :=
  (shearForm.toDual shearForm_nondegenerate).toFGModuleCatIso

/-- The plane `ℚ²` as its own dual through the form `B(x, y) = x₀ y₀ + x₀ y₁ + x₁ y₁`: the dual
pair of the locally discrete monoidal bicategory of finite-dimensional rational vector spaces
with `left = right = ℚ²` and evaluation `x ⊗ y ↦ B(x, y)`. -/
noncomputable def shearPlaneDualPair : (monoidalBicategory (FGModuleCat ℚ)).DualPair :=
  @dualPairOfExactPairing (FGModuleCat ℚ) _ _ (FGModuleCat.of ℚ (Fin 2 → ℚ))
    (FGModuleCat.of ℚ (Fin 2 → ℚ)) (exactPairingCongrRight shearPlaneIso)

/-- The evaluation of the self-paired plane is the form: `x ⊗ y ↦ B(x, y)`. -/
theorem shearPlaneDualPair_ev_apply (x y : Fin 2 → ℚ) :
    shearPlaneDualPair.ev.as.hom.hom (x ⊗ₜ[ℚ] y) = x 0 * y 0 + x 0 * y 1 + x 1 * y 1 := by
  rw [← shearForm_apply]
  rfl

end CategoryTheory.LocallyDiscrete
