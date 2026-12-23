/-
Abstract Seifert forms are the bilinear forms with a unimodular skew part.
-/
import Canon.Knot.AlgebraicConcordance
import Mathlib.LinearAlgebra.Determinant

/-!
# Abstract Seifert forms and unimodularity

An abstract Seifert form is a bilinear form `V` on a finitely generated free `ℤ`-module `M` such
that `V - Vᵗ` is unimodular, which means that `x ↦ (V - Vᵗ) (x, ·)` is an isomorphism of `M` with
its dual.  The library asks for a basis in which the Gram matrix of `V - Vᵗ` has determinant `±1`.
The two conditions agree, and any basis may be taken.

## Main results

* `Checks.SeifertForm.isUnit_det_toMatrix_iff`: a form is unimodular exactly when its Gram matrix in
  a given basis has determinant `±1`.
* `Checks.SeifertForm.isSeifertForm_iff`: abstract Seifert forms through the dual module.
* `Checks.SeifertForm.isSeifertForm_iff_isUnit_det`: abstract Seifert forms in any given basis.
-/

open LinearMap (BilinForm)
open Module

namespace Checks.SeifertForm

variable {M ι : Type*} [AddCommGroup M] [Fintype ι] [DecidableEq ι]

/-- The Gram matrix of an integer bilinear form in a basis has determinant `±1` exactly when the
form identifies the module with its dual. -/
theorem isUnit_det_toMatrix_iff (b : Basis ι ℤ M) (B : BilinForm ℤ M) :
    IsUnit (LinearMap.BilinForm.toMatrix b B).det ↔ Function.Bijective B := by
  have h : LinearMap.BilinForm.toMatrix b B = (LinearMap.toMatrix b b.dualBasis B).transpose := by
    ext i j
    simp [LinearMap.toMatrix_apply, LinearMap.BilinForm.toMatrix_apply]
  rw [h, Matrix.det_transpose]
  exact ⟨fun hB => (LinearEquiv.ofIsUnitDet hB).bijective,
    fun hB => (LinearEquiv.ofBijective B hB).isUnit_det b b.dualBasis⟩

/-- **Abstract Seifert forms** are the bilinear forms `V` on finitely generated free `ℤ`-modules for
which `V - Vᵗ` identifies the module with its dual. -/
theorem isSeifertForm_iff (V : BilinForm ℤ M) :
    V.IsSeifertForm ↔ Module.Finite ℤ M ∧ Module.Free ℤ M ∧ Function.Bijective (V - V.flip) := by
  refine ⟨fun ⟨n, b, h⟩ => ⟨.of_basis b, .of_basis b, (isUnit_det_toMatrix_iff b _).1 h⟩, ?_⟩
  rintro ⟨_, _, h⟩
  exact ⟨_, finBasis ℤ M, (isUnit_det_toMatrix_iff _ _).2 h⟩

/-- Whether a form is an abstract Seifert form can be read off in any finite basis. -/
theorem isSeifertForm_iff_isUnit_det (b : Basis ι ℤ M) (V : BilinForm ℤ M) :
    V.IsSeifertForm ↔ IsUnit (LinearMap.BilinForm.toMatrix b (V - V.flip)).det := by
  rw [isSeifertForm_iff, isUnit_det_toMatrix_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨.of_basis b, .of_basis b, h⟩⟩

end Checks.SeifertForm
