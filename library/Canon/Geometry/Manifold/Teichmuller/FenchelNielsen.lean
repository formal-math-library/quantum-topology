import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Transvection


/-!
# Translations and cusp shapes

## Main definitions

* `Matrix.ProjectiveSpecialLinearGroup.translation`: the class of a translation.
* `Matrix.ProjectiveSpecialLinearGroup.cuspShape`: the shapes of a pair of commuting motions.
-/

open scoped MatrixGroups

noncomputable section

namespace Matrix.ProjectiveSpecialLinearGroup

def translation (b : ℂ) : PSL(2, ℂ) :=
  QuotientGroup.mk (⟨transvection 0 1 b, det_transvection_of_ne 0 1 (by decide) b⟩ : SL(2, ℂ))

def cuspShape (g₁ g₂ : PSL(2, ℂ)) : Set ℂ :=
  {α | ∃ h : PSL(2, ℂ), h * g₁ * h⁻¹ = translation 1 ∧ h * g₂ * h⁻¹ = translation α}

end Matrix.ProjectiveSpecialLinearGroup
