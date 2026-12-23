/-
Multiplication of fields by `i`.
-/
import Canon.Lemmas.FloerApplications.Taubes.ScalarFraming

/-!
# Multiplication of fields by `i`

The complex structure for which the canonical framings along a deformation are complex.
-/

open scoped ContDiff
open Set SingularInstanton

noncomputable section

namespace FarFloer.Taubes

/-- Multiplication of fields by `i`. -/
def rotateField : CylinderField →ₗ[ℝ] CylinderField where
  toFun f s t := Complex.I * f s t
  map_add' f g := by funext s t; simp [mul_add]
  map_smul' r f := by funext s t; simp [Complex.real_smul]; ring

end FarFloer.Taubes

end
