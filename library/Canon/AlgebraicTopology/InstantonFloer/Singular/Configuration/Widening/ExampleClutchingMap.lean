import Canon.AlgebraicTopology.InstantonFloer.Singular.Configuration
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace InstantonFloer.ClutchingRows

open InstantonFloer

/-- On its regime the clutching sees only the unit normal vector: scaling `z` by a positive real
does not change `ρ`. -/
theorem clutchingMap_ofReal_mul (z : ℂ) {r : ℝ} (hr : 0 < r) :
    clutchingMap ((r : ℂ) * z) = clutchingMap z := by
  apply Subtype.ext
  simp only [clutchingMap, Complex.arg_real_mul z hr]

/-- The entry `c` of `ρ` is `Re (z/‖z‖)` exactly off `z = 0`: at `z = 0`, where the page has no
unit normal vector, the value is a fallback (that of the direction `1`), not the formula. -/
theorem clutchingMap_one_one_eq_iff (z : ℂ) :
    (clutchingMap z : Matrix (Fin 3) (Fin 3) ℝ) 1 1 = z.re / ‖z‖ ↔ z ≠ 0 := by
  constructor
  · rintro h rfl
    simp [clutchingMap, Complex.arg_zero] at h
  · intro hz
    simp [clutchingMap, Complex.cos_arg hz]

/-- The fallback at `z = 0` is the value in the direction `1`. -/
theorem clutchingMap_zero : clutchingMap 0 = clutchingMap 1 := by
  apply Subtype.ext
  simp [clutchingMap, Complex.arg_zero, Complex.arg_one]

end InstantonFloer.ClutchingRows
