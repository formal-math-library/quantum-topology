import Canon.AlgebraicTopology.TQFT.LandauGinzburg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace LandauGinzburgOffRegime

section Multivariable

open MvPolynomial

/-- Morse over `ℝ` but not over `ℂ`: `W = 3X⁵ + 10X³ + 15X` has `W' = 15(X² + 1)²`, with no real
root, so the Morse condition over `ℝ` holds with nothing to test; over `ℂ` the critical point
`i` has `W''(i) = 60 i (i² + 1) = 0`, so `W` is not Morse there.
Catalogue: qt-con-jacobian-ring-trace-as-a-sum-over-morse-critical-points. -/
theorem isMorse_real_and_not_isMorse_complex :
    IsMorse (C 3 * X 0 ^ 5 + C 10 * X 0 ^ 3 + C 15 * X 0 : MvPolynomial (Fin 1) ℝ) ∧
      ¬ IsMorse (C 3 * X 0 ^ 5 + C 10 * X 0 ^ 3 + C 15 * X 0 : MvPolynomial (Fin 1) ℂ) := by
  constructor
  · intro p hp
    exfalso
    have hd : eval p (pderiv 0
        (C 3 * X 0 ^ 5 + C 10 * X 0 ^ 3 + C 15 * X 0 : MvPolynomial (Fin 1) ℝ)) =
        15 * (p 0 ^ 2 + 1) ^ 2 := by
      simp
      ring
    have h := hp 0
    rw [hd] at h
    nlinarith [sq_nonneg (p 0)]
  · intro h
    have hd : eval (fun _ => Complex.I) (pderiv 0
        (C 3 * X 0 ^ 5 + C 10 * X 0 ^ 3 + C 15 * X 0 : MvPolynomial (Fin 1) ℂ)) =
        15 * (Complex.I ^ 2 + 1) ^ 2 := by
      simp
      ring
    have hh : eval (fun _ => Complex.I)
        (hessianDet (C 3 * X 0 ^ 5 + C 10 * X 0 ^ 3 + C 15 * X 0 : MvPolynomial (Fin 1) ℂ)) =
        60 * Complex.I * (Complex.I ^ 2 + 1) := by
      have h5 : pderiv 0 (5 : MvPolynomial (Fin 1) ℂ) = 0 := (pderiv 0).map_natCast 5
      have h3 : pderiv 0 (3 : MvPolynomial (Fin 1) ℂ) = 0 := (pderiv 0).map_natCast 3
      rw [hessianDet, Matrix.det_fin_one]
      simp [h5, h3]
      ring
    refine h (fun _ => Complex.I) (fun i => ?_) ?_
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [hd, Complex.I_sq]
      norm_num
    · rw [hh, Complex.I_sq]
      norm_num

end Multivariable

section OneVariable

open Polynomial

end OneVariable

end LandauGinzburgOffRegime

end
