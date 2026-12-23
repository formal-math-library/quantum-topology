import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

namespace Aliases.AlgebraF

open scoped MatrixGroups UpperHalfPlane

theorem modularGroup_smul_coe (g : SL(2, ℤ)) (z : ℍ) :
    ((g • z : ℍ) : ℂ) = ((g 0 0 : ℂ) * z + g 0 1) / ((g 1 0 : ℂ) * z + g 1 1) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]

theorem modularGroup_smul_I_value :
    ∃ g : SL(2, ℤ), (g : Matrix (Fin 2) (Fin 2) ℤ) = !![2, 1; 1, 1] ∧
      ((g • UpperHalfPlane.I : ℍ) : ℂ) = (3 + Complex.I) / 2 := by
  let g : SL(2, ℤ) := ⟨!![2, 1; 1, 1], by rw [Matrix.det_fin_two_of]; norm_num⟩
  refine ⟨g, rfl, ?_⟩
  rw [modularGroup_smul_coe g, UpperHalfPlane.coe_I]
  have h : (1 : ℂ) * Complex.I + 1 ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    simp at this
  have h00 : g 0 0 = 2 := rfl
  have h01 : g 0 1 = 1 := rfl
  have h10 : g 1 0 = 1 := rfl
  have h11 : g 1 1 = 1 := rfl
  rw [h00, h01, h10, h11, Int.cast_ofNat, Int.cast_one, div_eq_div_iff h (by norm_num)]
  ring_nf
  rw [Complex.I_sq]
  ring

end Aliases.AlgebraF
