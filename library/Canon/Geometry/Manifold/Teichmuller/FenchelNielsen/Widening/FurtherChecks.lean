import Canon.Geometry.Manifold.Teichmuller.FenchelNielsen
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

namespace Matrix.ProjectiveSpecialLinearGroup

open scoped MatrixGroups OnePoint

/-- A lift to `SL(2, ℂ)` of `translation b` is, as a matrix, `[[r, b r], [0, r]]` with `r² = 1`.
Catalogue: qt-def-cusp-shape. -/
theorem exists_coe_eq_of_mk_eq_translation (b : ℂ) (g : SL(2, ℂ))
    (hg : (QuotientGroup.mk g : PSL(2, ℂ)) = translation b) :
    ∃ r : ℂ, r ^ 2 = 1 ∧ (g : Matrix (Fin 2) (Fin 2) ℂ) = !![r, b * r; 0, r] := by
  set t : SL(2, ℂ) := ⟨transvection 0 1 b, det_transvection_of_ne 0 1 (by decide) b⟩ with ht
  have hc : t⁻¹ * g ∈ Subgroup.center SL(2, ℂ) := QuotientGroup.eq.mp hg.symm
  obtain ⟨r, hr1, hr⟩ := SpecialLinearGroup.mem_center_iff.mp hc
  refine ⟨r, by simpa using hr1, ?_⟩
  have e : g = t * (t⁻¹ * g) := (mul_inv_cancel_left t g).symm
  have key : (g : Matrix (Fin 2) (Fin 2) ℂ) = transvection 0 1 b * scalar (Fin 2) r := by
    conv_lhs => rw [e]
    rw [SpecialLinearGroup.coe_mul, ← hr]
  rw [key]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transvection, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]

/-- Under the Möbius action `z ↦ (a z + b') / (c z + d)` on `ℂ ∪ {∞}`, every lift of
`translation b` to `SL(2, ℂ)` sends the finite point `z` to `z + b`.
Catalogue: qt-def-cusp-shape. -/
theorem translation_smul_coe (b : ℂ) (g : SL(2, ℂ))
    (hg : (QuotientGroup.mk g : PSL(2, ℂ)) = translation b) (z : ℂ) :
    (g : GL (Fin 2) ℂ) • (z : OnePoint ℂ) = ((z + b : ℂ) : OnePoint ℂ) := by
  obtain ⟨r, hr1, hr⟩ := exists_coe_eq_of_mk_eq_translation b g hg
  have hr0 : r ≠ 0 := by
    rintro rfl
    norm_num at hr1
  have h10 : (g : GL (Fin 2) ℂ) 1 0 = 0 := by
    rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, hr]; simp
  have h11 : (g : GL (Fin 2) ℂ) 1 1 = r := by
    rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, hr]; simp
  have h00 : (g : GL (Fin 2) ℂ) 0 0 = r := by
    rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, hr]; simp
  have h01 : (g : GL (Fin 2) ℂ) 0 1 = b * r := by
    rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, hr]; simp
  rw [OnePoint.smul_some_eq_ite, h10, h11, h00, h01, zero_mul, zero_add, if_neg hr0]
  congr 1
  field_simp

/-- Under the Möbius action on `ℂ ∪ {∞}`, every lift of `translation b` to `SL(2, ℂ)` fixes `∞`.
Catalogue: qt-def-cusp-shape. -/
theorem translation_smul_infty (b : ℂ) (g : SL(2, ℂ))
    (hg : (QuotientGroup.mk g : PSL(2, ℂ)) = translation b) :
    (g : GL (Fin 2) ℂ) • (∞ : OnePoint ℂ) = ∞ := by
  obtain ⟨r, -, hr⟩ := exists_coe_eq_of_mk_eq_translation b g hg
  rw [OnePoint.smul_infty_eq_self_iff, Matrix.SpecialLinearGroup.coe_GL_coe_matrix, hr]
  simp

/-- Under the Möbius action `z ↦ (a z + b') / (c z + d)` on `ℂ ∪ {∞}`, through any lift to
`SL(2, ℂ)`, `translation b` sends `z` to `z + b` and fixes `∞`.
Catalogue: qt-def-cusp-shape. -/
theorem translation_mobius (b : ℂ) (g : SL(2, ℂ))
    (hg : (QuotientGroup.mk g : PSL(2, ℂ)) = translation b) :
    (∀ z : ℂ, (g : GL (Fin 2) ℂ) • (z : OnePoint ℂ) = ((z + b : ℂ) : OnePoint ℂ)) ∧
      (g : GL (Fin 2) ℂ) • (∞ : OnePoint ℂ) = ∞ :=
  ⟨translation_smul_coe b g hg, translation_smul_infty b g hg⟩

end Matrix.ProjectiveSpecialLinearGroup
