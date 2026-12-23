import Canon.Geometry.Manifold.Teichmuller.FenchelNielsen
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

namespace Matrix.ProjectiveSpecialLinearGroup.TranslationSanity

open scoped MatrixGroups

open Matrix Matrix.ProjectiveSpecialLinearGroup

/-- The unipotent upper triangular matrix with corner entry `b`, of determinant one. -/
def lift (b : ℂ) : SL(2, ℂ) :=
  ⟨!![1, b; 0, 1], by simp [Matrix.det_fin_two]⟩

theorem coe_lift (b : ℂ) : (lift b : Matrix (Fin 2) (Fin 2) ℂ) = !![1, b; 0, 1] :=
  rfl

/-- Value: the translation by `b` is the class of the matrix with rows `(1, b)` and `(0, 1)`. -/
theorem translation_eq_mk (b : ℂ) : translation b = QuotientGroup.mk (lift b) := by
  unfold translation
  congr 1
  apply Subtype.ext
  rw [coe_lift]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.transvection, Matrix.single]

/-- The matrix of a translation acts on the sphere at infinity `ℂ ∪ {∞}` by `z ↦ z + b`. -/
theorem lift_smul_coe (b z : ℂ) :
    (Matrix.SpecialLinearGroup.toGL (lift b)) • (z : OnePoint ℂ) = ((z + b : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite]
  simp [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, coe_lift]

/-- The matrix of a translation fixes the point at infinity, where the cusp sits. -/
theorem lift_smul_infty (b : ℂ) :
    (Matrix.SpecialLinearGroup.toGL (lift b)) • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by
  rw [OnePoint.smul_infty_eq_ite]
  simp [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, coe_lift]

/-- Every matrix representing the translation by `b` acts on the sphere at infinity `ℂ ∪ {∞}` by
`z ↦ z + b`: the class in `PSL(2, ℂ)` determines the Möbius map. -/
theorem smul_coe_of_mk_eq_translation (b z : ℂ) (g : SL(2, ℂ))
    (hg : (QuotientGroup.mk g : PSL(2, ℂ)) = translation b) :
    (Matrix.SpecialLinearGroup.toGL g) • (z : OnePoint ℂ) = ((z + b : ℂ) : OnePoint ℂ) := by
  rw [translation_eq_mk, QuotientGroup.eq, Matrix.SpecialLinearGroup.mem_center_iff] at hg
  obtain ⟨r, hr, hrg⟩ := hg
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
  have hg' : (lift b : Matrix (Fin 2) (Fin 2) ℂ) = (g : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.scalar (Fin 2) r := by
    rw [hrg, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, ← mul_assoc,
      Matrix.mul_adjugate, g.det_coe, one_smul, one_mul]
  rw [coe_lift] at hg'
  have e00 := congrFun (congrFun hg' 0) 0
  have e01 := congrFun (congrFun hg' 0) 1
  have e10 := congrFun (congrFun hg' 1) 0
  have e11 := congrFun (congrFun hg' 1) 1
  simp [Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply] at e00 e01 e10 e11
  have h10 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := e10.resolve_right hr0
  have h11 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 := by
    intro h
    rw [h, zero_mul] at e11
    exact one_ne_zero e11
  have hne : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * z + (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 := by
    rwa [h10, zero_mul, zero_add]
  rw [OnePoint.smul_some_eq_ite]
  have hG : ∀ i j, Matrix.SpecialLinearGroup.toGL g i j = (g : Matrix (Fin 2) (Fin 2) ℂ) i j :=
    fun _ _ => rfl
  have hr2 : r ^ 2 = 1 := by simpa using hr
  rw [hG, hG, hG, hG, if_neg hne]
  congr 1
  have h00 : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = r := by
    linear_combination (-(g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) * hr2 - r * e00
  have h11' : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = r := by
    linear_combination (-(g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) * hr2 - r * e11
  rw [div_eq_iff hne, h10, e01, h00, h11']
  linear_combination (-(g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) * hr2

theorem lift_add (a b : ℂ) : lift (a + b) = lift a * lift b := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_lift, coe_lift, coe_lift]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- Translations compose by adding their parameters. -/
theorem translation_add (a b : ℂ) : translation (a + b) = translation a * translation b := by
  rw [translation_eq_mk, translation_eq_mk, translation_eq_mk, ← QuotientGroup.mk_mul, lift_add]

/-- The translation by `0` is the identity. -/
theorem translation_zero : translation 0 = 1 := by
  rw [translation_eq_mk, ← QuotientGroup.mk_one]
  congr 1
  apply Subtype.ext
  rw [coe_lift]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Two translations agree only if their parameters do: a matrix `(1, c; 0, 1)` with `c ≠ 0` is
not `± 1`. -/
theorem translation_injective : Function.Injective translation := by
  intro a b h
  rw [translation_eq_mk, translation_eq_mk, QuotientGroup.eq,
    Matrix.SpecialLinearGroup.mem_center_iff] at h
  obtain ⟨r, -, hr⟩ := h
  have h01 := congrFun (congrFun hr 0) 1
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, coe_lift, coe_lift,
    Matrix.adjugate_fin_two] at h01
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
  linear_combination h01

/-- The diagonal matrix with entries `2` and `1/2`, which acts by `z ↦ 4 z`. -/
noncomputable def dilation : SL(2, ℂ) :=
  ⟨!![2, 0; 0, 2⁻¹], by simp [Matrix.det_fin_two]⟩

theorem coe_dilation : (dilation : Matrix (Fin 2) (Fin 2) ℂ) = !![2, 0; 0, 2⁻¹] :=
  rfl

/-- Non-example: the class of the dilation `z ↦ 4 z` is not a translation. -/
theorem mk_dilation_ne_translation (b : ℂ) :
    (QuotientGroup.mk dilation : PSL(2, ℂ)) ≠ translation b := by
  intro h
  rw [translation_eq_mk, QuotientGroup.eq, Matrix.SpecialLinearGroup.mem_center_iff] at h
  obtain ⟨r, -, hr⟩ := h
  have h00 := congrFun (congrFun hr 0) 0
  have h11 := congrFun (congrFun hr 1) 1
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, coe_lift,
    coe_dilation, Matrix.adjugate_fin_two] at h00 h11
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h11
  rw [h00] at h11
  norm_num at h11

/-- The pair of translations by `1` and by `α` has cusp shape `α`. -/
theorem mem_cuspShape_translation (α : ℂ) : α ∈ cuspShape (translation 1) (translation α) :=
  ⟨1, by simp, by simp⟩

end Matrix.ProjectiveSpecialLinearGroup.TranslationSanity
