import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.PrincipalSeries

/-!
# The big cell of `GL(2)` over a non-archimedean local field

Elements of the principal series `B(μ₁, μ₂)` are determined by their value at `1` and by their
values `f(w n(x))` on the big cell, `w` the Weyl element and `n(x)` the upper unipotent matrix.
If `f(1) = 0`, then `x ↦ f(w n(x))` is locally constant with compact support.
-/

open ValuativeRel Matrix IsNonarchimedeanLocalField.GLTwo

noncomputable section

namespace ComplementaryLemmas.GLTwo

section Group

variable {F : Type*} [Field F]

/-- The lower unipotent matrix with entry `x`. -/
def lowerMk (x : F) : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 0; x, 1] (by simp)

/-- The entries of the lower unipotent matrix. -/
theorem coe_lowerMk (x : F) : (lowerMk x : Matrix (Fin 2) (Fin 2) F) = !![1, 0; x, 1] := rfl

/-- The entries of `(a x; 0 1)`. -/
theorem coe_mirabolicMk (a : Fˣ) (x : F) :
    (mirabolicMk F a x : Matrix (Fin 2) (Fin 2) F) = !![(a : F), x; 0, 1] := rfl

/-- The entries of the Weyl element. -/
theorem coe_weylElement : (weylElement F : Matrix (Fin 2) (Fin 2) F) = !![0, 1; -1, 0] := rfl

/-- The entries of `(a₁ x; 0 a₂)`. -/
theorem coe_borelMk (a₁ a₂ : Fˣ) (x : F) :
    (borelMk F a₁ a₂ x : Matrix (Fin 2) (Fin 2) F) = !![(a₁ : F), x; 0, (a₂ : F)] := rfl

/-- `w n(x) = (-x⁻¹ 1; 0 -x) (1 0; x⁻¹ 1)` for `x ≠ 0`. -/
theorem weyl_mul_unipotent (x : Fˣ) :
    weylElement F * mirabolicMk F 1 (x : F) = borelMk F (-x⁻¹) (-x) 1 * lowerMk (x : F)⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_lowerMk, coe_mirabolicMk, coe_weylElement, coe_borelMk, Matrix.mul_apply]

/-- `n(x) n(y) = n(x + y)`. -/
theorem unipotent_mul (x y : F) :
    mirabolicMk F 1 x * mirabolicMk F 1 y = mirabolicMk F 1 (x + y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_mirabolicMk, Matrix.mul_apply, add_comm]

/-- `n(0) = 1`. -/
theorem unipotent_zero : mirabolicMk F 1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_mirabolicMk]

/-- The lower unipotent matrices multiply by adding their entries. -/
theorem lower_mul (x y : F) : lowerMk x * lowerMk y = lowerMk (x + y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_lowerMk, Matrix.mul_apply]

/-- The lower unipotent matrix with entry `0` is the identity. -/
theorem lower_zero : lowerMk (0 : F) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_lowerMk]

/-- `(1 x; 0 1) = n(x)`. -/
theorem borelMk_one_one (x : F) : borelMk F 1 1 x = mirabolicMk F 1 x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_mirabolicMk, coe_borelMk]

/-- `(a₁ x; 0 a₂) = diag(a₁, a₂) n(a₁⁻¹ x)`. -/
theorem borelMk_eq_mul (a₁ a₂ : Fˣ) (x : F) :
    borelMk F a₁ a₂ x = borelMk F a₁ a₂ 0 * mirabolicMk F 1 ((a₁ : F)⁻¹ * x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_mirabolicMk, coe_borelMk, Matrix.mul_apply]

/-- `w n(x) diag(a₁, a₂) = diag(a₂, a₁) w n(a₁⁻¹ a₂ x)`. -/
theorem cell_mul_torus (a₁ a₂ : Fˣ) (x : F) :
    weylElement F * mirabolicMk F 1 x * borelMk F a₁ a₂ 0 =
      borelMk F a₂ a₁ 0 * (weylElement F * mirabolicMk F 1 ((a₁ : F)⁻¹ * a₂ * x)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_mirabolicMk, coe_weylElement, coe_borelMk, Matrix.mul_apply]
  field_simp

/-- `w n(x) w = (-x⁻¹ 1; 0 -x) w n(-x⁻¹)` for `x ≠ 0`. -/
theorem cell_mul_weyl (x : Fˣ) :
    weylElement F * mirabolicMk F 1 (x : F) * weylElement F =
      borelMk F (-x⁻¹) (-x) 1 * (weylElement F * mirabolicMk F 1 (-(x : F)⁻¹)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_mirabolicMk, coe_weylElement, coe_borelMk, Matrix.mul_apply]

/-- `w² = -1`. -/
theorem weyl_mul_weyl : weylElement F * weylElement F = borelMk F (-1) (-1) 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_weylElement, coe_borelMk, Matrix.mul_apply]

/-- The torus elements commute. -/
theorem torus_mul (a₁ a₂ b₁ b₂ : Fˣ) :
    borelMk F a₁ a₂ 0 * borelMk F b₁ b₂ 0 = borelMk F (a₁ * b₁) (a₂ * b₂) 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_borelMk, Matrix.mul_apply]

/-- `diag(a₁, a₂) w = w diag(a₂, a₁)`. -/
theorem torus_mul_weyl (a₁ a₂ : Fˣ) :
    borelMk F a₁ a₂ 0 * weylElement F = weylElement F * borelMk F a₂ a₁ 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_weylElement, coe_borelMk, Matrix.mul_apply]

/-- The Bruhat decomposition: an element of `GL(2)` is upper triangular or lies in the big cell. -/
theorem exists_eq_borelMk_or (g : GL (Fin 2) F) :
    (∃ a₁ a₂ x, g = borelMk F a₁ a₂ x) ∨
      ∃ a₁ a₂ y x, g = borelMk F a₁ a₂ y * (weylElement F * mirabolicMk F 1 x) := by
  set m : Matrix (Fin 2) (Fin 2) F := (g : Matrix (Fin 2) (Fin 2) F) with hm
  have hdet : m 0 0 * m 1 1 - m 0 1 * m 1 0 ≠ 0 := by
    have := (GeneralLinearGroup.det g).ne_zero
    rwa [GeneralLinearGroup.val_det_apply, det_fin_two] at this
  by_cases hc : m 1 0 = 0
  · left
    rw [hc, mul_zero, sub_zero] at hdet
    refine ⟨Units.mk0 (m 0 0) (left_ne_zero_of_mul hdet), Units.mk0 (m 1 1)
      (right_ne_zero_of_mul hdet), m 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coe_borelMk, ← hm, hc]
  · right
    refine ⟨Units.mk0 (-(m 0 0 * m 1 1 - m 0 1 * m 1 0) / m 1 0) (div_ne_zero (neg_ne_zero.2 hdet)
      hc), Units.mk0 (-m 1 0) (neg_ne_zero.2 hc), -m 0 0, m 1 1 / m 1 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coe_mirabolicMk, coe_weylElement, coe_borelMk, Matrix.mul_apply, ← hm]
    · field_simp
      ring
    · field_simp

end Group

end ComplementaryLemmas.GLTwo
