import Canon.Lemmas.Lie.TensorPower

/-!
# The first-order term of a twisted series

A twist of a formal series `Φ` is a product `P₁ · P₂ · Φ · P₃⁻¹ · P₄⁻¹`, or, in the opposite
convention, `P₁⁻¹ · P₂⁻¹ · Φ · P₃ · P₄`, in which all the series have constant term `1`.  This
file computes the coefficient of degree one of such products, and the first two coefficients of
the image of a series `1 + ℏ a` under a homomorphism of the coefficients.
-/

namespace PowerSeries

variable {A B : Type*} [Ring A] [Ring B]

/-- The inverse of a series with constant coefficient `1` has constant coefficient `1`, and its
coefficient of degree one is the opposite of that of the series. -/
theorem coeff_inverse_of_constantCoeff_eq_one {P : PowerSeries A} (hP : constantCoeff P = 1) :
    constantCoeff (Ring.inverse P) = 1 ∧ coeff 1 (Ring.inverse P) = -coeff 1 P := by
  have hu : IsUnit P := by
    rw [isUnit_iff_constantCoeff, hP]
    exact isUnit_one
  obtain ⟨u, rfl⟩ := hu
  rw [Ring.inverse_unit]
  exact ⟨constantCoeff_inv_of_constantCoeff_eq_one u hP, coeff_one_inv_of_constantCoeff_eq_one u hP⟩

/-- The first-order term of `P₁ · P₂ · Φ · P₃⁻¹ · P₄⁻¹` for series with constant term `1`. -/
theorem coeff_one_mul_mul_mul_inverse_mul_inverse {P₁ P₂ Φ P₃ P₄ : PowerSeries A}
    (h₁ : constantCoeff P₁ = 1) (h₂ : constantCoeff P₂ = 1) (hΦ : constantCoeff Φ = 1)
    (h₃ : constantCoeff P₃ = 1) (h₄ : constantCoeff P₄ = 1) :
    coeff 1 (P₁ * P₂ * Φ * Ring.inverse P₃ * Ring.inverse P₄) =
      coeff 1 P₁ + coeff 1 P₂ + coeff 1 Φ - coeff 1 P₃ - coeff 1 P₄ := by
  obtain ⟨h₃', h₃''⟩ := coeff_inverse_of_constantCoeff_eq_one h₃
  obtain ⟨h₄', h₄''⟩ := coeff_inverse_of_constantCoeff_eq_one h₄
  have h₁₂ : constantCoeff (P₁ * P₂) = 1 := by rw [map_mul, h₁, h₂, mul_one]
  have h₁₂Φ : constantCoeff (P₁ * P₂ * Φ) = 1 := by rw [map_mul, h₁₂, hΦ, mul_one]
  have h₁₂Φ₃ : constantCoeff (P₁ * P₂ * Φ * Ring.inverse P₃) = 1 := by
    rw [map_mul, h₁₂Φ, h₃', mul_one]
  rw [coeff_one_mul_of_constantCoeff_eq_one h₁₂Φ₃ h₄',
    coeff_one_mul_of_constantCoeff_eq_one h₁₂Φ h₃', coeff_one_mul_of_constantCoeff_eq_one h₁₂ hΦ,
    coeff_one_mul_of_constantCoeff_eq_one h₁ h₂, h₃'', h₄'']
  abel

/-- The first-order term of `P₁⁻¹ · P₂⁻¹ · Φ · P₃ · P₄` for series with constant term `1`. -/
theorem coeff_one_inverse_mul_inverse_mul_mul_mul {P₁ P₂ Φ P₃ P₄ : PowerSeries A}
    (h₁ : constantCoeff P₁ = 1) (h₂ : constantCoeff P₂ = 1) (hΦ : constantCoeff Φ = 1)
    (h₃ : constantCoeff P₃ = 1) (h₄ : constantCoeff P₄ = 1) :
    coeff 1 (Ring.inverse P₁ * Ring.inverse P₂ * Φ * P₃ * P₄) =
      -coeff 1 P₁ - coeff 1 P₂ + coeff 1 Φ + coeff 1 P₃ + coeff 1 P₄ := by
  obtain ⟨h₁', h₁''⟩ := coeff_inverse_of_constantCoeff_eq_one h₁
  obtain ⟨h₂', h₂''⟩ := coeff_inverse_of_constantCoeff_eq_one h₂
  have h₁₂ : constantCoeff (Ring.inverse P₁ * Ring.inverse P₂) = 1 := by
    rw [map_mul, h₁', h₂', mul_one]
  have h₁₂Φ : constantCoeff (Ring.inverse P₁ * Ring.inverse P₂ * Φ) = 1 := by
    rw [map_mul, h₁₂, hΦ, mul_one]
  have h₁₂Φ₃ : constantCoeff (Ring.inverse P₁ * Ring.inverse P₂ * Φ * P₃) = 1 := by
    rw [map_mul, h₁₂Φ, h₃, mul_one]
  rw [coeff_one_mul_of_constantCoeff_eq_one h₁₂Φ₃ h₄,
    coeff_one_mul_of_constantCoeff_eq_one h₁₂Φ h₃, coeff_one_mul_of_constantCoeff_eq_one h₁₂ hΦ,
    coeff_one_mul_of_constantCoeff_eq_one h₁' h₂', h₁'', h₂'']
  abel

/-- A homomorphism of the coefficients keeps the constant coefficient `1`. -/
theorem constantCoeff_map_eq_one (f : A →+* B) {P : PowerSeries A} (hP : constantCoeff P = 1) :
    constantCoeff (map f P) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hP,
    map_one]

/-- The series `1 + ℏ a` has constant coefficient `1`. -/
theorem constantCoeff_one_add_X_mul_C (a : A) : constantCoeff (1 + X * C a) = 1 := by
  simp

/-- The coefficient of degree one of the series `1 + ℏ a` is `a`. -/
theorem coeff_one_one_add_X_mul_C (a : A) : coeff 1 (1 + X * C a) = a := by
  rw [map_add, coeff_one, if_neg one_ne_zero, zero_add, coeff_succ_X_mul, coeff_zero_C]

end PowerSeries
