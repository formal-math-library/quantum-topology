/-
The unit object as a Frobenius algebra with rescaled structure maps.
-/
import Canon.CategoryTheory.Monoidal.Frobenius
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Tactic.Ring

/-!
# Rescalings of the trivial Frobenius algebra

For invertible scalars `a`, `b` the unit object with `η = a`, `μ = a⁻¹`, `Δ = b`, `ε = b⁻¹` is a
Frobenius algebra; its window `μ ∘ Δ` is `b / a`.

## Main definitions

* `DefectTQFT.FRS.scaledUnit`: the algebra.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj

noncomputable section

namespace DefectTQFT.FRS

variable {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

variable (C) in
/-- The unit object with `η = a`, `μ = a⁻¹`, `Δ = b` and `ε = b⁻¹`. -/
abbrev scaledUnit (a b : k) (ha : a ≠ 0) (hb : b ≠ 0) : FrobeniusObj (𝟙_ C) where
  one := a • 𝟙 _
  mul := a⁻¹ • (λ_ (𝟙_ C)).hom
  one_mul := by
    simp [smul_smul, ha]
  mul_one := by
    simp [MonoidalLinear.whiskerLeft_smul, smul_smul, ha, unitors_equal]
  mul_assoc := by
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, smul_smul]
    congr 1
    monoidal
  counit := b⁻¹ • 𝟙 _
  comul := b • (λ_ (𝟙_ C)).inv
  counit_comul := by
    simp [smul_smul, hb]
  comul_counit := by
    simp [MonoidalLinear.whiskerLeft_smul, smul_smul, hb, unitors_inv_equal]
  comul_assoc := by
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, smul_smul]
    congr 1
    monoidal
  mul_comul := by
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, smul_smul]
    rw [mul_comm b a⁻¹]
    congr 1
    monoidal
  mul_comul' := by
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, smul_smul]
    rw [mul_comm b a⁻¹]
    congr 1
    monoidal

end DefectTQFT.FRS

end
