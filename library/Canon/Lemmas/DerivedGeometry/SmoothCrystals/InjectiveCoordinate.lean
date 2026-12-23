import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.RestrictedFiltration
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.ConstantCovectors

/-!
# Modules whose covectors vanish on a coordinate field

If all covectors of a module over the differential operators vanish on a coordinate field, then the
functions with derivative one along this field are injective on the module.

## Main result

* `DerivedGeometry.CoordinateSystem.eq_zero_of_mulOperator_smul_eq_zero`
-/

noncomputable section

universe u

open CategoryTheory TensorProduct
open scoped ModuleCat

namespace DerivedGeometry.CoordinateSystem

attribute [local instance] TensorProduct.Algebra.module

variable {k R K : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [CommRing K]
  [Algebra k K] {n : ℕ} {c : CoordinateSystem k R (Fin n)}
  {M : ModuleCat.{u} (differentialOperators k R)} {α : K →ₐ[k] End M}

/-- **A function with derivative one** along a coordinate field is injective on a module whose
covectors vanish on this field. -/
theorem eq_zero_of_mulOperator_smul_eq_zero {j : Fin n}
    (h : ∀ (L : Type u) [Field L] (q : K ⊗[k] R →+* L) (η : Fin n → L),
      c.IsCharacteristic α q η → η j = 0) {u : R} (hu : c.deriv j u = 1) {x : M}
    (hx : mulOperator (k := k) u • x = 0) : x = 0 := by
  let _ := ModuleCat.actionModule α
  have := ModuleCat.isScalarTower_actionModule α
  have := ModuleCat.smulCommClass_actionModule α
  let _ : Algebra ℚ (K ⊗[k] R) := ((algebraMap k (K ⊗[k] R)).comp (algebraMap ℚ k)).toAlgebra
  let Φ := c.differentialFrame.withCoefficients c.differentialFrame_coeff_algebraMap K
  exact DifferentialFrame.eq_zero_of_coeff_smul (Φ := Φ) (i := j) (u := 1 ⊗ₜ u)
    (fun P hP => DifferentialFrame.X_mem_of_isCharacteristic (fun L _ q η => h L q η) hP)
    ((DifferentialFrame.derRight_tmul _ _ _ _).trans (congrArg (1 ⊗ₜ ·) hu))
    ((TensorProduct.Algebra.smul_def (R := k) (1 : K) (mulOperator (k := k) u) x).trans
      ((one_smul K _).trans hx))

end DerivedGeometry.CoordinateSystem

end
