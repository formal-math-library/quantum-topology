import Canon.DerivedGeometry.DG.PolynomialForms
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# The range of degrees of forms on a simplex

There are no forms on the simplex of dimension `m` of exterior degree above `m`.

* `DerivedGeometry.PolynomialForm.form_eq_bot`: no forms above the dimension.
-/

universe u

namespace DerivedGeometry.PolynomialForm

variable {k : Type u} [CommRing k] {m : ℕ}

/-- There are no forms of exterior degree above the dimension. -/
theorem form_eq_bot {i : ℕ} (h : m < i) : form k m i = ⊥ := by
  have h₀ : ExteriorAlgebra.ιMulti (MvPolynomial (Fin m) k)
      (M := Fin m → MvPolynomial (Fin m) k) i = 0 :=
    (Pi.basisFun (MvPolynomial (Fin m) k) (Fin m)).ext_alternating fun v hv => by
      have := Fintype.card_le_of_injective v hv
      simp only [Fintype.card_fin] at this
      omega
  rw [form, ← ExteriorAlgebra.ιMulti_span_fixedDegree, h₀]
  simp

end DerivedGeometry.PolynomialForm
