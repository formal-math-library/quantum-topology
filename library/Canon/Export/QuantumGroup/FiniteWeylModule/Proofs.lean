/-
Weyl modules of quantum groups of finite type are finite-dimensional: proof.
-/
import Canon.Export.QuantumGroup.FiniteWeylModule.Statements
import Canon.Lemmas.Export.QuantumGroup.WeylFinite

/-!
# Weyl modules of finite-type quantum groups are finite-dimensional: proof

The lattice of a Weyl module is finitely generated over `ℤ[q, q⁻¹]`, hence so is its base change.
-/

namespace Export

open QuantumGroup

/-- Weyl modules of dominant highest weight are finite-dimensional in finite type.

Route: finiteness of the lattice `U_A v_x`, `Tilting.WeylModule.IntegralForm.finite`, through the
canonical basis, and base change, `Export.finite_weylModule`. The theorem
`finiteDimensional_weylModule` spans the lattice by monomials in characteristic zero; here the
library's finiteness of the integral form covers every field. -/
theorem finiteDimensional_weylModule_proved {I : Type*} [Fintype I] (C : CartanDatum I)
    (hC : C.IsFiniteType) (k : Type*) [Field k] (ζ : kˣ) (x : I → ℤ) (hx : C.IsDominant x) :
    FiniteDimensional k (Tilting.WeylModule C k ζ x) :=
  finite_weylModule hC k ζ hx

end Export
