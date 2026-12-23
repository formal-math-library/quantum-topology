/-
The global crystal basis of the integral form is Kashiwara's lower global basis.
-/
import Canon.Crystal.IntegralGlobalBasis
import Canon.Lemmas.Crystal.Global.Integrality
import Canon.Lemmas.Crystal.Global.Step
import Canon.Lemmas.Crystal.Loop.Output

/-!
# The global crystal basis of `A_f` and the lower global basis

The set `QuantumGroup.LusztigAlgebraB.integralGlobalBasis C` asks its members to lie in the
integral form `A_f` over `ℤ[q, q⁻¹]`, the lower global basis
`QuantumGroup.LusztigAlgebraB.globalBasis C` in the form over `ℚ[q, q⁻¹]`.  The two sets are
equal, since every member of the lower global basis lies in `A_f`.

## Main results

* `QuantumGroup.LusztigAlgebraB.integralGlobalBasis_eq_globalBasis`: the two sets are equal.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- The global crystal basis of the integral form `A_f` is Kashiwara's lower global basis of the
negative part: a member of the lower global basis, taken in the form over `ℚ[q, q⁻¹]`, lies in
the form over `ℤ[q, q⁻¹]`. -/
theorem integralGlobalBasis_eq_globalBasis : integralGlobalBasis C = globalBasis C := by
  ext G
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨mem_rationalForm_of_mem_integralForm C h1, h2, h3, h4⟩
  · intro h
    exact ⟨mem_integralForm_of_mem_globalBasis (IntegrableModule.RootForm.loopOutput C)
      (globalInv C) h, h.2.1, h.2.2.1, h.2.2.2⟩

end LusztigAlgebraB

end QuantumGroup
