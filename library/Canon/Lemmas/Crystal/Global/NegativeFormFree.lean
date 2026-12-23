/-
Lusztig's integral form of the algebra `f` is free, with the global basis.
-/
import Canon.Lemmas.Crystal.Global.Final
import Canon.Lemmas.Crystal.Global.Integrality
import Canon.Lemmas.Crystal.Global.RationalStrings
import Canon.Lemmas.Crystal.Global.Step
import Canon.Lemmas.Crystal.Loop.Output
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Freeness of the integral form of `f`

Lusztig's integral form `A_f` of the algebra `f` of a Cartan datum, over `A = ℤ[q, q⁻¹]`, is a
free `A`-module: Kashiwara's lower global basis of `f`, a basis of `f` over `ℚ(q)`, spans `A_f`
over `A`.

## Main results

* `QuantumGroup.LusztigAlgebraB.linearIndependent_ratFunc_globalBasis`,
  `QuantumGroup.LusztigAlgebraB.span_ratFunc_globalBasis`: the global basis is a basis of `f`
  over `ℚ(q)`.
* `QuantumGroup.LusztigAlgebraB.span_int_globalBasis_eq`: it spans `A_f` over `ℤ[q, q⁻¹]`.
* `QuantumGroup.LusztigAlgebraB.exists_basis_integralForm`: a basis of `A_f` over `ℤ[q, q⁻¹]`
  formed by the global basis.
* `QuantumGroup.LusztigAlgebraB.free_integralForm`: `A_f` is free over `ℤ[q, q⁻¹]`.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- The lower global basis of `f` is linearly independent over `ℚ(q)`. -/
theorem linearIndependent_ratFunc_globalBasis :
    LinearIndependent (RatFunc ℚ) (fun G : globalBasis C => (G : LusztigAlgebraB C)) :=
  (global_basis_of_globalInv (IntegrableModule.RootForm.loopOutput C)
    (toSubmodule_rationalForm_le_iSup C) (globalInv C)).2.2.2.2.1

/-- The lower global basis of `f` spans `f` over `ℚ(q)`. -/
theorem span_ratFunc_globalBasis : Submodule.span (RatFunc ℚ) (globalBasis C) = ⊤ :=
  (global_basis_of_globalInv (IntegrableModule.RootForm.loopOutput C)
    (toSubmodule_rationalForm_le_iSup C) (globalInv C)).2.2.2.2.2

/-- The lower global basis of `f` spans Lusztig's integral form over `ℤ[q, q⁻¹]`. -/
theorem span_int_globalBasis_eq :
    Submodule.span (laurentSubalgebra ℤ ℚ) (globalBasis C) =
      Subalgebra.toSubmodule (integralForm C) :=
  span_int_globalBasis (IntegrableModule.RootForm.loopOutput C) (globalInv C)

/-- The lower global basis of `f` is linearly independent over `ℤ[q, q⁻¹]`. -/
theorem linearIndependent_int_globalBasis :
    LinearIndependent (laurentSubalgebra ℤ ℚ) (fun G : globalBasis C => (G : LusztigAlgebraB C)) :=
  (linearIndependent_ratFunc_globalBasis C).restrict_scalars' (laurentSubalgebra ℤ ℚ)

/-- Lusztig's integral form of `f` has a basis over `ℤ[q, q⁻¹]` formed by the lower global
basis. -/
theorem exists_basis_integralForm :
    ∃ B : Module.Basis (globalBasis C) (laurentSubalgebra ℤ ℚ) (integralForm C),
      ∀ G, (B G : LusztigAlgebraB C) = G := by
  have hspan : Submodule.span (laurentSubalgebra ℤ ℚ)
      (Set.range fun G : globalBasis C => (G : LusztigAlgebraB C)) =
        Subalgebra.toSubmodule (integralForm C) := by
    rw [Subtype.range_coe]
    exact span_int_globalBasis_eq C
  refine ⟨(Module.Basis.span (linearIndependent_int_globalBasis C)).map
    (LinearEquiv.ofEq _ _ hspan), fun G => ?_⟩
  rw [Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.coe_span_apply]

/-- Lusztig's integral form of `f` is a free module over `ℤ[q, q⁻¹]`. -/
theorem free_integralForm : Module.Free (laurentSubalgebra ℤ ℚ) (integralForm C) := by
  obtain ⟨B, -⟩ := exists_basis_integralForm C
  exact Module.Free.of_basis B

end LusztigAlgebraB

end QuantumGroup
