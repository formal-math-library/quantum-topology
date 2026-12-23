/-
Lusztig's integral form of an integrable highest weight module is free, with the canonical basis.
-/
import Canon.Lemmas.Crystal.Global.Comparison
import Canon.Lemmas.Crystal.Global.Final
import Canon.Lemmas.Crystal.Global.Integrality
import Canon.Lemmas.Crystal.Global.ModuleCanonical
import Canon.Lemmas.Crystal.Global.Step
import Canon.Lemmas.Crystal.Loop.Output
import Canon.Lemmas.QuantumGroup.IntegrableRep
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Freeness of the integral form of `V(λ)`

Lusztig's form `V_A(λ) = U_A⁻ • v_λ` of the integrable highest weight module `V(λ)`, over
`A = ℤ[q, q⁻¹]`, is a free `A`-module: the nonzero vectors `b • v_λ`, with `b` in the canonical
basis of the negative part, form a basis of it.  This is read off from the theorem on the
canonical basis of `V(λ)`, `QuantumGroup.IntegrableModule.RootForm.canonical_basis_of`, whose hypotheses
are supplied by Kashiwara's theorem on global bases.

## Main results

* `QuantumGroup.IntegrableModule.RootForm.exists_basis_integralForm`: a basis of `V_A(λ)` over `A` formed
  by the nonzero vectors `b • v_λ`, `b` in the canonical basis.
* `QuantumGroup.IntegrableModule.RootForm.free_integralForm`: `V_A(λ)` is free over `A`.
* `QuantumGroup.IntegrableModule.RootForm.finite_integralForm`: for a Cartan datum of finite type
  `V_A(λ)` is finitely generated over `A`: the basis is finite, its members being linearly
  independent over `ℚ(q)` in the finite-dimensional space `V(λ)`.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The nonzero vectors `b • v_λ`, with `b` in the canonical basis of the negative part, are
linearly independent over `ℤ[q, q⁻¹]` and span Lusztig's form of `V(λ)` over it. -/
theorem linearIndependent_and_span_canonicalBasis_smul_vector :
    LinearIndependent (laurentSubalgebra ℤ ℚ)
        (fun b : {b : LusztigAlgebraB C //
            b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C n ≠ 0} =>
          (b : LusztigAlgebraB C) • vector C n) ∧
      Submodule.span (laurentSubalgebra ℤ ℚ)
          (Set.range fun b : {b : LusztigAlgebraB C //
            b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C n ≠ 0} =>
          (b : LusztigAlgebraB C) • vector C n) = integralForm C n := by
  have hR7 := global_basis_existence_of_globalInv (loopOutput C)
    (LusztigAlgebraB.toSubmodule_rationalForm_le_iSup C) (LusztigAlgebraB.globalInv C)
    (globalInv C)
  have h := canonical_basis_of C n hR7.2.1 hR7.2.2.2.2.1 hR7.2.2.2.2.2.1
    (hR7.2.2.2.2.2.2 n).1 (hR7.2.2.2.2.2.2 n).2.2.2.2.1 (hR7.2.2.2.2.2.2 n).2.2.2.2.2
    (LusztigAlgebraB.canonicalBasis_eq_globalBasis (loopOutput C) (LusztigAlgebraB.globalInv C))
    (LusztigAlgebraB.span_int_globalBasis (loopOutput C) (LusztigAlgebraB.globalInv C))
  refine ⟨h.2.2.1, ?_⟩
  rw [← h.2.2.2.1]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨b, hb, h0⟩, rfl⟩
    exact ⟨b, hb, h0, rfl⟩
  · rintro ⟨b, hb, h0, rfl⟩
    exact ⟨⟨b, hb, h0⟩, rfl⟩

/-- Lusztig's form of `V(λ)` has a basis over `ℤ[q, q⁻¹]` formed by the nonzero vectors
`b • v_λ`, with `b` in the canonical basis of the negative part. -/
theorem exists_basis_integralForm :
    ∃ B : Module.Basis {b : LusztigAlgebraB C //
        b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C n ≠ 0}
      (laurentSubalgebra ℤ ℚ) (integralForm C n),
      ∀ b, (B b : IntegrableModule.RootForm C n) = (b : LusztigAlgebraB C) • vector C n := by
  obtain ⟨hli, hspan⟩ := linearIndependent_and_span_canonicalBasis_smul_vector C n
  refine ⟨(Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan), fun b => ?_⟩
  rw [Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.coe_span_apply]

/-- Lusztig's form of `V(λ)` is a free module over `ℤ[q, q⁻¹]`. -/
theorem free_integralForm : Module.Free (laurentSubalgebra ℤ ℚ) (integralForm C n) := by
  obtain ⟨B, -⟩ := exists_basis_integralForm C n
  exact Module.Free.of_basis B

/-- The nonzero vectors `b • v_λ`, with `b` in the canonical basis of the negative part, are
linearly independent over `ℚ(q)`. -/
theorem linearIndependent_ratFunc_canonicalBasis_smul_vector :
    LinearIndependent (RatFunc ℚ)
      (fun b : {b : LusztigAlgebraB C //
          b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C n ≠ 0} =>
        (b : LusztigAlgebraB C) • vector C n) := by
  have hR7 := global_basis_existence_of_globalInv (loopOutput C)
    (LusztigAlgebraB.toSubmodule_rationalForm_le_iSup C) (LusztigAlgebraB.globalInv C)
    (globalInv C)
  exact (canonical_basis_of C n hR7.2.1 hR7.2.2.2.2.1 hR7.2.2.2.2.2.1
    (hR7.2.2.2.2.2.2 n).1 (hR7.2.2.2.2.2.2 n).2.2.2.2.1 (hR7.2.2.2.2.2.2 n).2.2.2.2.2
    (LusztigAlgebraB.canonicalBasis_eq_globalBasis (loopOutput C) (LusztigAlgebraB.globalInv C))
    (LusztigAlgebraB.span_int_globalBasis (loopOutput C) (LusztigAlgebraB.globalInv C))).1

/-- For a Cartan datum of finite type, only finitely many members `b` of the canonical basis of
the negative part have `b • v_λ ≠ 0`. -/
theorem finite_canonicalBasis_smul_vector_ne_zero [Fintype I] (hC : C.IsFiniteType) :
    Finite {b : LusztigAlgebraB C //
      b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C n ≠ 0} := by
  have : FiniteDimensional (RatFunc ℚ) (IntegrableModule.RootForm C n) :=
    IntegrableModule.finiteDimensional C n hC
  exact (linearIndependent_ratFunc_canonicalBasis_smul_vector C n).finite_of_isNoetherian

/-- For a Cartan datum of finite type, Lusztig's form of `V(λ)` is a finitely generated module
over `ℤ[q, q⁻¹]`. -/
theorem finite_integralForm [Fintype I] (hC : C.IsFiniteType) :
    Module.Finite (laurentSubalgebra ℤ ℚ) (integralForm C n) := by
  obtain ⟨B, -⟩ := exists_basis_integralForm C n
  have := finite_canonicalBasis_smul_vector_ne_zero C n hC
  exact Module.Finite.of_basis B

end IntegrableModule.RootForm

end QuantumGroup
