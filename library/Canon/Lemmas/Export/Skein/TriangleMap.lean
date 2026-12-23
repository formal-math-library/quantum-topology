import Canon.Lemmas.QuantumTrace.TriangleStateDegree
import Canon.Lemmas.QuantumTrace.TriangleTraceExists

/-!
# The trace of the ideal triangle on the stated skein algebra itself

The triangle trace of the presented algebra is a map on the opposite of the stated skein algebra
at `ω⁻¹`. Read from the algebra into the opposite of the Chekhov–Fock algebra at `ω`, it has the
corner values and sends every stated tangle to a multiple of one Weyl ordered monomial.
-/

open MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace Export

open Skein

variable {R : Type*} [CommRing R] {D : Type*} [TopologicalSpace D] [T2Space D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) D} {τ : Surface.IdealTriangulation D Unit (Fin 3)}

/-- The trace of a smooth ideal triangle: an algebra map from the stated skein algebra at `w⁻¹`
to the opposite of the Chekhov–Fock algebra at `w`, with values in the balanced part, with the
corner values and with a monomial as the value of every stated tangle. -/
theorem exists_triangleMap_op (w : Rˣ) (hτ : τ.IsSmooth (𝓡∂ 2) o) :
    ∃ g : StatedSkein o R w⁻¹ →ₐ[R] (ChekhovFock R w τ.side)ᵐᵒᵖ,
      (∀ x, (g x).unop ∈ ChekhovFock.balanced w τ.side) ∧
      (∀ (k : Fin 3) (ε ε' : ℤˣ) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
        K.IsVerticalArc p₁ p₂ ε ε' → p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) →
        p₂.1 ∈ τ.edgeSet (τ.side () k) →
        (g (StatedSkein.mk o R w⁻¹ K)).unop =
          IsQuantumTrace.cornerValue w τ.side () k ε ε') ∧
      ∀ K : StatedSurfaceTangle (𝓡∂ 2) D, ∃ c : R, (g (StatedSkein.mk o R w⁻¹ K)).unop =
        c • ChekhovFock.monomial w τ.side fun e => K.stateSum (τ.edgeSet e) := by
  have hinj := Surface.IdealTriangulation.side_unit_injective τ
  obtain ⟨φ, hφ⟩ := StatedSkein.exists_algEquiv_triangleAlgebra o τ hτ () hinj R w⁻¹
  let T : (StatedSkein o R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced (R := R) w τ.side) :=
    (TriangleAlgebra.cornerHom w τ.side () hinj).comp (AlgEquiv.op φ.symm).toAlgHom
  let g : StatedSkein o R w⁻¹ →ₐ[R] (ChekhovFock R w τ.side)ᵐᵒᵖ :=
    AlgHom.unop ((AlgEquiv.opOp R (ChekhovFock R w τ.side)).toAlgHom.comp
      ((ChekhovFock.balanced (R := R) w τ.side).val.comp T))
  have hg : ∀ x, (g x).unop = (T (op x) : ChekhovFock R w τ.side) := fun _ => rfl
  refine ⟨g, fun x => hg x ▸ (T (op x)).2,
    fun k ε ε' K p₁ p₂ hK h₁ h₂ => ?_, fun K => ?_⟩
  · rw [hg]
    exact coe_cornerHom_op_symm_mk w φ (hφ k ε ε' K p₁ p₂ hK h₁ h₂)
  · rw [hg]
    exact StatedSkein.exists_cornerHom_op_symm_mk_of_isVerticalArc w hinj φ hφ
      (fun k ε ε' => exists_isVerticalArc_mem_edgeSet hτ k ε ε') K

end Export

end
