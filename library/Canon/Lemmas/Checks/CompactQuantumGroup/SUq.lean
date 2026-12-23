import Canon.QuantumGroup.SUq.Algebra
import Canon.QuantumGroup.Woronowicz
import Canon.StandardForms.CompactQuantumGroup

/-!
# The quantum group `SU_q(2)` as the universal one with its matrix

In the paper of Bichon, De Rijdt and Vaes `SU_q(2)` has generators `α`, `γ` and one relation: the
matrix `U = !![α, -q γ*; γ, α*]` is a unitary corepresentation.

* `Checks.CompactQuantumGroup.existsUnique_hom_comul`: `CompactMatrixQuantumGroup.SUqAlgebra.fund`
  is the universal such matrix, also among C*-algebras with a comultiplication.
-/

noncomputable section

open CStarMinTensor CompactMatrixQuantumGroup StandardForms.CompactQuantumGroup

namespace Checks.CompactQuantumGroup

/-- Two elements of a C*-algebra with a comultiplication whose matrix is a unitary corepresentation
are the images of `α` and `γ` under exactly one `*`-homomorphism, and it respects the
comultiplications. -/
theorem existsUnique_hom_comul {q : ℝ}
    {Δ : SUqAlgebra q →⋆ₐ[ℂ] CStarMinTensor (SUqAlgebra q) (SUqAlgebra q)}
    (hΔ : SUqAlgebra.HasComulFormulas q Δ) {B : Type} [CStarAlgebra B]
    (Γ : B →⋆ₐ[ℂ] CStarMinTensor B B) (a c : B)
    (h : IsUnitaryCorepMatrix Γ !![a, -((q : ℂ) • star c); c, star a]) :
    (∃! φ : SUqAlgebra q →⋆ₐ[ℂ] B, φ (SUqAlgebra.fund q 0 0) = a ∧ φ (SUqAlgebra.fund q 1 0) = c) ∧
      ∀ φ : SUqAlgebra q →⋆ₐ[ℂ] B, φ (SUqAlgebra.fund q 0 0) = a → φ (SUqAlgebra.fund q 1 0) = c →
        ∀ x, Γ (φ x) = mapRight B φ (mapLeft φ _ (Δ x)) := by
  have h' := (SUq.eval_relations_iff q ![a, c]).2 h.mem_unitary
  have hext {C : Type} [CStarAlgebra C] {φ ψ : SUqAlgebra q →⋆ₐ[ℂ] C}
      (h₀ : φ (SUqAlgebra.fund q 0 0) = ψ (SUqAlgebra.fund q 0 0))
      (h₁ : φ (SUqAlgebra.fund q 1 0) = ψ (SUqAlgebra.fund q 1 0)) : φ = ψ :=
    UniversalCStarAlgebra.hom_ext _ (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)
  refine ⟨⟨UniversalCStarAlgebra.lift _ _ h', ⟨UniversalCStarAlgebra.lift_gen _ _ h' 0,
    UniversalCStarAlgebra.lift_gen _ _ h' 1⟩, fun φ hφ ↦ hext ?_ ?_⟩, fun φ hα hγ x ↦ ?_⟩
  · exact hφ.1.trans (UniversalCStarAlgebra.lift_gen _ _ h' 0).symm
  · exact hφ.2.trans (UniversalCStarAlgebra.lift_gen _ _ h' 1).symm
  · have hφ : Γ.comp φ = (mapRight B φ).comp ((mapLeft φ _).comp Δ) := by
      refine hext ?_ ?_
      · have h0 : Γ a = tmul a a + tmul (-((q : ℂ) • star c)) c := by
          simpa using h.comul_apply 0 0
        simp only [StarAlgHom.comp_apply, hΔ.1, hα, hγ, h0, map_add, map_neg, map_smul,
          mapLeft_tmul, mapRight_tmul, map_star, neg_tmul, smul_tmul, sub_eq_add_neg]
      · have h1 : Γ c = tmul c a + tmul (star a) c := by
          simpa using h.comul_apply 1 0
        simp only [StarAlgHom.comp_apply, hΔ.2, hα, hγ, h1, map_add, mapLeft_tmul, mapRight_tmul,
          map_star]
    exact DFunLike.congr_fun hφ x

end Checks.CompactQuantumGroup

end
