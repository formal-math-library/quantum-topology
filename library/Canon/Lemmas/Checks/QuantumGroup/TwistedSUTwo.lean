import Canon.QuantumGroup.SUq.Algebra

/-!
# The comultiplication of `SU_q(2)` in terms of the defining matrix

A `*`-homomorphism `Δ` has Woronowicz's values on the two generators exactly when the defining
matrix `U` is a corepresentation for it, `Δ U_ij = ∑ k, U_ik ⊗ U_kj`.
-/

open CompactMatrixQuantumGroup CStarMinTensor

namespace Checks.TwistedSUTwo

/-- The values on the generators say that the defining matrix is a corepresentation. -/
theorem hasComulFormulas_iff {q : ℝ}
    {Δ : SUqAlgebra q →⋆ₐ[ℂ] CStarMinTensor (SUqAlgebra q) (SUqAlgebra q)} :
    SUqAlgebra.HasComulFormulas q Δ ↔
      ∀ i j, Δ (SUqAlgebra.fund q i j) =
        ∑ k, tmul (SUqAlgebra.fund q i k) (SUqAlgebra.fund q k j) := by
  have h01 : SUqAlgebra.fund q 0 1 = -((q : ℂ) • star (SUqAlgebra.fund q 1 0)) := rfl
  have h11 : SUqAlgebra.fund q 1 1 = star (SUqAlgebra.fund q 0 0) := rfl
  constructor
  · rintro ⟨hα, hγ⟩
    simp only [Fin.forall_fin_two, Fin.sum_univ_two, h01, h11, map_neg, map_smul, map_star, hα, hγ,
      star_add, star_sub, star_smul, star_tmul, star_star, neg_tmul, tmul_neg, smul_tmul,
      tmul_smul, Complex.star_def, Complex.conj_ofReal, smul_add, true_and]
    exact ⟨⟨sub_eq_add_neg _ _, by abel⟩, by abel⟩
  · intro h
    refine ⟨(h 0 0).trans ?_, (h 1 0).trans ?_⟩
    · rw [Fin.sum_univ_two, h01, neg_tmul, smul_tmul, sub_eq_add_neg]
    · rw [Fin.sum_univ_two, h11]

end Checks.TwistedSUTwo
