import Canon.Lemmas.FurtherTheorems.FreeOrthogonal.Equivalence
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.MonoidalEquivalence
import Canon.FurtherTheorems.FreeOrthogonal.Statements
import Canon.StandardForms.CompactQuantumGroup.MatrixCoefficients.Proofs

/-!
# The quantum groups monoidally equivalent to a free orthogonal one

A compact quantum group is monoidally equivalent to `A_o(F)` exactly when it is isomorphic to some
`A_o(F₁)` with the same ratio.
-/

open Matrix CompactMatrixQuantumGroup StandardForms.CompactQuantumGroup

universe u

namespace FurtherTheorems.CompactQuantumGroup

/-- A compact quantum group is monoidally equivalent to `A_o(F)` exactly when it is some `A_o(F₁)`
with the same ratio.

Route: the page takes both directions from its theorem on the unitary fiber functors of `A_o(F)`,
with Tannaka–Krein reconstruction; neither is used here.  For equal ratios the two fundamental
corepresentations are models of cup data with one parameter, which gives the equivalence
(`FreeOrth.isMonoidallyEquivalent_freeOrthogonal_of_neZero`), and isomorphic quantum groups are
equivalent (`IsIsomorphic.isMonoidallyEquivalent`).  Conversely an equivalence pulls the fundamental
corepresentation back to one that generates, as the matrix coefficients are dense
(`exists_hopfStarSubalgebra_matrixCoefficients_proved`), and that has an isometric vector of the
same snake parameter; by dimension counting it is a Temperley–Lieb model, which identifies the
quantum group (`exists_isIsomorphic_of_isMonoidallyEquivalent`,
`FreeOrthogonal.isIsomorphic_ofFixed`). -/
theorem isMonoidallyEquivalent_freeOrthogonal_iff_proved {n : ℕ} (hn : 0 < n) (F : GL (Fin n) ℂ)
    (c : ℝ) (hF : IsAdmissibleParameter F c) {A : Type u} [CStarAlgebra A]
    (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A) (hΔ : IsCompactQuantumGroup Δ) :
    IsMonoidallyEquivalent Δ (freeOrthogonal F).comul ↔
      ∃ (n₁ : ℕ) (F₁ : GL (Fin n₁) ℂ) (c₁ : ℝ), IsAdmissibleParameter F₁ c₁ ∧
        (c : ℂ) / ((F : Matrix (Fin n) (Fin n) ℂ).conjTranspose *
            (F : Matrix (Fin n) (Fin n) ℂ)).trace =
          (c₁ : ℂ) / ((F₁ : Matrix (Fin n₁) (Fin n₁) ℂ).conjTranspose *
            (F₁ : Matrix (Fin n₁) (Fin n₁) ℂ)).trace ∧
        IsIsomorphic Δ (freeOrthogonal F₁).comul := by
  have : NeZero n := ⟨hn.ne'⟩
  have htr : ∀ {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ),
      (M.conjTranspose * M).trace = ((M.conjTranspose * M).trace.re : ℂ) := fun M => by
    rw [FreeOrth.trace_conjTranspose_mul_self, Complex.ofReal_re]
  constructor
  · intro h
    have := hΔ.nontrivial
    obtain ⟨S, hS, hd, -⟩ := exists_hopfStarSubalgebra_matrixCoefficients_proved hΔ
    obtain ⟨k, F₁, c₁, hF₁, hr, hiso⟩ :=
      exists_isIsomorphic_of_isMonoidallyEquivalent hΔ (hS ▸ hd) F hF h
    refine ⟨k, F₁, c₁, hF₁, ?_, hiso⟩
    rw [htr (F : Matrix (Fin n) (Fin n) ℂ), htr (F₁ : Matrix (Fin k) (Fin k) ℂ)]
    exact_mod_cast hr.symm
  · rintro ⟨k, F₁, c₁, hF₁, hr, hiso⟩
    rw [htr (F : Matrix (Fin n) (Fin n) ℂ), htr (F₁ : Matrix (Fin k) (Fin k) ℂ)] at hr
    have hr' : c / ((F : Matrix (Fin n) (Fin n) ℂ).conjTranspose *
            (F : Matrix (Fin n) (Fin n) ℂ)).trace.re =
          c₁ / ((F₁ : Matrix (Fin k) (Fin k) ℂ).conjTranspose *
            (F₁ : Matrix (Fin k) (Fin k) ℂ)).trace.re := by exact_mod_cast hr
    have hk : NeZero k := ⟨by
      rintro rfl
      have hc := FreeOrth.ne_zero_of_mul_conj ((Matrix.isUnit_iff_isUnit_det _).1 F.isUnit) hF
      have hT := (mul_pos (Nat.cast_pos.2 hn) (abs_pos.2 hc)).trans_le
        (FreeOrth.card_mul_abs_le_trace hF)
      simp [Matrix.trace_eq_zero_of_isEmpty, hc] at hr'
      exact hT.ne' hr'⟩
    exact hiso.isMonoidallyEquivalent.trans
      (.of_matrix (FreeOrth.isMonoidallyEquivalent_freeOrthogonal_of_neZero hF₁ hF
        (by rw [← inv_div, ← hr', inv_div])))

end FurtherTheorems.CompactQuantumGroup
