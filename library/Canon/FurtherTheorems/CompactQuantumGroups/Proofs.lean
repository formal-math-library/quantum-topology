import Canon.Lemmas.StandardForms.CompactQuantumGroup.Haar.Invariant
import Canon.FurtherTheorems.CompactQuantumGroups.Statements
import Canon.StandardForms.CompactQuantumGroup.Decomposition.Proofs
import Canon.StandardForms.CompactQuantumGroup.Haar.Proofs
import Canon.StandardForms.CompactQuantumGroup.MatrixCoefficients.Proofs

/-!
# Woronowicz's theorems for every compact quantum group: proofs

The Haar state, the decomposition of unitary corepresentations and the Hopf `*`-algebra of
coefficients, on which the Haar state is faithful.
-/

noncomputable section

open MultiplierAlgebra CStarAlgebra CStarMinTensor QuantumHaar CompactMatrixQuantumGroup
  StandardForms.CompactQuantumGroup

universe u

namespace FurtherTheorems.CompactQuantumGroups

/-- Every state of a compact quantum group has its two slice maps and exactly one state is
invariant under the comultiplication.

Route: the source quotes the theorem from Woronowicz. It is
`StandardForms.CompactQuantumGroup.existsUnique_isHaarState_proved`: the slice maps of a state come
from its GNS vector, existence is Van Daele's argument by Cesàro means and cancellation, with no
separability, and uniqueness follows from the two invariances. -/
theorem existsUnique_haarState_proved {A : Type u} [CStarAlgebra A]
    {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} (hΔ : IsCompactQuantumGroup Δ) :
    (∀ φ : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState φ →
      ∃ L R : CStarMinTensor A A →L[ℂ] A, IsSlicePair φ L R) ∧
    ∃! h : A →ₗ[ℂ] ℂ, IsHaarState Δ h :=
  have := hΔ.nontrivial
  existsUnique_isHaarState_proved hΔ

/-- Irreducible unitary corepresentations of a compact quantum group are finite-dimensional, and
every unitary corepresentation is an orthogonal direct sum of irreducible ones.

Route: the source quotes the theorem from Woronowicz. It is
`StandardForms.CompactQuantumGroup.exists_irreducible_decomposition_proved`: averaging rank-one
operators with an invariant state gives orthogonal finite-dimensional invariant subspaces with an
irreducible matrix corepresentation on each, which is the compression of `v`; an irreducible space
is one of its summands. -/
theorem irreducible_finiteDimensional_and_decomposition_proved {A : Type u} [CStarAlgebra A]
    {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} (hΔ : Subsingleton A ∨ IsCompactQuantumGroup Δ)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : 𝓜(ℂ, compactTensor H A)) (hv : IsUnitaryCorepresentation Δ v) :
    (IsIrreducibleCorepresentation v → FiniteDimensional ℂ H) ∧
    ∃ (ι : Type u) (K : ι → Submodule ℂ H),
      Pairwise (fun i j => K i ⟂ K j) ∧ (⨆ i, K i).topologicalClosure = ⊤ ∧
      ∀ i, K i ≠ ⊥ ∧ ∃ _ : FiniteDimensional ℂ (K i),
        IsIntertwiner v v (K i).starProjection ∧
        ∃ w : 𝓜(ℂ, compactTensor (K i) A), IsCompression v (K i) w ∧
          IsUnitaryCorepresentation Δ w ∧ IsIrreducibleCorepresentation w :=
  (exists_irreducible_decomposition_proved
    (hΔ.imp_left fun hs => ⟨1, 0, one_pos, .inl hs⟩) v hv).symm

/-- A Haar state of a compact quantum group is faithful on the coefficients. -/
theorem eq_zero_of_mem_matrixCoefficients {A : Type u} [CStarAlgebra A]
    {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} (hΔ : IsCompactQuantumGroup Δ) {h : A →ₗ[ℂ] ℂ}
    (hh : IsHaarState Δ h) {a : A} (ha : a ∈ matrixCoefficients Δ) (h0 : h (star a * a) = 0) :
    a = 0 := by
  have := hΔ.nontrivial
  obtain ⟨h, rfl, hr, hl⟩ := exists_invariant_of_isHaarState hh
  obtain ⟨Γ, hΓ, hco⟩ := hΔ.exists_comulTensorId
  rw [matrixCoefficients_eq_irredSpan] at ha
  exact eq_zero_of_mem_irredSpan hh.1 hl (dense_goodSpan_of_rows_nondegenerate hh.1 hr hl
    (dense_span_rows_nondegenerate_entries hh.1 hl hΓ hco
      (dense_span_mul_comul_of_comul_mul (inl A A) hΔ.dense_left)
      (dense_span_mul_comul_of_comul_mul (inr A A) hΔ.dense_right))) ha h0

/-- The coefficients of a compact quantum group form a dense Hopf `*`-subalgebra, on which the Haar
state is faithful.

Route: the page cites Woronowicz and Maes–Van Daele and proves nothing. The subalgebra is that of
`StandardForms.CompactQuantumGroup.exists_hopfStarSubalgebra_matrixCoefficients_proved`. An element
`a` with `h (a* a) = 0` pairs to zero with everything by the Cauchy–Schwarz inequality, and by the
orthogonality relations the pairing separates the entries of the irreducible corepresentations
(`QuantumHaar.exists_dual_coeff`), so `a` is zero (`eq_zero_of_mem_matrixCoefficients`). -/
theorem coefficients_hopfStarSubalgebra_proved {A : Type u} [CStarAlgebra A]
    {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} (hΔ : IsCompactQuantumGroup Δ) :
    ∃ S : StarSubalgebra ℂ A, (S : Set A) = matrixCoefficients Δ ∧ Dense (S : Set A) ∧
      IsHopfStarSubalgebra Δ S ∧
      ∀ h : A →ₗ[ℂ] ℂ, IsHaarState Δ h → ∀ a ∈ S, h (a * star a) = 0 → a = 0 := by
  have := hΔ.nontrivial
  obtain ⟨S, hS, hdense, hHopf⟩ := exists_hopfStarSubalgebra_matrixCoefficients_proved hΔ
  refine ⟨S, hS, hdense, hHopf, fun h hh a ha h0 => star_eq_zero.1 ?_⟩
  have hmem : star a ∈ (matrixCoefficients Δ : Set A) := hS ▸ star_mem ha
  exact eq_zero_of_mem_matrixCoefficients hΔ hh hmem (by rwa [star_star])

end FurtherTheorems.CompactQuantumGroups

end
