/-
The energy of a common eigenstate of the terms of the Walker–Wang Hamiltonian.
-/
import Canon.HigherFusion.WalkerWang.Excitation
import Canon.Lemmas.HigherFusion.WalkerWang.HalfSpaceNode
import Canon.Lemmas.HigherFusion.WalkerWang.Plaquette.Projection

/-!
# Energies count violated terms

The terms of the Hamiltonian are projections, so a common eigenstate has the value zero or one on
each of them. Its energy is the number of those with the value zero, which may be infinite.

## Main results

* `ChecksViolatedTerms.eq_zero_or_one_of_eigenstate`: the values of a common eigenstate.
* `ChecksViolatedTerms.energy_eq_encard`: its energy is the number of violated terms.
-/

open HigherFusion.WalkerWang Quantum.Lattice

namespace ChecksViolatedTerms

variable {M : Type} [Fintype M] [DecidableEq M] (S : HalfSpaceLattice) (T : FusionTheory M)
  (B : T.Braiding) {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset Site, VolumeOp (localDim T) X →⋆ₐ[ℂ] A}
  (hι : IsQuasiLocalAlgebra (localDim T) ι) {ψ : A →ₗ[ℂ] ℂ}

/-- A normalised eigenstate of a term has the value zero or one on it. -/
theorem eq_zero_or_one_of_eigenstate (h1 : ψ 1 = 1) {k : TermIndex} {z : ℂ}
    (h : ∀ x, ψ (x * hamiltonianTerms S T B hι k) = z * ψ x) :
    ψ (hamiltonianTerms S T B hι k) = 0 ∨ ψ (hamiltonianTerms S T B hι k) = 1 := by
  have hp : IsStarProjection (hamiltonianTerms S T B hι k) := by
    rcases k with x | P
    · exact (isStarProjection_vertexTerm S T x).map (ι _)
    · exact (isStarProjection_plaquetteTerm S T B P).map (ι _)
  have hz : ψ (hamiltonianTerms S T B hι k) = z := by simpa [h1] using h 1
  have h2 := h (hamiltonianTerms S T B hι k)
  rw [hp.isIdempotentElem.eq, hz] at h2
  rw [hz]
  by_cases h0 : z = 0
  · exact Or.inl h0
  · exact Or.inr (mul_left_cancel₀ h0 (by rw [← h2, mul_one]))

/-- The energy of an eigenstate of all terms is the number of the terms that it violates. -/
theorem energy_eq_encard (h1 : ψ 1 = 1)
    (h : ∀ k, ∃ z : ℂ, ∀ x, ψ (x * hamiltonianTerms S T B hι k) = z * ψ x) :
    energy S T B hι ψ = {k | (ψ (hamiltonianTerms S T B hι k)).re < 1}.encard := by
  rw [energy, ← ENNReal.tsum_set_one, tsum_subtype {k | (ψ (hamiltonianTerms S T B hι k)).re < 1}
    fun _ => (1 : ENNReal)]
  refine tsum_congr fun k => ?_
  obtain ⟨z, hz⟩ := h k
  rcases eq_zero_or_one_of_eigenstate S T B hι h1 hz with h0 | h0
  · rw [Set.indicator_of_mem (by simp [h0])]
    simp [h1, h0]
  · rw [Set.indicator_of_notMem (by simp [h0])]
    simp [h1, h0]

end ChecksViolatedTerms
