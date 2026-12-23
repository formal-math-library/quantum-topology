import Canon.Lemmas.ComplementaryLemmas.Quantum.EnergyLevel
import Canon.Lemmas.Quantum.HamiltonianSchema
import Canon.Quantum.HamiltonianSchema
import Canon.Triangulation.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Canon.Lemmas.Quantum.NeighbourSchema

/-!
# The ground space of the schema that fixes the qubits of the neighbours

On a triangulated closed surface the only ground state of `Quantum.neighbourSchema` is `|0…0⟩`.
The schema is not stable.
-/

open Module Quantum

namespace ComplementaryLemmas

/-- On a triangulated closed surface the schema that fixes the qubits of the neighbours has one
ground state, and its other energies lie above the ground energy by at least `1`. -/
theorem groundSpace_neighbourSchema {n : ℕ} {K : AbstractSimplicialComplex (Fin n)}
    (hK : IsSurfaceComplex K) : finrank ℂ (groundSpace (neighbourSchema.hamiltonian K)) = 1 ∧
      ∀ μ : ℝ, End.HasEigenvalue (neighbourSchema.hamiltonian K).toLinearMap (μ : ℂ) →
        μ ≠ groundEnergy (neighbourSchema.hamiltonian K) →
          groundEnergy (neighbourSchema.hamiltonian K) + 1 ≤ μ := by
  classical
  have h0 : ∀ x, neighbourEnergy K Finset.univ x = 0 ↔ x = 0 := fun x => by
    refine ⟨fun hx => ?_, fun hx => by simp [hx, neighbourEnergy, IsCharged]⟩
    rw [neighbourEnergy, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hx
    by_contra hne
    have := (mem_groundSpace_neighbourSchema_iff hK _).1
      (single_mem_groundSpace_sum_neighbourSchema hK _ x fun s hs => hx hs) x hne
    simp at this
  rw [show neighbourSchema.hamiltonian K = diagonalHamiltonian (neighbourEnergy K Finset.univ) from
    sum_localOpOn_neighbourSchema hK Finset.univ]
  obtain ⟨h1, h2⟩ := groundSpace_diagonalHamiltonian ((h0 0).2 rfl) zero_le_one fun x hx => by
    rw [neighbourEnergy] at hx ⊢
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by exact_mod_cast hx)
  refine ⟨h1.trans ?_, h2⟩
  simp only [h0]
  rw [Finset.filter_eq' Finset.univ, if_pos (Finset.mem_univ _), Finset.card_singleton]

end ComplementaryLemmas
