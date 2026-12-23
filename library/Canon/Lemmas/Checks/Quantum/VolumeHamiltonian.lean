/-
Every family of Hamiltonians of finite volumes comes from exactly one interaction.
-/
import Canon.Lemmas.Quantum.Lattice.OnSiteAction

/-!
# The interaction of a family of Hamiltonians

The Hamiltonian of a finite volume is the sum of the terms of an interaction inside it.  Conversely
any choice of an operator for every finite volume is the family of Hamiltonians of exactly one
interaction, so no generality is lost by writing all of a Hamiltonian as such a sum.

* `Checks.Quantum.existsUnique_interaction`: the interaction of a family of Hamiltonians.
* `Checks.Quantum.isSelfAdjoint_volumeHamiltonian_iff`: self-adjoint Hamiltonians.
-/

open Quantum.Lattice

namespace Checks.Quantum

variable {V : Type*} [DecidableEq V] {d : V → ℕ}

/-- The Hamiltonian of a volume is the term of the whole volume plus the terms of its proper
subsets. -/
theorem volumeHamiltonian_eq (Φ : ∀ X : Finset V, VolumeOp d X) (Λ : Finset V) :
    volumeHamiltonian Φ Λ =
      Φ Λ + ∑ X ∈ Λ.ssubsets, if h : X ⊂ Λ then includeOp h.1 (Φ X) else 0 := by
  have h1 : includeOp (subset_refl Λ) (Φ Λ) = Φ Λ := opMatrix_injective (Matrix.ext fun u v => by
    rw [opMatrix_includeOp, if_pos fun i hi => absurd i.2 hi])
  have h2 : volumeHamiltonian Φ Λ =
      ∑ X ∈ Λ.powerset, if h : X ⊆ Λ then includeOp h (Φ X) else 0 := by
    rw [← Finset.sum_coe_sort Λ.powerset, volumeHamiltonian]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [dif_pos (Finset.mem_powerset.1 X.2)]
  rw [h2, ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self Λ), dif_pos subset_rfl, h1]
  refine congrArg (Φ Λ + ·) (Finset.sum_congr rfl fun X hX => ?_)
  rw [dif_pos (Finset.mem_ssubsets.1 hX).1, dif_pos (Finset.mem_ssubsets.1 hX)]

/-- **The interaction of a family of Hamiltonians.** For any operators `H Λ` of the finite volumes
there is exactly one interaction whose Hamiltonian in every finite volume `Λ` is `H Λ`. -/
theorem existsUnique_interaction (H : ∀ Λ : Finset V, VolumeOp d Λ) :
    ∃! Φ : ∀ X : Finset V, VolumeOp d X, ∀ Λ, volumeHamiltonian Φ Λ = H Λ := by
  let Φ : ∀ Λ : Finset V, VolumeOp d Λ := Finset.strongInduction fun Λ Ψ =>
    H Λ - ∑ X ∈ Λ.ssubsets, if h : X ⊂ Λ then includeOp h.1 (Ψ X h) else 0
  have hΦ : ∀ Λ, Φ Λ = H Λ - ∑ X ∈ Λ.ssubsets, if h : X ⊂ Λ then includeOp h.1 (Φ X) else 0 :=
    fun Λ => Finset.strongInduction_eq _ Λ
  refine ⟨Φ, fun Λ => ?_, fun Ψ hΨ => funext fun Λ => ?_⟩
  · rw [volumeHamiltonian_eq]
    exact add_eq_of_eq_sub (hΦ Λ)
  · induction Λ using Finset.strongInduction with
    | H Λ ih =>
      rw [hΦ, ← hΨ, volumeHamiltonian_eq, eq_sub_iff_add_eq]
      refine congrArg (Ψ Λ + ·) (Finset.sum_congr rfl fun X hX => ?_)
      rw [dif_pos (Finset.mem_ssubsets.1 hX), dif_pos (Finset.mem_ssubsets.1 hX),
        ih X (Finset.mem_ssubsets.1 hX)]

/-- The Hamiltonian of the adjoint terms is the adjoint of the Hamiltonian. -/
theorem star_volumeHamiltonian (Φ : ∀ X : Finset V, VolumeOp d X) (Λ : Finset V) :
    star (volumeHamiltonian Φ Λ) = volumeHamiltonian (fun X => star (Φ X)) Λ := by
  rw [ContinuousLinearMap.star_eq_adjoint, volumeHamiltonian, map_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← ContinuousLinearMap.star_eq_adjoint, ← includeHom_apply, ← includeHom_apply, map_star]

/-- **Self-adjoint Hamiltonians** are those of the interactions with self-adjoint terms. -/
theorem isSelfAdjoint_volumeHamiltonian_iff (Φ : ∀ X : Finset V, VolumeOp d X) :
    (∀ Λ, IsSelfAdjoint (volumeHamiltonian Φ Λ)) ↔ ∀ X, IsSelfAdjoint (Φ X) := by
  refine ⟨fun h X => ?_, fun h Λ => ?_⟩
  · exact congrFun ((existsUnique_interaction fun Λ => volumeHamiltonian Φ Λ).unique
      (fun Λ => (star_volumeHamiltonian Φ Λ).symm.trans (h Λ)) fun Λ => rfl) X
  · exact (star_volumeHamiltonian Φ Λ).trans (congrArg (volumeHamiltonian · Λ) (funext h))

end Checks.Quantum
