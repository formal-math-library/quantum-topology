import Canon.Lemmas.Checks.CompactQuantumGroup.Coefficients
import Canon.QuantumGroup.Corepresentation

/-!
# Unitary corepresentations on Hilbert spaces of finite dimension

## Main results

* `UnitaryCorep.isUnitaryCorepresentation_iff`: the unitary corepresentations on a Hilbert space
  with a finite orthonormal basis are those given by a `UnitaryCorep`.
-/

noncomputable section

open MultiplierAlgebra CStarMinTensor CompactMatrixQuantumGroup QuantumCorep

universe u

namespace UnitaryCorep

/-- **The unitary corepresentations of finite dimension.**  On a Hilbert space with an orthonormal
basis of `m` vectors, a unitary corepresentation of a compact matrix quantum group is a multiplier
whose coefficients on the basis are the matrix of a `UnitaryCorep` of dimension `m`. -/
theorem isUnitaryCorepresentation_iff {n m : ℕ} {G : CompactMatrixQuantumGroup.{u} n} {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : OrthonormalBasis (Fin m) ℂ H) (v : 𝓜(ℂ, compactTensor H G.carrier)) :
    IsUnitaryCorepresentation G.comul v ↔ ∃ (u : UnitaryCorep G) (h : u.dim = m), ∀ i j,
      IsMatrixCoefficient v (b (i.cast h)) (b (j.cast h)) (u.mat i j) := by
  rw [Checks.CompactQuantumGroup.isUnitaryCorepresentation_iff_matrix b]
  constructor
  · rintro ⟨w, hw, hv⟩
    exact ⟨⟨m, w, hw.1, hw.2⟩, rfl, hv⟩
  · rintro ⟨u, rfl, hv⟩
    exact ⟨u.mat, ⟨u.mat_mem_unitary, u.comul_mat⟩, hv⟩

end UnitaryCorep

end
