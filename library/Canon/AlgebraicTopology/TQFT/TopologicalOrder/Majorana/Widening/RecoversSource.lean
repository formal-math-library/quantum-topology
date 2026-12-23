import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Majorana.Sanity

open Complex Matrix
noncomputable section
namespace MajoranaSanity

/-- At the model `oneSpin` (one spin; four Majorana operators `b^x, b^y, b^z, c` on the
`4`-dimensional Fock space `M̃`), `MajoranaSpinRep.pauli` (the source's `σ̃^α = i b^α c`): each
`σ̃^α` commutes with `D = b^x b^y b^z c`, is Hermitian and
squares to `1`; with the product `σ̃^x σ̃^y σ̃^z = i D` of `oneSpin_pauli_prod` these give the Pauli relations on `D = 1`
(not proved here).
Shown at the named model `oneSpin` (Jordan–Wigner matrices on `ℂ⁴`); other four-dimensional
representations of one spin are not treated here.
See more: Kitaev, Anyons in an exactly solved model and beyond, §2.1, unnumbered (eq. 10), p. 12.
Catalogue: qt-def-majorana-representation-of-the-pauli-operators. -/
theorem oneSpin_pauli_commute_hermitian_sq :
    ∀ α : Fin 3, Commute (oneSpin.pauli () α) (oneSpin.gaugeOperator ()) ∧
      star (oneSpin.pauli () α) = oneSpin.pauli () α ∧
        oneSpin.pauli () α * oneSpin.pauli () α = 1 := by
  intro α
  have hα : α = 0 ∨ α = 1 ∨ α = 2 := by revert α; decide
  rw [oneSpin_gaugeOperator]
  rcases hα with rfl | rfl | rfl <;> simp only [oneSpin_px, oneSpin_py, oneSpin_pz]
  all_goals
    refine ⟨?_, ?_, ?_⟩ <;> (try rw [Commute, SemiconjBy]) <;> ext i j <;> fin_cases i <;>
      fin_cases j <;>
      (simp only [Matrix.star_apply, Matrix.mul_apply, Fin.sum_univ_four]
       simp [PX, PY, PZ, DD])

/-- At the model `oneSpin` (one spin on the `4`-dimensional Fock space), the operators
`MajoranaSpinRep.pauli` meet the source's condition (1): each
`σ̃^α = i b^α c` maps the physical subspace `M = {ξ : Dξ = ξ}`
(`MajoranaSpinRep.physicalSubspace`) into itself, since it commutes with `D`
(`oneSpin_pauli_commute_hermitian_sq`). Shown at the named model `oneSpin`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §2.1, unnumbered (eq. 10), p. 12.
Catalogue: qt-def-majorana-representation-of-the-pauli-operators. -/
theorem oneSpin_pauli_mem_physicalSubspace (α : Fin 3) (ξ : Fin 4 → ℂ)
    (hξ : ξ ∈ oneSpin.physicalSubspace) :
    (oneSpin.pauli () α).mulVec ξ ∈ oneSpin.physicalSubspace := by
  simp only [MajoranaSpinRep.physicalSubspace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff,
    Matrix.toLin'_apply, one_smul] at hξ ⊢
  intro u
  rw [Matrix.mulVec_mulVec, ((oneSpin_pauli_commute_hermitian_sq α).1.eq).symm,
    ← Matrix.mulVec_mulVec, hξ u]

end MajoranaSanity
end
