import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Hamiltonian

noncomputable section

namespace ManyBodyQuantumSystem

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  (S : ManyBodyQuantumSystem ι L)

/-- On the distinguished basis, `⟪H bᵢ, bⱼ⟫ = ⟪bᵢ, H bⱼ⟫` for the operator of a many-body
quantum system: the matrix entries of a Hermitian matrix, read in an orthonormal basis.
A step towards the statement in the source that the operator is self-adjoint
(see `operator_isSymmetric`).
See more: Rowell–Wang, Mathematics of topological quantum computing, Definition 4.1(1), p. 26. -/
theorem inner_operator_basis_comm (i j : ι) :
    inner ℂ (S.operator (S.basis i)) (S.basis j) =
      inner ℂ (S.basis i) (S.operator (S.basis j)) := by
  have h1 : S.operator (S.basis i) = ∑ k, S.hamiltonian k i • S.basis k := by
    simpa [ManyBodyQuantumSystem.operator] using
      Matrix.toLin_self S.basis.toBasis S.basis.toBasis S.hamiltonian i
  have h2 : S.operator (S.basis j) = ∑ k, S.hamiltonian k j • S.basis k := by
    simpa [ManyBodyQuantumSystem.operator] using
      Matrix.toLin_self S.basis.toBasis S.basis.toBasis S.hamiltonian j
  rw [h1, h2, sum_inner, inner_sum]
  simp only [inner_smul_left, inner_smul_right, S.basis.inner_eq_ite]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  rw [← S.isHermitian.apply j i]
  exact star_star _

/-- The self-adjointness of the operator stated in the source, for the definition
`ManyBodyQuantumSystem.operator`: the operator is symmetric (self-adjoint) for the
inner product of `L`.
See more: Rowell–Wang, Mathematics of topological quantum computing, Definition 4.1(1), p. 26. -/
theorem operator_isSymmetric : S.operator.IsSymmetric := by
  intro x y
  rw [← S.basis.sum_repr x, ← S.basis.sum_repr y]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    inner_operator_basis_comm]

/-- Every complex eigenvalue of the operator of a many-body quantum system is its own conjugate:
the argument of `LinearMap.IsSymmetric.conj_eigenvalue_eq_self`, given here over
`ManyBodyQuantumSystem.operator_isSymmetric`.
See more: Rowell–Wang, Mathematics of topological quantum computing, Definition 4.1(1), p. 26. -/
theorem conj_eq_self_of_hasEigenvalue {μ : ℂ} (hμ : S.operator.HasEigenvalue μ) :
    (starRingEnd ℂ) μ = μ := by
  obtain ⟨v, hv₁, hv₂⟩ := hμ.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hv₁
  simpa [hv₂, inner_smul_left, inner_smul_right, hv₁] using S.operator_isSymmetric v v

/-- The description in the source of the energy levels as the eigenvalues of the operator, for
the definition `ManyBodyQuantumSystem.energyLevels` (a set of reals), in one direction: every
complex eigenvalue `μ` of the operator is the coercion of an energy level, so collecting the real
eigenvalues loses none. The levels are distinct values, recorded without multiplicity; `L` is
finite-dimensional, having the finite basis `b`.
See more: Rowell–Wang, Mathematics of topological quantum computing, Definition 4.1(1), p. 26. -/
theorem exists_energyLevel_of_hasEigenvalue {μ : ℂ} (hμ : S.operator.HasEigenvalue μ) :
    ∃ E ∈ S.energyLevels, μ = (E : ℂ) := by
  have hre : (μ.re : ℂ) = μ := Complex.conj_eq_iff_re.1 (S.conj_eq_self_of_hasEigenvalue hμ)
  refine ⟨μ.re, ?_, hre.symm⟩
  change S.operator.HasEigenvalue (μ.re : ℂ)
  rw [hre]
  exact hμ

/-- The description in the source of the energy levels as the eigenvalues of the operator, for
the definition `ManyBodyQuantumSystem.energyLevels`, both directions: a complex number `μ` is an
eigenvalue of the operator if and only if it is the coercion of an energy level. The levels are
recorded as a set of reals, without multiplicity.
See more: Rowell–Wang, Mathematics of topological quantum computing, Definition 4.1(1), p. 26. -/
theorem hasEigenvalue_iff_exists_energyLevel (μ : ℂ) :
    S.operator.HasEigenvalue μ ↔ ∃ E ∈ S.energyLevels, μ = (E : ℂ) := by
  refine ⟨S.exists_energyLevel_of_hasEigenvalue, ?_⟩
  rintro ⟨E, hE, rfl⟩
  exact hE

end ManyBodyQuantumSystem
