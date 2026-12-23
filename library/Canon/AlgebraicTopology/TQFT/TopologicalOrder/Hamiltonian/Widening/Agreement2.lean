import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Hamiltonian
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

noncomputable section

namespace ManyBodyQuantumSystem

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  (S : ManyBodyQuantumSystem ι L)

/-- The energy levels of a many-body quantum system form a finite set of reals: the space `L`
has the finite basis `b`, so the operator has finitely many eigenvalues.
See more: Rowell–Wang, Mathematics of topological quantum computing, Definition 4.1(1), p. 26.
Catalogue: qt-def-ground-state-excited-state. -/
theorem energyLevels_finite : S.energyLevels.Finite := by
  have : FiniteDimensional ℂ L := S.basis.toBasis.finiteDimensional_of_finite
  exact S.operator.finite_hasEigenvalue.preimage Complex.ofReal_injective.injOn

/-- When the basis index `ι` is nonempty (so `L` is not the zero space), the Hamiltonian has an
energy level: a complex eigenvalue exists, and it is real because the operator is symmetric.
See more: Rowell–Wang, Mathematics of topological quantum computing, Definition 4.1(1), p. 26.
Catalogue: qt-def-ground-state-excited-state. -/
theorem energyLevels_nonempty [Nonempty ι] : S.energyLevels.Nonempty := by
  have : FiniteDimensional ℂ L := S.basis.toBasis.finiteDimensional_of_finite
  have : Nontrivial L :=
    ⟨⟨S.basis (Classical.arbitrary ι), 0, S.basis.orthonormal.ne_zero _⟩⟩
  obtain ⟨μ, hμ⟩ := S.operator.exists_eigenvalue
  have hsymm : S.operator.IsSymmetric := by
    unfold operator
    exact (Matrix.isSymmetric_toLin_iff S.basis).2 S.isHermitian
  have hre : ((μ.re : ℝ) : ℂ) = μ :=
    Complex.conj_eq_iff_re.1 (hsymm.conj_eigenvalue_eq_self hμ)
  refine ⟨μ.re, ?_⟩
  show S.operator.HasEigenvalue ((μ.re : ℝ) : ℂ)
  rw [hre]
  exact hμ

/-- The ground energy is the least energy level when the basis index `ι` is nonempty:
`IsLeast S.energyLevels S.groundEnergy`, i.e. it is an energy level and a lower bound of all.
See more: Rowell–Wang, Mathematics of topological quantum computing, Definition 4.2(1), p. 27.
Catalogue: qt-def-ground-state-excited-state. -/
theorem isLeast_groundEnergy [Nonempty ι] : IsLeast S.energyLevels S.groundEnergy :=
  ⟨S.energyLevels_nonempty.csInf_mem S.energyLevels_finite,
    fun _ hE => csInf_le S.energyLevels_finite.bddBelow hE⟩

/-- The membership half of the least-level property: for a nonempty basis index `ι`, the ground
energy is an energy level.
See more: Rowell–Wang, Mathematics of topological quantum computing, Definition 4.2(1), p. 27.
Catalogue: qt-def-ground-state-excited-state. -/
theorem groundEnergy_mem_energyLevels [Nonempty ι] : S.groundEnergy ∈ S.energyLevels :=
  S.isLeast_groundEnergy.1

/-- The lower-bound half of the least-level property: for a nonempty basis index `ι`, the ground
energy lies below every energy level.
See more: Rowell–Wang, Mathematics of topological quantum computing, Definition 4.2(1), p. 27.
Catalogue: qt-def-ground-state-excited-state. -/
theorem groundEnergy_le_of_mem_energyLevels [Nonempty ι] {E : ℝ} (hE : E ∈ S.energyLevels) :
    S.groundEnergy ≤ E :=
  S.isLeast_groundEnergy.2 hE

/-- For a nonempty basis index `ι`, the ground state space is not `⊥`: there are ground states.
See more: Rowell–Wang, Mathematics of topological quantum computing, Definition 4.2(1), p. 27.
Catalogue: qt-def-ground-state-excited-state. -/
theorem groundStateSpace_ne_bot [Nonempty ι] : S.groundStateSpace ≠ ⊥ :=
  Module.End.hasEigenvalue_iff.1 S.groundEnergy_mem_energyLevels

omit [DecidableEq ι] in
/-- With an empty basis index `ι` the space `L` is the zero space.
See more: Rowell–Wang, Mathematics of topological quantum computing, Definition 4.1(1), p. 26.
Catalogue: qt-def-ground-state-excited-state. -/
theorem subsingleton_of_isEmpty (S : ManyBodyQuantumSystem ι L) [IsEmpty ι] : Subsingleton L :=
  ⟨fun x y => by rw [← S.basis.sum_repr x, ← S.basis.sum_repr y]; simp⟩

/-- On the zero space (empty basis index `ι`) there are no energy levels.
See more: Rowell–Wang, Mathematics of topological quantum computing, Definition 4.1(1), p. 26.
Catalogue: qt-def-ground-state-excited-state. -/
theorem energyLevels_eq_empty_of_isEmpty [IsEmpty ι] : S.energyLevels = ∅ := by
  have := S.subsingleton_of_isEmpty
  refine Set.eq_empty_of_forall_notMem fun E hE => ?_
  obtain ⟨v, -, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hE
  exact hv (Subsingleton.elim _ _)

/-- On the zero space (empty basis index `ι`) the ground energy is `0`, by the convention
`sInf ∅ = 0` on the reals.
See more: Rowell–Wang, Mathematics of topological quantum computing, Definition 4.2(1), p. 27.
Catalogue: qt-def-ground-state-excited-state. -/
theorem groundEnergy_eq_zero_of_isEmpty [IsEmpty ι] : S.groundEnergy = 0 := by
  unfold groundEnergy
  rw [S.energyLevels_eq_empty_of_isEmpty, Real.sInf_empty]

/-- On the zero space (empty basis index `ι`) the ground, excited and first excited state
spaces are all `⊥`: the users of the ground energy survive the degenerate case.
See more: Rowell–Wang, Mathematics of topological quantum computing, Definition 4.2(1), p. 27.
Catalogue: qt-def-ground-state-excited-state. -/
theorem stateSpaces_eq_bot_of_isEmpty [IsEmpty ι] :
    S.groundStateSpace = ⊥ ∧ S.excitedStateSpace = ⊥ ∧ S.firstExcitedStateSpace = ⊥ := by
  have := S.subsingleton_of_isEmpty
  exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- If `E₁` is the least energy level above the ground energy, the first excited space is the
eigenspace of `E₁`.
See more: Rowell–Wang, Mathematics of topological quantum computing, Definition 4.2(1), p. 27.
Catalogue: qt-def-ground-state-excited-state. -/
theorem firstExcitedStateSpace_eq_eigenspace {E₁ : ℝ}
    (h : IsLeast {E' ∈ S.energyLevels | S.groundEnergy < E'} E₁) :
    S.firstExcitedStateSpace = S.operator.eigenspace (E₁ : ℂ) := by
  unfold firstExcitedStateSpace
  refine le_antisymm (iSup₂_le fun E hE => ?_) (le_iSup₂_of_le E₁ h le_rfl)
  rw [hE.unique h]

/-- When the Hamiltonian has at least two distinct energy levels, the infimum of the levels above
the ground energy is the least of them: the second distinct level `λ₁`.
See more: Rowell–Wang, Mathematics of topological quantum computing, Definition 4.2(1), p. 27.
Catalogue: qt-def-ground-state-excited-state. -/
theorem isLeast_sInf_energyLevels_above (h : ¬ S.energyLevels.Subsingleton) :
    IsLeast {E' ∈ S.energyLevels | S.groundEnergy < E'}
      (sInf {E' ∈ S.energyLevels | S.groundEnergy < E'}) := by
  obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ S.energyLevels, ∃ b ∈ S.energyLevels, a ≠ b := by
    simpa [Set.Subsingleton] using h
  have hne : S.energyLevels.Nonempty := ⟨a, ha⟩
  have hg : S.groundEnergy ∈ S.energyLevels := hne.csInf_mem S.energyLevels_finite
  have hle : ∀ E ∈ S.energyLevels, S.groundEnergy ≤ E :=
    fun _ hE => csInf_le S.energyLevels_finite.bddBelow hE
  have hfin : {E' ∈ S.energyLevels | S.groundEnergy < E'}.Finite :=
    S.energyLevels_finite.subset fun _ hE => hE.1
  have hne' : {E' ∈ S.energyLevels | S.groundEnergy < E'}.Nonempty := by
    rcases eq_or_ne a S.groundEnergy with hag | hag
    · exact ⟨b, hb, lt_of_le_of_ne (hle b hb) (fun hbg => hab (hag.trans hbg))⟩
    · exact ⟨a, ha, lt_of_le_of_ne (hle a ha) (Ne.symm hag)⟩
  exact ⟨hne'.csInf_mem hfin, fun _ hE => csInf_le hfin.bddBelow hE⟩

/-- When the Hamiltonian has at least two distinct energy levels, the first excited space is the
eigenspace of the second distinct level, the least level above the ground energy.
See more: Rowell–Wang, Mathematics of topological quantum computing, Definition 4.2(1), p. 27.
Catalogue: qt-def-ground-state-excited-state. -/
theorem firstExcitedStateSpace_eq_eigenspace_sInf (h : ¬ S.energyLevels.Subsingleton) :
    S.firstExcitedStateSpace =
      S.operator.eigenspace ((sInf {E' ∈ S.energyLevels | S.groundEnergy < E'} : ℝ) : ℂ) :=
  S.firstExcitedStateSpace_eq_eigenspace (S.isLeast_sInf_energyLevels_above h)

/-- The first excited space is `⊥` if and only if the Hamiltonian has at most one energy level
(the levels are distinct values; the zero space, with none, is included).
See more: Rowell–Wang, Mathematics of topological quantum computing, Definition 4.2(1), p. 27.
Catalogue: qt-def-ground-state-excited-state. -/
theorem firstExcitedStateSpace_eq_bot_iff :
    S.firstExcitedStateSpace = ⊥ ↔ S.energyLevels.Subsingleton := by
  constructor
  · intro hbot
    by_contra h
    have hl := S.isLeast_sInf_energyLevels_above h
    obtain ⟨hmem, -⟩ := hl.1
    apply Module.End.hasEigenvalue_iff.1 hmem
    rw [← S.firstExcitedStateSpace_eq_eigenspace hl, hbot]
  · intro hsub
    unfold firstExcitedStateSpace
    refine le_bot_iff.1 (iSup₂_le fun E hE => ?_)
    obtain ⟨hmem, hlt⟩ := hE.1
    have hg : S.groundEnergy = E := by
      unfold groundEnergy
      rw [hsub.eq_singleton_of_mem hmem, csInf_singleton]
    exact absurd hlt (by rw [hg]; exact lt_irrefl E)

end ManyBodyQuantumSystem
