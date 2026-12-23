import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.UnitaryGroup

noncomputable section

abbrev Qudit (d : ℕ) : Type := EuclideanSpace ℂ (Fin d)

structure ManyBodyQuantumSystem (ι L : Type*) [Fintype ι] [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] where
  basis : OrthonormalBasis ι ℂ L
  hamiltonian : Matrix ι ι ℂ
  isHermitian : hamiltonian.IsHermitian

namespace ManyBodyQuantumSystem

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  (S : ManyBodyQuantumSystem ι L)

def operator : Module.End ℂ L := Matrix.toLin S.basis.toBasis S.basis.toBasis S.hamiltonian

def energyLevels : Set ℝ := {E | S.operator.HasEigenvalue (E : ℂ)}

def groundEnergy : ℝ := sInf S.energyLevels

def groundStateSpace : Submodule ℂ L := S.operator.eigenspace (S.groundEnergy : ℂ)

def excitedStateSpace : Submodule ℂ L :=
  ⨆ (E : ℝ) (_ : E ∈ S.energyLevels) (_ : S.groundEnergy < E), S.operator.eigenspace (E : ℂ)

def firstExcitedStateSpace : Submodule ℂ L :=
  ⨆ (E : ℝ) (_ : IsLeast {E' ∈ S.energyLevels | S.groundEnergy < E'} E), S.operator.eigenspace E

/-- A *minimal excited state*: a non-zero eigenvector of the Hamiltonian for an energy level above
the ground energy, which may be any of these levels and not the lowest of them alone.
See more: Rowell–Wang, Mathematics of topological quantum computing, Definition 4.2(1), p. 27. -/
def IsMinimalExcitedState (ψ : L) : Prop :=
  ψ ≠ 0 ∧ ∃ E ∈ S.energyLevels, S.groundEnergy < E ∧ ψ ∈ S.operator.eigenspace (E : ℂ)

def IsSymmetry (U : Matrix ι ι ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup ι ℂ ∧ U * S.hamiltonian * star U = S.hamiltonian

def IsHermitianSymmetry (K : Matrix ι ι ℂ) : Prop := K.IsHermitian ∧ Commute K S.hamiltonian

def goodQuantumNumbers (U : Matrix ι ι ℂ) (E : ℝ) : Set ℂ :=
  {μ | ∃ ψ ∈ S.operator.eigenspace (E : ℂ), ψ ≠ 0 ∧
    Matrix.toLin S.basis.toBasis S.basis.toBasis U ψ = μ • ψ}

end ManyBodyQuantumSystem

namespace LinearMap

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- The *correlation function* `⟨ψ, Oₙ ⋯ O₁ ψ⟩` of the operators `O₁, …, Oₙ` of the list in the
state `ψ`: the first of them stands on the right and acts first.
See more: Rowell–Wang, Mathematics of topological quantum computing, Definition 4.4(2), p. 27. -/
def correlationFunction (Os : List (L →ₗ[ℂ] L)) (ψ : L) : ℂ := inner ℂ ψ (Os.reverse.prod ψ)

end LinearMap

end
