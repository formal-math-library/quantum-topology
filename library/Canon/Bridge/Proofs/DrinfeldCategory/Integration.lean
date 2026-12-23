import Canon.Bridge.Proofs.DrinfeldCategory.GroupMatch
import Canon.Lemmas.LinearAlgebraicGroup.Integration

/-!
# Modules with weights in the character lattice as representations of the group

A module of the Lie algebra of a connected reductive group that is diagonal for a maximal torus
with weights in the character lattice comes from a rational representation of the group.
-/

noncomputable section

open LinearAlgebraicGroup

open scoped Matrix.Norms.L2Operator

namespace Bridge.FormalRep

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)}

/-- **A module with weights in the character lattice is a differential.** -/
theorem exists_isDifferential_of_isWeightDiagonal (hG : IsReductive G)
    (hconn : @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ))) (hT : IsMaximalTorus G T)
    {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hσ : IsWeightDiagonal (characterLattice G T).subtype σ) :
    ∃ R : Representation ℂ G V, IsRational G R ∧ IsDifferential G R σ :=
  isIntegrable_of_iSup_torusEigen hG hconn hT σ
    (eq_top_iff.2 (hσ.ge.trans (iSup_le fun μ => le_iSup₂_of_le μ.1 μ.2 le_rfl)))

end Bridge.FormalRep

end
