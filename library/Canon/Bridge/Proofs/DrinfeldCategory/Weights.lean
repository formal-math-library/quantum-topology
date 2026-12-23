import Canon.Bridge.Proofs.DrinfeldCategory.Functor
import Canon.Lemmas.LinearAlgebraicGroup.RationalWeights
import Canon.LinearAlgebraicGroup.Torus

/-!
# The weights of a formal representation

The Lie algebra of a maximal torus acts diagonally on the constant terms of a formal
representation of a group, with weights in the character lattice.
-/

noncomputable section

open LinearAlgebraicGroup

open scoped Matrix.Norms.L2Operator

namespace Bridge.FormalRep

variable {n : Type} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)}

/-- **The weights of a formal representation lie in the character lattice.** -/
theorem isWeightDiagonal_classicalAction (hT : IsMaximalTorus G T)
    (X : TopologicallyFreeLieModule ℂ (lieAlgebra G)) (hX : IsFormalRep G X) :
    IsWeightDiagonal (characterLattice G T).subtype (classicalAction X) := by
  obtain ⟨hfin, -, R, hR, hd⟩ := hX
  have : Module.Finite ℂ X.V := hfin
  obtain ⟨P, hP⟩ := hT.1.2.2
  exact hd.iSup_iInf_eigenspace_characterLattice hR hT.2.1 hT.1.1 hP

end Bridge.FormalRep

end
