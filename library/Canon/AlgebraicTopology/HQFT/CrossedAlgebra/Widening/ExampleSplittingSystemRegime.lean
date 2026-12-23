import Canon.AlgebraicTopology.HQFT.CrossedAlgebra
import Canon.AlgebraicTopology.HQFT.CrossedAlgebra.Sanity

namespace SplittingSystemRegime

open Set HQFT

universe u v

/-- Inside the connected regime: there is a connected X-surface over `(ℝ/ℤ, 0)` (the X-annulus
`ℝ/ℤ × [0, 1]`) carrying a splitting system of exactly one loop. -/
theorem exists_connected_splittingSystem_one :
    ∃ W : XSurface.{0} (AddCircle (1 : ℝ)) 0,
      ConnectedSpace W.W ∧ ∃ s : W.SplittingSystem, s.N = 1 := by
  refine ⟨HQFTCrossedAlgebraSanity.PrepA.annulusX, ?_,
    HQFTCrossedAlgebraSanity.PrepA.ssA_prepWitness, rfl⟩
  show ConnectedSpace (AddCircle (1 : ℝ) × unitInterval)
  infer_instance

end SplittingSystemRegime
