/-
Proof that the SO(3) invariant of closed oriented 3-manifolds is well defined.
-/
import Canon.Bridge.Proofs.Export.Invariant.SO3KirbyMelvin
import Canon.Export.Invariant.ExistsUniqueSO3KirbyMelvinValue.Statements

/-!
# The SO(3) invariant is well defined

## Main results

* `Export.existsUnique_isSO3KirbyMelvinValue_proved`
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- Exactly one number is a value of the SO(3) invariant of a closed oriented 3-manifold.

Route: as `Canon.ClosedOrientedManifold.existsUnique_isMultiplicativeSO3RTInvariant`: existence
by the theorem of Lickorish and Wallace on each component
(`Export.SO3Colours.exists_isSurgeryDiagram`), uniqueness by Kirby's theorem and the invariance
under Kirby moves (uniqueness of the multiplicative value there, reached by
`Export.SO3Colours.isMultiplicativeSO3RTInvariant_of_components`). Departure: that development
gives the 3-sphere the value `η`, so a value here times `η` to the number of components is a
value there. -/
theorem existsUnique_isSO3KirbyMelvinValue_proved (M : BordismB.ClosedOrientedManifold 3) (r : ℕ)
    (hr : 3 ≤ r) (hodd : Odd r) (a : ℂˣ) (ha : IsPrimitiveRoot (a : ℂ) (2 * r)) :
    ∃! z : ℂ, IsSO3KirbyMelvinValue r a M.carrier M.orientation z :=
  SO3Colours.existsUnique_kirbyMelvinValue M r hr hodd a ha

end Export

end
