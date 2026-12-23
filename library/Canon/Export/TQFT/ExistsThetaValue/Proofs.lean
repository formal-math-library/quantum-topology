import Canon.Bridge.Proofs.BHMV.ExtendedValue
import Canon.Export.TQFT.ExistsThetaValue.Statements

/-!
# Values of `θ_p` on closed linked bordisms: proof
-/

open scoped Manifold ContDiff
open BordismB

noncomputable section

namespace Export

/-- A closed extended bordism with a framed link has a value of `θ_p`.

Route: `WRT.exists_isExtendedValue`: the manifold splits into finitely many connected parts, each
of which has a value of the invariant of pairs (`WRT.exists_isPairValue`), and their product times
the power of `κ` given by the weight is a value. No departure. -/
theorem linkedBordism_exists_isThetaValue_proved (p : ℕ) (hp : 3 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (W : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier) :
    ∃ x : ℂ, WRT.IsExtendedValue p A W L x :=
  WRT.exists_isExtendedValue p A W L

end Export

end
