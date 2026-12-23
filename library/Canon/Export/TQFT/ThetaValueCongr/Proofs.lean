import Canon.Bridge.Proofs.BHMV.ExtendedValue
import Canon.Export.TQFT.ThetaValueCongr.Statements
import Canon.Lemmas.WRT.ExtendedValueTransport

/-!
# Invariance of `θ_p` under equivalence: proof
-/

open scoped Manifold ContDiff
open BordismB

noncomputable section

namespace Export

/-- Diffeomorphic closed linked bordisms of one weight have one value of `θ_p`.

Route: values are carried along the diffeomorphism (`WRT.IsExtendedValue.of_diffeomorph`) and are
unique (`WRT.existsUnique_isExtendedValue`, from `Canon.exists_bhmv_tqft_proved`). Departure: the
older proof compares the values through its trace closure; here uniqueness does this. -/
theorem linkedBordism_thetaValue_congr_proved (p : ℕ) (hp : 3 ≤ p) (a : ℂˣ)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (θ : ∀ W : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty,
      Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier → ℂ)
    (hθ : ∀ W L, WRT.IsExtendedValue p a W L (θ W L))
    (W W' : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier)
    (L' : Skein.FramedLink (𝓡∂ (2 + 1)) W'.toBordismB.carrier)
    (φ : W.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.toBordismB.carrier)
    (hφ : W.toBordismB.orientation.Preserves W'.toBordismB.orientation φ)
    (hL : φ '' (L : Set W.toBordismB.carrier) = (L' : Set W'.toBordismB.carrier))
    (hw : W.weight = W'.weight) :
    θ W L = θ W' L' :=
  (WRT.existsUnique_isExtendedValue hp ha W' L').unique
    ((hθ W L).of_diffeomorph φ hφ hw hL.symm) (hθ W' L')

end Export

end
