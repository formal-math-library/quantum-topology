/-
The invariant `θ_p` takes equal values on equivalent closed linked bordisms.
-/
import Canon.WRT.TQFT
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Invariance of `θ_p` under equivalence
-/

open scoped Manifold ContDiff
open BordismB

noncomputable section

namespace Export

/-- **Invariance of `θ_p`.**  Let `p ≥ 3` and let `a` be a primitive `2p`-th root of unity in `ℂ`.
Let `θ` assign to every closed linked bordism one of its values of `θ_p` at `a`.  If an
orientation-preserving diffeomorphism of two closed linked bordisms carries the framed link of
the one onto that of the other, and their weights are equal, then `θ` has the same value on both.

Catalogue: qt-thm-w-export-linkedbordism-thetavalue-congr
Convention: the extended structure of a closed bordism is its integer weight; the two ends are empty, so the diffeomorphism has no collar to respect. -/
theorem linkedBordism_thetaValue_congr (p : ℕ) (hp : 3 ≤ p) (a : ℂˣ)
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
    θ W L = θ W' L' := sorry

end Export

end
