/-
Existence of the invariant `θ_p` on closed extended 3-manifolds with banded links.
-/
import Canon.WRT.TQFT
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Values of `θ_p` on closed linked bordisms
-/

open scoped Manifold ContDiff
open BordismB

noncomputable section

namespace Export

/-- **Existence of `θ_p`.**  Let `p ≥ 3` and let `A` be a primitive `2p`-th root of unity in `ℂ`.
Every extended bordism from the empty extended surface to itself, with a framed link in it, has a
value of `θ_p`.

Catalogue: qt-thm-w-export-linkedbordism-exists-isthetavalue
Convention: the additional structure of a closed 3-manifold is the integer weight of `BordismB.ExtendedBordismB`, in place of a `p₁`-structure. -/
theorem linkedBordism_exists_isThetaValue (p : ℕ) (hp : 3 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (W : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier) :
    ∃ x : ℂ, WRT.IsExtendedValue p A W L x := sorry

end Export

end
