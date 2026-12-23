/-
Existence of the Kauffman bracket invariant of a banded link in a closed 3-manifold.
-/
import Canon.WRT.Pair
import Canon.Bordism.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Values of the Kauffman bracket invariant of banded links
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- **Existence of the invariant `⟨M, L⟩_p`.**  Let `p ≥ 3` and let `A` be a primitive `2p`-th
root of unity in `ℂ`.  Every framed link in a closed connected oriented 3-manifold has a value of
the invariant: the number given by the Kirby-coloured Kauffman bracket, normalised by the
signature, on some surgery presentation of the pair.

Catalogue: qt-thm-w-export-closedorientedmanifold-exists-ispairvalue
Convention: closed 3-manifolds are smooth, as in `BordismB.ClosedOrientedManifold`; the invariant is the relation `WRT.IsPairValue`, with its normalisation. -/
theorem closedOrientedManifold_exists_isPairValue (p : ℕ) (hp : 3 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (M : BordismB.ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] (L : Skein.FramedLink (𝓡 3) M.carrier) :
    ∃ x : ℂ, WRT.IsPairValue p A M.carrier M.orientation L x := sorry

end Export

end
