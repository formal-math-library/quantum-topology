/-
Links avoiding a given point span the state space of a connected surface.
-/
import Canon.WRT.TQFT
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Spanning by links which avoid a point
-/

open scoped Manifold ContDiff
open BordismB

noncomputable section

namespace Export

/-- **Links avoiding a point span `V_p(Σ)`.**  Let `p ≥ 3`, let `A` be a primitive `2p`-th root of
unity, let `S` be an extended surface with a connected surface, let `M` be a connected extended
3-manifold with boundary `S` and let `z₀` be a point of `M`.  The vectors of `M` with the framed
links that do not contain `z₀` span `V_p(S)`.

Catalogue: qt-thm-w-export-bhmvspace-span-vector-avoiding-eq-top
Convention: `θ` is the relation `WRT.IsExtendedValue`, whose universal construction is `WRT.StateSpace`; a 3-manifold with boundary `S` is an extended bordism to `S` from a surface without points; framed links lie in the interior, and one misses `z₀` when `z₀` is in none of its bands. -/
theorem bhmvSpace_span_vector_avoiding_eq_top (p : ℕ) (hp : 3 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (S : ExtendedSurface)
    [ConnectedSpace S.surface.carrier] (E : ExtendedSurface) [IsEmpty E.surface.carrier]
    (M : ExtendedBordismB E S) [ConnectedSpace M.toBordismB.carrier]
    (z₀ : M.toBordismB.carrier) :
    Submodule.span ℂ {v : WRT.StateSpace p A S |
      ∃ L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier,
        z₀ ∉ (L : Set M.toBordismB.carrier) ∧ WRT.StateSpace.mk p A M L = v} = ⊤ := sorry

end Export

end
