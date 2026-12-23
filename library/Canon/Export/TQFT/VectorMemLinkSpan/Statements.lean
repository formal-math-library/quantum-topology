/-
Surgery keeps the span of the links of a connected filling in the spaces of `θ_p`: statement.
-/
import Canon.WRT.TQFT
import Canon.Export.TQFT.BordismSurgery
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The span of the links of a filling under surgery

* `Export.vector_mem_linkSpan_of_isSurgeryRelBoundary`: in `V_p(S)` the vector of a filling
  surgered from a connected filling, with any link, is a combination of the vectors of the
  connected filling with links.
-/

open scoped Manifold ContDiff
open BordismB

namespace Export

/-- The vectors of surgered fillings lie in the span of the links of the filling.

Let `p ≥ 3`, let `A` be a primitive root of unity of order `2p` and let `S` be an extended
surface.  Let `M` be a connected filling of `S` and `M'` a filling obtained from it by surgery
along disjoint framed solid tori in the interior, relative to the boundary.  Then for every framed
link `L'` in `M'` the vector of `(M', L')` in `V_p(S)` is a finite linear combination of the
vectors of `(M, L)`, `L` running over the framed links of `M`.

Catalogue: qt-thm-w-export-vector-mem-linkspan-of-issurgeryalong
Convention: the parameter is `p ≥ 3` with a primitive `2p`-th root `A`; fillings carry any two weights and framed links lie in the interior, as in `WRT.StateSpace`; the surgeries are those along the parallels of the solid tori. -/
theorem vector_mem_linkSpan_of_isSurgeryRelBoundary (p : ℕ) (hp : 3 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {E S : ExtendedSurface} [IsEmpty E.surface.carrier]
    (M M' : ExtendedBordismB E S) [ConnectedSpace M.toBordismB.carrier] {n : ℕ}
    (κ : Fin n → ℝ × ℂ → M.toBordismB.carrier) (f : M.toBordismB.carrier → M'.toBordismB.carrier)
    (ν : Fin n → ℝ × ℂ → M'.toBordismB.carrier)
    (h : IsSurgeryRelBoundary M.toBordismB M'.toBordismB κ f ν)
    (L' : Skein.FramedLink (𝓡∂ (2 + 1)) M'.toBordismB.carrier) :
    WRT.StateSpace.mk p A M' L' ∈ Submodule.span ℂ
      (Set.range fun L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier =>
        WRT.StateSpace.mk p A M L) :=
  sorry

end Export
