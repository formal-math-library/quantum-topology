/-
The colours below r - 1 span the space of the torus at a root of unity of order 4r.
-/
import Canon.Export.TQFT.CliffordSplitting
import Canon.Export.TQFT.ColouredCore
import Canon.WRT.BHMVSpace
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The colours span the space of the torus
-/

noncomputable section

namespace Export

open WRT

/-- **The colours `0` to `r - 2` span the space of the torus.**  Let `K` be a field, `r ≥ 2`, and
`A` a primitive `4r`-th root of unity in `K`.  In the space of the torus of the level `p = 2r`,
let `e i` be the vector of the solid torus with its core coloured by the `i`-th Jones–Wenzl
idempotent.  Then `e 0, …, e (r - 2)` span.

Catalogue: qt-thm-w-export-span-colour-eq-top-of-four-mul
Convention: the space of the torus is `WRT.BHMVSpace` of the splitting of the 3-sphere along the Clifford torus; `e i` is `Export.colouredCoreVector`, the core `z₂ = 0` of the first solid torus being drawn as the longitude `(1, 0)` pushed into it. -/
theorem span_colour_eq_top_of_four_mul {K : Type*} [Field K] {r : ℕ} (hr : 2 ≤ r) (A : Kˣ)
    (hA : IsPrimitiveRoot (A : K) (4 * r))
    (s : HeegaardSplitting Surface.torusOrientation 1) (hs : IsCliffordSplitting s) :
    Submodule.span K (Set.range fun i : Fin (r - 1) => colouredCoreVector hs K A i) = ⊤ := sorry

end Export

end
