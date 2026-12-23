/-
The core circles of a family of framed solid tori, as bands with the framing of the solid tori.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Core circles with their inherited framing

A family of solid tori `κ i : ℝ × ℂ → M`, as in `Clasper.IsFramedTubes`, carries a framed link:
the core circles, each framed by the parallels `t ↦ κ i (t, w)` of its solid torus.  As a framed
link is made of bands, each core is thickened inside its solid torus in the real direction of the
meridian disc.

## Main definitions

* `Export.framedCores κ`: the bands of the core circles of the solid tori `κ i`.
-/

noncomputable section

namespace Export

variable {M ι : Type*}

/-- The **core circles with the framing they inherit** from the solid tori `κ i`, as bands: the
`i`-th band goes once along the core `θ ↦ κ i (θ, 0)` while `v.1` grows by `1`, and for a fixed
height `v.2` it follows the parallel at the real point `v.2 / (2 √(1 + v.2²))` of the meridian
disc, which is on the side of the sign of `v.2`.  For framed solid tori in the interior of a
manifold the bands parametrise a framed link.

See more: standard textbooks
Convention: the band is untwisted for the parallels of the solid torus and narrow, of disc radius below `1/2` for every height, so it lies in the open solid torus; other widths and radial directions give isotopic framed links. The value is defined for arbitrary maps. -/
def framedCores (κ : ι → ℝ × ℂ → M) (i : ι) (v : ℝ × ℝ) : M :=
  κ i (2 * Real.pi * v.1, ((v.2 / (2 * Real.sqrt (1 + v.2 ^ 2)) : ℝ) : ℂ))

end Export

end
