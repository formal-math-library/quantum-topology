/-
The bridge number of a link in Euclidean 3-space.
-/
import Canon.Knot.BridgeNumber

/-!
# The bridge number of a link

The bridge number of a link in `ℝ³` is the least number of local maxima of the height on a smooth
link of the isotopy class on which the height is a Morse function.  For a link with one component
it is `Knot.bridgeNumber`; the maxima of each component are counted by `Knot.heightMaxima`.

## Main definition

* `Knot.linkBridgeNumber L`: the bridge number of the link `L`.
-/

open scoped Manifold

namespace Knot

variable {n : ℕ}

/-- The bridge number of a link `L` in `ℝ³`: among the links isotopic to `L` on which the height
`(x, y, z) ↦ z` has only non-degenerate critical points, the least total number of local maxima
of the height, summed over the components.

See more: scharlemann-thin-position p.5
Convention: links are smooth, parametrized and taken up to isotopy; maxima are counted as points of the link, so numbering, directions and parameters do not matter; critical values may coincide; the empty link has bridge number `0`. -/
noncomputable def linkBridgeNumber
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : ℕ :=
  sInf {b : ℕ | ∃ L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
    L.IsotopicB L' ∧ L'.IsMorse ∧ (⋃ i, heightMaxima (L'.component i)).encard = b}

end Knot
