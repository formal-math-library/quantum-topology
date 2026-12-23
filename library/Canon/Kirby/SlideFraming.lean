import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber

/-!
# The framings after a handle slide

When one component of an oriented framed link is slid over another, along a band that respects
both orientations, only the framing of the component that slides changes.

## Main definitions

* `Kirby.slideFraming L i j`: the framings after the component `i` is slid over the component `j`.
-/

open scoped Manifold
open Metric (sphere)

noncomputable section

namespace Kirby

/-- The framings of the oriented framed link `L` in the 3-sphere after the component `i` has been
slid over another component `j`, the band respecting the orientations of both: the component `i`
gets `n_i + n_j + 2 lk(L_i, L_j)` and every other component keeps its framing.  No component is slid
over itself: for `i = j` all framings stay as they are.

See more: gompf-scharlemann-thompson-property-2r p.3
Convention: only the framings after the slide are given, not the slid link, which `Kirby.IsHandleSlideAt` describes; the sign is `+`, the band respecting the orientations that `L` gives the two components; reversing one of them gives `-`; meant for `i ≠ j`, and for `i = j`, where there is no slide, the framings are those of `L`. -/
def slideFraming {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (i j : Fin m) :
    Fin m → ℤ :=
  if i = j then L.framing
  else Function.update L.framing i
    (L.framing i + L.framing j + 2 * L.toLink.sphereLinkingNumber i j)

end Kirby
