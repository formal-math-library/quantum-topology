/-
The orientation of a marked surface without its marked points.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Links2.Proofs.MarkedSurface.PuncturedBordered
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# The orientation of a marked surface without its marked points

## Main results

* `Canon.MarkedSurface.restrictOpens_punctured`
-/

open scoped Manifold

namespace Canon.MarkedSurface

/-- The surface without its marked points has the orientation of an open subset. -/
theorem restrictOpens_punctured (S : MarkedSurface) :
    (_root_.Manifold.Orientation.ofOther S.orientation).restrictOpens S.punctured =
      _root_.Manifold.Orientation.ofOther S.puncturedOrientation :=
  ((_root_.Manifold.Orientation.ofOther S.orientation).restrictOpens_preserves S.punctured).eq_left
    ((_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).2
      (S.orientation.isOrientationPreserving_restrict S.punctured))

end Canon.MarkedSurface
