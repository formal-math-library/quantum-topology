/-
The Conway knot is not slice: statements.
-/
import Canon.Kirby.ZeroTrace
import Canon.Knot.ConwayKnot
import Canon.Knot.RasmussenInvariant
import Canon.Knot.SliceKnot
import Canon.Knot.SphereMirror
import Canon.Manifold.OrientedDiffeomorphic

/-!
# The Conway knot is not slice

Piccirillo's two statements about the Conway knot: it shares its 0-trace with a knot of nonzero
Rasmussen invariant, and it is not smoothly slice.
-/

open scoped Manifold ContDiff

namespace Knot

/-- **A companion of the Conway knot with the same 0-trace.**  For the Conway knot `C` there is a
knot `K'` with `s(K') ≠ 0` such that some 0-trace of `K'` is diffeomorphic to some 0-trace of `C`
by a map preserving the orientations that extend the one of the ball.  The invariant `s` is zero
on `C`, on its mirror image and on its reverse, and so `K'` is isotopic to none of the three.

Catalogue: qt-thm-w-the-conway-knot-and-a-companion-knot-k-have-diff -/
theorem conwayKnot_exists_trace_companion :
    ∀ C : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, IsConwayKnot C →
      (rasmussenInvariant C = 0 ∧ rasmussenInvariant C.sphereMirror = 0 ∧
        rasmussenInvariant C.reverse = 0) ∧
      ∃ K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        rasmussenInvariant K' ≠ 0 ∧
        ¬ K'.IsotopicB C ∧ ¬ K'.IsotopicB C.sphereMirror ∧ ¬ K'.IsotopicB C.reverse ∧
        ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
          (_ : IsManifold (𝓡∂ 4) ∞ W) (o : Manifold.Orientation (𝓡∂ 4) W)
          (W' : Type) (_ : TopologicalSpace W') (_ : ChartedSpace (EuclideanHalfSpace 4) W')
          (_ : IsManifold (𝓡∂ 4) ∞ W') (o' : Manifold.Orientation (𝓡∂ 4) W'),
          Kirby.IsZeroTrace K' W o ∧ Kirby.IsZeroTrace C W' o' ∧ o.Diffeomorphic o' :=
  sorry

/-- **The Conway knot is not smoothly slice.**  It bounds no smooth disc properly embedded in the
4-ball, and neither does its mirror image.

Catalogue: qt-thm-w-the-conway-knot-is-not-smoothly-slice
First proved or stated (we believe): Piccirillo (2020), The Conway knot is not slice. -/
theorem conwayKnot_not_isSlice :
    ∀ C : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsConwayKnot C ∨ IsConwayKnot C.sphereMirror → ¬ IsSlice C :=
  sorry

end Knot
