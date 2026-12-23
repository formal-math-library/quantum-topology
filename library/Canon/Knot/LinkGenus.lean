/-
The genus of an oriented link in Euclidean 3-space.
-/
import Canon.Knot.SeifertMatrix

/-!
# The genus of an oriented link

An oriented link bounds compact connected oriented surfaces that induce on each of its components
the given direction.  The least genus of such a surface is the genus of the link.  For a knot it is
the genus `Knot.genus`, since the one boundary circle puts no condition on the orientation.  For
several components the directions matter: reversing some of them changes the surfaces that may be
used.

## Main definition

* `Knot.Link.genus L`: the genus of the oriented link `L`.
-/

open scoped Manifold

namespace Knot

/-- The **genus** of the oriented link `L`: the least `g` such that some Seifert surface of `L`, a
compact connected oriented surface whose oriented boundary is `L`
(`Knot.IsSeifertMatrix.IsOrientedSurface`), has genus `g`, that is, is homeomorphic to the closed
surface of genus `g` with one open disc removed for each component of `L`.

See more: kindred-simple-proof-crowell p.3
Convention: the link and its surfaces lie in `ℝ³`, the 3-sphere minus a point; the source treats knots, and a link with several components is measured by connected surfaces; the value is `0` if there is no surface. -/
noncomputable def Link.genus {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : ℕ :=
  sInf {g | ∃ F ν, IsSeifertMatrix.IsOrientedSurface L F ν ∧ Surface.IsOfType F g n 0}

end Knot
