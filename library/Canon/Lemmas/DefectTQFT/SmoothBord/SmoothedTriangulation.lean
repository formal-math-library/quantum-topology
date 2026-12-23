/-
Triangulations with smoothed barycentric coordinates.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedBordism

/-!
# Triangulations with smoothed coordinates

An ordered triangulation of a closed oriented manifold with smoothed barycentric coordinates has a
dual with smooth strata. A triangulated bordism has smoothed coordinates which are those of its ends
along the collars, so its dual is a bordism between theirs.

## Main definitions

* `DefectTQFT.SmoothedTriangulation X`: ordered triangulations with smoothed coordinates.
* `DefectTQFT.SmoothedBordism W s t`: triangulated bordisms with smoothed coordinates.
-/

open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT

variable {m : ℕ}

/-- The error that smoothed coordinates may have in manifolds of dimension at most `m + 1`: less
than a quarter of each of `m + 2` equal coordinates. -/
def smoothingError (m : ℕ) : ℝ := 1 / (4 * (m + 2))

/-- An ordered triangulation of a closed oriented manifold with smoothed barycentric coordinates. -/
structure SmoothedTriangulation (X : BordismB.ClosedOrientedManifold m) extends
    OrderedTriangulation X where
  /-- The smoothed coordinates. -/
  coord : X.carrier → Fin toTriangulation.numVertices → ℝ
  isSmoothed : toTriangulation.IsSmoothed (𝓡 m) (smoothingError m) coord

variable {X Y : BordismB.ClosedOrientedManifold m}

/-- An ordered triangulation of a bordism with smoothed barycentric coordinates, which restrict to
given ones at the ends. -/
structure SmoothedBordism (W : BordismB X Y) (s : SmoothedTriangulation X)
    (t : SmoothedTriangulation Y) extends
    BordismTriangulation W s.toOrderedTriangulation t.toOrderedTriangulation where
  /-- The smoothed coordinates. -/
  coord : W.carrier → Fin toTriangulation.numVertices → ℝ
  isSmoothed : toBordismTriangulation.IsSmoothed (smoothingError m) s.coord t.coord coord

end DefectTQFT

end
