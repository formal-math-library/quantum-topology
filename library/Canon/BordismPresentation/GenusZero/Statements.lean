/-
Connectivity of the markings of a surface of genus zero under the elementary moves.
-/
import Canon.BordismPresentation.GenusZero
import Canon.Surface.Basic

/-!
# The Lego game in genus zero

* `BordismPresentation.genusZero_markings_connected`: twist, braiding and fusion moves connect
  all markings with standard seams of a surface of genus zero with at least three boundary
  circles.
-/

open scoped Manifold ContDiff
open Surface

namespace BordismPresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- **Genus zero markings are connected.**  Let `X` be a compact connected oriented surface of
genus `0` with `n ≥ 3` boundary circles and one marked point on each.  Its vertices are the
markings with standard seams, up to isotopy fixing the boundary pointwise; two different ones are
adjacent when a twist about a curve of the marking or about a curve parallel to the boundary, a
braiding in one pair of pants, or a fusion in the union of two adjacent pairs of pants leads from
one to the other, in either direction.  This graph is connected: it has a vertex, and any two
vertices are joined by a path.

Catalogue: qt-thm-w-step-genus-zero-lego-connectivity
See more: bakalov-kirillov-lego-teichmuller-game p.17
Convention: the model pants are scaled to radius `2` and the four-holed model to radius `4`, the fusion circles being `|z ± 1| = 2`, isotopic relative to the distinguished points and the real axis to the scaled circles of the text. -/
theorem genusZero_markings_connected (X : ESurface I S) {n : ℕ} (hS : IsOfType S 0 n 0)
    (hn : 3 ≤ n) :
    (planarMoveGraph X).Connected :=
  sorry

end BordismPresentation
