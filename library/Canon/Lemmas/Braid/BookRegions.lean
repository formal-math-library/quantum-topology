/-
The regions of space and of the page that cut the complement of a closed braid in the 3-sphere
into contractible pieces.
-/
import Canon.Lemmas.Braid.ClosedBraidGluing
import Canon.Knot.Stereographic

/-!
# The regions of a closed braid complement near the axis and far away

The complement of a closed braid on `n` strands in the 3-sphere is covered by the two charts of
the product of the page and a circle (`Braid.Straighten.wordChart`, `Braid.Straighten.seamChart`),
the tube around the axis (`Braid.Straighten.axisTube`) and a cap around the pole of the sphere.
The tube and the cap meet in the two ends of the tube. This file names these regions, and the
parts of the page that the charts carry to them.

## Main definitions

* `Braid.Straighten.pageFar n`: the points of the page at distance more than `n + 2` from the
  point `n` of the axis.
* `Braid.Straighten.pageEndUpper n`, `Braid.Straighten.pageEndLower n`: the two parts of the
  collar of the page that are far away.
* `Braid.Straighten.farRegion n`: the points of space at distance more than `n + 2` from the
  origin.
* `Braid.Straighten.upperEnd n`, `Braid.Straighten.lowerEnd n`: the two ends of the tube around
  the axis.
* `Knot.sphereLift C P`: the image of a set `P` of space in the complement of the image of a
  set `C` in the 3-sphere.
* `Knot.sphereCap C R`: the cap around the pole of the 3-sphere, in the complement of the image
  of `C`, whose points other than the pole are the images of the points of space at distance
  more than `R` from the origin.
-/

open Set Metric

namespace Knot

/-- The subset of the complement, in the 3-sphere, of the image of a set `C` of space that
consists of the images of the points of a set `P` of space under the inverse stereographic
projection. -/
def sphereLift (C P : Set (EuclideanSpace ℝ (Fin 3))) :
    Set ↥((stereoInv '' C)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  Subtype.val ⁻¹' (stereoInv '' P)

/-- The cap around the pole of the 3-sphere, as a subset of the complement of the image of a set
`C` of space: its points are the pole and the images of the points of space at distance more
than `R` from the origin. -/
def sphereCap (C : Set (EuclideanSpace ℝ (Fin 3))) (R : ℝ) :
    Set ↥((stereoInv '' C)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  Subtype.val ⁻¹' (stereoInv '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ

end Knot

namespace Braid

namespace Straighten

/-- The far part of the page: its points at distance more than `n + 2` from the point `n` of
the axis, which no twist moves. The winding map carries them to the points of space at distance
more than `n + 2` from the origin. -/
def pageFar (n : ℕ) : Set ↥(page n) :=
  {q | (n : ℝ) + 2 < ‖(q : ℂ) - n‖}

/-- The part of the page that the winding map carries to the upper end of the tube around the
axis: the far points of the collar with negative imaginary part. -/
def pageEndUpper (n : ℕ) : Set ↥(page n) :=
  pageCollar n ∩ pageFar n ∩ {q | (q : ℂ).im < 0}

/-- The part of the page that the winding map carries to the lower end of the tube around the
axis: the far points of the collar with positive imaginary part. -/
def pageEndLower (n : ℕ) : Set ↥(page n) :=
  pageCollar n ∩ pageFar n ∩ {q | 0 < (q : ℂ).im}

/-- The points of space at distance more than `n + 2` from the origin; the closed braids on `n`
strands do not meet this region. -/
def farRegion (n : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (n : ℝ) + 2 < ‖x‖}

/-- The upper end of the tube around the axis: its points of positive height at distance more
than `n + 2` from the origin. -/
def upperEnd (n : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  axisTube ∩ farRegion n ∩ {x | 0 < x 2}

/-- The lower end of the tube around the axis: its points of negative height at distance more
than `n + 2` from the origin. -/
def lowerEnd (n : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  axisTube ∩ farRegion n ∩ {x | x 2 < 0}

end Straighten

end Braid
