/-
Sites of handleslides of circles on a surface, and the slid circle.
-/
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold3.PointedHeegaardDiagram
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Handleslide sites

A site of a slide of one circle over another is a neighbourhood of both circles and of an arc
between them, seen as the image of a periodic planar domain: two half planes joined by narrow
bridges over the integers.  The slid circle is the band sum, through the bridge, of parallels of
the two circles; the three circles bound a pair of pants.

## Main definitions

* `Export.IsSlideSite o α β X src over r f`: `f` is a site of a slide of `β src` over `β over`.
* `Export.IsSlidSystem o α β X src over r f α' β'`: `f` is such a site and the second pair is the
  first with the slid circle.
-/

open Set Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace Export

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {ι κ : Type*}

/-- The half planes `y < 1` and `2 < y` joined by the strips of half width `r` over the integers. -/
def slideDomain (r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | q 1 < 1 ∨ 2 < q 1 ∨ ∃ n : ℤ, |q 0 - n| < r}

/-- The map `f` of the plane is an *admissible site* for sliding the circle `β src` over the circle
`β over`, avoiding the marked points `X`: on the domain of half width `r` it is a smooth,
orientation preserving map of period `1` in `x`, injective up to the period, and free of marked
points; the lines `y = 0` and `y = 3` are the two circles and nothing else of `β` is met.  The
circles `α` are in general position: they cross either half plane in vertical lines, none of them
within `r` of a bridge, and may cross a bridge in lines `y = c`, transversally to the slid circle.
The third boundary of the pair of pants is the slid circle, given by `Export.IsSlidSystem`.

See more: sarkar-wang-algorithm-heegaard-floer p.3
Convention: the pair of pants avoids a set `X` of marked points, the basepoints and any further ones, and is given by this model: a collar of each circle and a bridge between them, of half width at most 1/8 of the period; circles α are in general position with it, as straight lines across a collar off the bridge ends or straight lines across the bridge. -/
structure IsSlideSite (o : Manifold.Orientation (𝓡 2) S) (α : ι → Circle → S)
    (β : κ → Circle → S) (X : Set S) (src over : κ) (r : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → S) : Prop where
  /-- Two different circles are concerned. -/
  ne : src ≠ over
  /-- The bridge has positive width. -/
  width_pos : 0 < r
  /-- The bridge is narrow. -/
  width_le : r ≤ 1 / 8
  /-- The map is smooth on the domain. -/
  contMDiffAt : ∀ q ∈ slideDomain r, ContMDiffAt (𝓡 2) (𝓡 2) ∞ f q
  /-- The map has period one. -/
  periodic : ∀ x y : ℝ, f !₂[x + 1, y] = f !₂[x, y]
  /-- The map is injective up to the period. -/
  injective_mod : ∀ p ∈ slideDomain r, ∀ q ∈ slideDomain r, f p = f q →
    p 1 = q 1 ∧ ∃ n : ℤ, q 0 = p 0 + n
  /-- The map is a local diffeomorphism preserving orientation. -/
  preservesAt : ∀ q ∈ slideDomain r, (Manifold.Orientation.euclidean 2).PreservesAt o f q
  /-- The site has no marked point. -/
  disjoint : Disjoint (f '' slideDomain r) X
  /-- The circles `α` are vertical lines of the half planes and horizontal lines of the bridges. -/
  mem_alpha_iff : ∀ q ∈ slideDomain r, f q ∈ circleSet α ↔
    (q 1 < 1 ∧ f !₂[q 0, 0] ∈ circleSet α) ∨ (2 < q 1 ∧ f !₂[q 0, 3] ∈ circleSet α) ∨
      (q 1 ∈ Icc 1 2 ∧ f !₂[0, q 1] ∈ circleSet α)
  /-- The circles `α` miss the ends of the bridge. -/
  notMem_alpha : ∀ x : ℝ, |x| < r → f !₂[x, 0] ∉ circleSet α ∧ f !₂[x, 3] ∉ circleSet α
  /-- The circles `β` are the lines `y = 0` and `y = 3`. -/
  mem_beta_iff : ∀ q ∈ slideDomain r, f q ∈ circleSet β ↔ q 1 = 0 ∨ q 1 = 3
  /-- The line `y = 0` is the circle slid. -/
  range_src : (range fun x : ℝ => f !₂[x, 0]) = range (β src)
  /-- The line `y = 3` is the circle slid over. -/
  range_over : (range fun x : ℝ => f !₂[x, 3]) = range (β over)

/-- The model of the slid circle in the domain of half width `r`: once round the line `y = 5/2`
and back along `y = 1/2`, crossing between them in the bridges at both ends. -/
def slideLoop (r s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[1 / 2 - (1 / 2 - r / 4) * Real.cos s,
    1 / 2 + 2 * Real.smoothTransition (2 * Real.sin s / r + 1 / 2)]

/-- The circles `α'`, `β'` are the *slid system* of `α`, `β`: the map `f` is a site avoiding `X`
for sliding `β src` over `β over`, all circles are kept but `β src`, and in its place stands the
image of the model loop.  That loop runs in the site along parallels of the circle it replaces and
of the circle slid over, on the side of the bridge, so it meets no marked point and no circle of
`β` and bounds a pair of pants with the two circles: the slide is a handleslide
(`Manifold3.IsCircleHandleslide`).  Not every handleslide has this form.  In general the new circle
is any curve that bounds such a pair of pants, and the circles `α` may cross the pants in any way.

See more: sarkar-wang-algorithm-heegaard-floer p.3
Convention: the third boundary of the pair of pants is one fixed loop, the band sum of the parallels y = 1/2 and y = 5/2 of the two circles through the bridge; only the images of the circles matter; this narrows the source, whose handleslides use any curve that bounds a pair of pants, however `α` crosses it. -/
structure IsSlidSystem (o : Manifold.Orientation (𝓡 2) S) (α : ι → Circle → S)
    (β : κ → Circle → S) (X : Set S) (src over : κ) (r : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → S) (α' : ι → Circle → S) (β' : κ → Circle → S) :
    Prop where
  /-- The map is a site of the slide. -/
  site : IsSlideSite o α β X src over r f
  /-- The circles `α` are kept. -/
  range_alpha : ∀ i, range (α' i) = range (α i)
  /-- The other circles of `β` are kept. -/
  range_beta : ∀ i, i ≠ src → range (β' i) = range (β i)
  /-- The circle slid is replaced by the loop. -/
  range_slid : range (β' src) = range fun s : ℝ => f (slideLoop r s)

end Export
