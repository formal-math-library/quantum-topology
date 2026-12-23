/-
The figure-eight knot in Euclidean 3-space.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Knot.FigureEightCurve

/-!
# The figure-eight knot

* `Knot.figureEight`: the figure-eight knot, as an explicit parametrized knot in
  `ℝ³ = EuclideanSpace ℝ (Fin 3)`.

A knot `K` in `ℝ³` is a figure-eight knot when `K.IsotopicB Knot.figureEight`, and a knot `K` in
the 3-sphere is one when `K.IsotopicB Knot.figureEight.toSphere`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The figure-eight knot: the knot in `ℝ³` given by
`t ↦ ((2 + cos 2t) cos 3t, (2 + cos 2t) sin 3t, sin 4t)`.  Its projection to the plane `z = 0` is
the diagram with four crossings in which over- and undercrossings alternate along the knot.

See more: thurston-gt3m-notes p.13
Convention: the source draws the knot; here it is the standard closed curve with that diagram. -/
def figureEight : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => figureEightCurve) (fun _ => contDiff_figureEightCurve)
    (fun _ => periodic_figureEightCurve) (fun _ => deriv_figureEightCurve_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, figureEightCurve_injective h⟩)

end Knot
