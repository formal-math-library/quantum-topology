/-
The Tait number of a knot diagram on a surface.
-/
import Canon.Diagram.Marked

/-!
# The Tait number of a knot diagram on a surface

A knot diagram on a surface `F` is a marked diagram with one component. Its Tait number, or
writhe, `Diagram.MarkedDiagram.taitNumber`, is the sum of the signs of its crossings. A crossing
is a point of `F` through which the curve passes at two different points of the circle; its sign
is read off from the marks at these two points. The Tait number agrees with the Tait number
`Diagram.MarkedDiagram.tait` of the only component of the diagram.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The Tait number, or writhe, of a knot diagram `D` on the surface `F`: the sum of the signs
of the crossings of `D`. The sign of a crossing is `1` when the marked corner lies between the two
half-branches that leave the crossing or between the two that arrive at it, and `-1` when it lies
between a half-branch that leaves and one that arrives. Running through the knot in the other
direction exchanges leaving and arriving at every crossing, so no direction has to be chosen.
The marked corner records which strand passes over in the oriented `I`-bundle `M` over `F`: the
orientation of `F` near the crossing that together with the fibre vector `n` gives the orientation
of `M` is the one seen from the tip of `n`. The sum is over all points of `F`; it is `0` by default
if infinitely many points are crossings, which does not happen on a Hausdorff surface.

See more: przytycki-fundamentals-kbsm p.12
See more: przytycki-skein-modules-handbook p.30
See more: przytycki-fundamentals-kbsm p.12
See more: przytycki-skein-modules-handbook p.30
Convention: the marked corner is the one swept as the over-strand turns counterclockwise onto the under-strand, seen from the tip of `n`, so `(t_o, t_u, n)` is positive exactly when both half-branches bounding it leave or both arrive; default `0` for infinitely many crossings (never if `F` is Hausdorff). -/
noncomputable def taitNumber (D : MarkedDiagram J F 1) : ℤ :=
  open Classical in
  ∑ᶠ x : F,
    if ∃ s t, D 0 s = x ∧ D 0 t = x ∧ ¬ SameParam (0 : Fin 1) 0 s t ∧
        (D.IsAhead 0 s ↔ D.IsAhead 0 t) then 1
    else if ∃ s t, D 0 s = x ∧ D 0 t = x ∧ ¬ SameParam (0 : Fin 1) 0 s t then -1
    else 0

end MarkedDiagram

end Diagram
