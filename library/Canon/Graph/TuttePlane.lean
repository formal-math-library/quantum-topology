import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Special points of the Tutte plane

The Tutte polynomial `T(G; x, y)` of a graph is evaluated at points `(a, b)` of the complex
plane of pairs. Jaeger, Vertigan and Welsh single out eight points of that plane, at which
the evaluation is easy although the points lie on no easy curve; they are listed here.
-/

namespace Graph

/-- The eight special points of the Tutte plane: `(1, 1)`, `(-1, -1)`, `(0, -1)`, `(-1, 0)`,
`(i, -i)`, `(-i, i)`, `(j, j²)` and `(j², j)`, where `i` is the imaginary unit and
`j = exp (2 π i / 3)` is a primitive cube root of unity.

See more: ellis-monaghan-merino-tutte p.30 -/
noncomputable def tutteSpecialPoints : Set (ℂ × ℂ) :=
  {(1, 1), (-1, -1), (0, -1), (-1, 0), (Complex.I, -Complex.I), (-Complex.I, Complex.I),
    (Complex.exp (2 * Real.pi * Complex.I / 3), Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2),
    (Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2, Complex.exp (2 * Real.pi * Complex.I / 3))}

end Graph
