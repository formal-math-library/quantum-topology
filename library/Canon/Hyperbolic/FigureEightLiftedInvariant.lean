/-
The lifted Dehn surgery invariant of the hyperbolic structures on the complement of the
figure-eight knot.
-/
import Canon.Hyperbolic.FigureEightSurgery
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The lifted Dehn surgery invariant of the figure-eight knot complement

The hyperbolic structures on the complement of the figure-eight knot that are glued from two
ideal tetrahedra are parametrized by the shapes `z` and `w` of the tetrahedra: complex numbers
with positive imaginary parts subject to the gluing equation, of which `w` determines `z`. For a
structure other than the complete one, the holonomy of the cusp torus lifts to the universal cover
of the complement of the axis that it preserves, where a rotation about the axis has a sign. The
lifted Dehn surgery invariant of the structure is the pair `(μ, λ)` of real numbers for which
`μ` times the lifted holonomy of the meridian plus `λ` times the lifted holonomy of the longitude
is the rotation through `+2 π`; for the complete structure it is `∞`.

## Main definitions

* `FigureEight.liftedDehnSurgeryInvariant z w`: the lifted Dehn surgery invariant of the
  structure with shape parameters `z` and `w`, a point of `ℝ² ∪ {∞}`.
-/

open scoped OnePoint

namespace FigureEight

open Hyperbolic

open scoped Classical in
/-- The lifted Dehn surgery invariant `d̃` of the hyperbolic structure on the complement of the
figure-eight knot that is glued from two ideal tetrahedra with shape parameters `z` and `w`, a
point of `ℝ² ∪ {∞}`. It is the pair `(μ, λ)` of real numbers that is the generalized Dehn surgery
coefficient of the structure: `μ H̃(m) + λ H̃(l) = 2 π i`, the rotation through `+2 π`, for the
lifted holonomies `H̃(m) = log (w (1 - z))` of the meridian and `H̃(l) = 2 log (z (1 - z))` of the
longitude. It is `∞` if there is no such pair, as for the complete structure, where both lifted
holonomies are zero. At shapes with positive imaginary parts the two lifted holonomies are the
sums `log w + log (1 - z)` and `2 log z + 2 log (1 - z)` of logarithms of corner parameters of the
tetrahedra.

See more: thurston-gt3m-notes p.69
See more: thurston-gt3m-notes p.68
See more: thurston-gt3m-notes p.69
Convention: `H̃(m)`, `H̃(l)` are the principal `log (w (1 - z))`, `2 log (z (1 - z))`, zero at the complete structure; the source's domain is the shapes with positive imaginary parts solving the gluing equation, and the same rule, with `∞` where no pair exists, is a default at all other complex `z`, `w`. -/
noncomputable def liftedDehnSurgeryInvariant (z w : ℂ) : OnePoint (ℝ × ℝ) :=
  if h : ∃! d, IsFigureEightDehnSurgeryCoefficient z w d then (h.exists.choose : ℝ × ℝ) else ∞

end FigureEight
