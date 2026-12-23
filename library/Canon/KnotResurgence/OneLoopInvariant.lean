/-
The one-loop invariant of an ideally triangulated cusped manifold.
-/
import Canon.KnotResurgence.CuspLoop
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Function.Basic

/-!
# The one-loop invariant

The Neumann–Zagier matrices of an ideal triangulation come from the gluing equations: the rows
of as many edges as there are cusps are replaced by the rows of chosen peripheral loops.  With
shapes and a combinatorial flattening they give the one-loop invariant of Dimofte and
Garoufalidis.

## Main definitions

* `TuraevViro.GluedTetrahedra.gluingMatrix`: the exponents of one of the three shape parameters.
* `TuraevViro.GluedTetrahedra.oneLoopInvariant`: the one-loop invariant.
-/

noncomputable section

namespace TuraevViro.GluedTetrahedra

open Matrix

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) {ι : Type*}

/-- The exponents `G`, `G'`, `G''` (`j = 0, 1, 2`) of the parameters `z`, `1/(1 - z)`,
`1 - 1/z` in the gluing equations: the row of `t` belongs to the edge `e t`, except that the row
`r k` belongs to the peripheral loop `L k`. -/
def gluingMatrix (e : T.Tet ≃ T.Edge) (r : ι ↪ T.Tet) (L : ι → T.CuspLoop) (j : Fin 3) :
    Matrix T.Tet T.Tet ℤ :=
  Function.extend r (fun k t => (L k).cornerCount t j) fun i t => (T.edgeCount (e i) t j : ℤ)

open Classical in
/-- The **one-loop invariant** `τ_T` of the shapes `z` and the flattening `f = (f, f', f'')`:
with `A = G - G'` and `B = G'' - G'` the Neumann–Zagier matrices of the edges listed by `e`, the
rows `r k` replaced by those of the peripheral loops `L k`, and `z'' = 1 - 1/z`, it is
`det (B Δ_z⁻¹ + A Δ_z'') z^f'' z''^(-f) / 2`.

Convention: one of the two values `±τ`; `z` is the parameter of the edges `{0,1}`, `{2,3}`; total, the same formula being the default outside the source's domain, that is at shapes that do not solve the gluing and completeness equations, at normal loops that are not simple meridians (`CuspLoop.Represents`), and at integers that are no flattening.

In the source `z` solves the gluing equations (`IsCompleteShape` at the hyperbolic structure),
the loop is an oriented simple closed peripheral curve in general position with the cusp
triangulation, a meridian for a knot complement, one per cusp, and `f` is a combinatorial
flattening along it.  Up to its sign the value depends neither on the pair of edges that has the
parameter `z`, `Checks.OneLoopQuadType.oneLoopInvariant_turn_sq`, nor on the flattening,
`SpineCalculus.OneLoop.oneLoopInvariant_eq_or_eq_neg_of_flattenings`.  With one cusp it depends, up
to its sign, neither on the edge whose row gives way nor on the loop that represents the meridian:
`TuraevViro.GluedTetrahedra.oneLoopInvariant_eq_of_represents`.

See more: dimofte-garoufalidis-quantum-content-gluing p.10
See more: dimofte-garoufalidis-quantum-content-gluing p.4 -/
def oneLoopInvariant (e : T.Tet ≃ T.Edge) (r : ι ↪ T.Tet) (L : ι → T.CuspLoop) (z : T.Tet → ℂ)
    (f : T.Tet → Fin 3 → ℤ) : ℂ :=
  ((T.gluingMatrix e r L 2 - T.gluingMatrix e r L 1).map (Int.cast : ℤ → ℂ) *
        diagonal (fun t => (z t)⁻¹) +
      (T.gluingMatrix e r L 0 - T.gluingMatrix e r L 1).map (Int.cast : ℤ → ℂ) *
        diagonal (fun t => 1 - 1 / z t)).det *
    (∏ t, z t ^ f t 2 * (1 - 1 / z t) ^ (-f t 0)) / 2

end TuraevViro.GluedTetrahedra

end
