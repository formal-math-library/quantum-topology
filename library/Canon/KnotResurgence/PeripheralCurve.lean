/-
Peripheral simple closed curves as cusp loops.
-/
import Canon.ThreeDIndex.CuspTriangulation

/-!
# Peripheral simple closed curves

The equations and indices of an ideal triangulation are read along a peripheral simple closed curve
in general position with the triangulation of the cusp torus, such as a meridian of a knot.  A cusp
loop records such a curve when it has a simple realisation that bounds nothing on the cusp.

## Main definitions

* `TuraevViro.GluedTetrahedra.CuspLoop.IsPeripheralCurve`: loops of peripheral simple closed
  curves.
-/

noncomputable section

open Finset

namespace TuraevViro.GluedTetrahedra.CuspLoop

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (L : T.CuspLoop)

open Classical in
/-- The flux of the loop: at the side of the truncation triangle at `a` of `t` in the face opposite
to `b`, the number of times it leaves the triangle there less the number of times it enters. -/
def flux (t : T.Tet) (a b : Fin 4) : ℤ :=
  ∑ i, ((if (L.step i).1 = t ∧ (L.step i).2 0 = a ∧ (L.step i).2 3 = b then 1 else 0) -
    if (L.step i).1 = t ∧ (L.step i).2 0 = a ∧ (L.step i).2 2 = b then 1 else 0)

/-- The loop is that of a **peripheral simple closed curve**: a closed curve on the cusp without
self-intersections, in general position with the triangulation, that is not null-homologous there.
If the cusps are tori, these are the loops with a simple curve that bounds no chain of the boundary:
`TuraevViro.GluedTetrahedra.CuspLoop.isPeripheralCurve_iff_not_bounds`. Equally they are the loops
that represent the simple closed curves of the boundary that are not null-homotopic there
(`TuraevViro.GluedTetrahedra.CuspLoop.isPeripheralCurve_iff_represents`), and each such curve has
one (`TuraevViro.GluedTetrahedra.exists_cuspLoop_represents`).

See more: dimofte-garoufalidis-quantum-content-gluing p.10
See more: ghrs-1-efficient-triangulations p.20
Convention: on a torus a simple closed curve is essential exactly when it is not null-homologous, here in the homology of the cusp triangulations; meant for oriented ideal triangulations; for a knot complement the source takes a meridian (`Knot.Tube.IsMeridianLoop`). -/
def IsPeripheralCurve : Prop :=
  (∃ (x : M) (γ : Path x x), L.IsSimpleRealization γ) ∧ L.flux ∉ T.peripheralBoundaries

end TuraevViro.GluedTetrahedra.CuspLoop

end
