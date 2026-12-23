/-
The drawings of a planar arc diagram in the unit disc.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Picture

/-!
# The drawings of a planar arc diagram

A planar arc diagram is drawn in the unit disc, with round holes and embedded arcs.  A drawing acts
on smoothings and on cobordisms embedded in the cylinder over the disc: smoothings are placed into
the holes, and cobordisms into the cylinders over the holes.

## Main definitions

* `BarNatan.PlanarArcDiagram.Drawing D`: the drawings of the planar arc diagram `D`.
* `BarNatan.PlanarArcDiagram.Drawing.cobOp`: the operation of a drawing, a functor.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ} {D : PlanarArcDiagram ι ks k}

/-- A **drawing** of the planar arc diagram `D`: a picture of `D` in the closed unit disc.  The
input discs are round holes in the disc, and the arcs are disjoint embedded curves, which are closed
or join marked points of the circles.  The marked points of a circle are equally spaced, and its
base point is half way between the last and the first of them.

See more: bar-natan-tangles-cobordisms p.22
Convention: a planar arc diagram is known up to planar isotopy, so that it has many drawings; in a drawing the arcs are straight near the circles, so that curves and surfaces fit into the holes. -/
structure PlanarArcDiagram.Drawing (D : PlanarArcDiagram ι ks k) extends ArcPicture ι ks k where
  isCollared : toArcPicture.IsCollared
  exists_isRecord : ∃ c, PlanarArcDiagram.mk c = D ∧ toArcPicture.IsRecord c

/-- The operation of a drawing of a planar arc diagram on smoothings and on cobordisms.  Smoothings
are placed into its holes and joined by its arcs, and cobordisms are placed into the cylinders over
its holes and joined by the vertical strips over its arcs. -/
abbrev PlanarArcDiagram.Drawing.cobOp (P : D.Drawing) :
    (∀ i, DiskCob3 (circlePoints (ks i))) ⥤ DiskCob3 (circlePoints k) :=
  ArcPicture.act P.isCollared

end BarNatan
