import Canon.CobordismSingularities.Cone
import Canon.CobordismSingularities.FreeBoundaryInclusion
import Canon.CobordismSingularities.Link
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Comparing cones on points with the half-interval

A singularity of codimension `1` has a finite set of framed points as link, and the cone on it is
a 1-morphism.  A span of maps to the bordisms of manifolds with such singularities and to the
framed bordisms with free boundary sends this cone to the standard half-interval up to paths when
one 1-morphism of its apex goes into the component of the first by one leg and into that of the
second by the other.

## Main definitions

* `CobordismSingularities.SendsConeToHalfInterval Y f g`: the span `(f, g)` sends the cone on `Y`
  into the component of the half-interval.
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismProgram

namespace CobordismSingularities

/-- A span of maps `f` to the bordisms of `Y`-manifolds, for a link `Y` of codimension `1` in
dimension `n + 1`, and `g` to the framed bordisms with free boundary sends the cone on `Y` to the
standard half-interval: some 1-morphism of the apex goes by `f` into the component of the cone
and by `g` into the component of the half-interval.

See more: lurie-classification-tft-cobordism-hypothesis p.104
Convention: a single map is the span with f = id; components are the path components π₀ of the space of cells of multi-index (1, 0, …, 0). -/
def SendsConeToHalfInterval {n : ℕ} (Y : Link (n + 1) 0)
    {W : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)} (f : W ⟶ Y.datum.bord)
    (g : W ⟶ freeBoundaryBord n) : Prop :=
  ∃ w : ((W.obj (1 : ℕ)).obj (op (morphismIndex (n + 1) 1))) _⦋0⦌,
    SSet.π₀.mk (((f.app (1 : ℕ)).app (op (morphismIndex (n + 1) 1))).app (op ⦋0⦌) w) =
        SSet.π₀.mk (Y.datum.cone Y.singularLabel) ∧
      SSet.π₀.mk (((g.app (1 : ℕ)).app (op (morphismIndex (n + 1) 1))).app (op ⦋0⦌) w) =
        SSet.π₀.mk (halfIntervalCell n)

end CobordismSingularities
