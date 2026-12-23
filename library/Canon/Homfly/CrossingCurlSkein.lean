/-
The framed Homfly skein of a plane surface by the crossing and curl relations alone.
-/
import Canon.Homfly.ClosedSkein

/-!
# The skein of the crossing and curl relations

Aiston and Morton define the skein of a surface `F` with a set of distinguished boundary points,
possibly empty, by two local relations, for a crossing and for a curl, and note that a
null-homotopic circle then counts `(v⁻¹ - v) / z`. That follows beside a diagram which has a
strand, but not for the circle alone. This file has the module of the two relations as it stands,
so without distinguished points the empty diagram spans a free summand of it.
`Homfly.SurfaceSkein` is its quotient by the relations of the circles, and so, without
distinguished points, is `Homfly.ClosedSkein`.

## Main definitions

* `Homfly.CrossingCurlSkein F x v z Qin Qout`: the module with the inputs `Qin` and the outputs
  `Qout`; `Homfly.CrossingCurlSkein F x v z` is the one without distinguished points.
* `Homfly.CrossingCurlSkein.mk`: the class of a framed tangle.
-/

noncomputable section

namespace Homfly

variable {R : Type*} [CommRing R]

/-- The skein of `F` with the distinguished inputs `Qin` and outputs `Qout`, both empty unless
given: the module of the linear combinations of framed oriented tangles in `F × ℝ` up to isotopy
with fixed ends, with arcs that run from all of `Qin` to all of `Qout`, any number of closed
curves and vertical parallel at the ends, modulo the crossing relation
`x⁻¹ D₊ - x D₋ = z D₀` and the curl relation `D = x v⁻¹ D'`, where `D'` is `D` with one positive
curl removed. Without distinguished points these are framed oriented links, the empty one
included.

These two are all the relations. Over a connected surface with its distinguished points on the
boundary they give a null-homotopic circle beside any diagram that has a point the value
`(v⁻¹ - v) / z`, by `Homfly.CrossingCurlSkeinSanity.circle_beside_nonempty`, so with distinguished
points the module is `Homfly.SurfaceSkein`. For the circle alone, where Aiston and Morton claim it
too, the value is a normalisation apart: with it, for invertible `z`, every diagram `D` of the plane
is `X(D)` times the empty one, by `Homfly.CrossingCurlSkeinSanity.plane_normalised`. Results that
need the circle alone use `Homfly.ClosedSkein`, where its value is imposed.

See more: aiston-morton-idempotents-hecke p.3
See more: aiston-morton-idempotents-hecke p.4
See more: morton-manchon-geometrical-relations-plethysms p.4
Convention: exactly the two relations (Fig. 2); the circle value (Fig. 3), claimed for every D, follows only beside a strand, so ∅ spans a free summand; diagrams up to R II, III: framed tangles in F×ℝ, ends at height 0; inputs, outputs any sets in ℂ, as F is (sources: on ∂F), default none; x, v units, z any. -/
def CrossingCurlSkein (F : Set ℂ) (x v : Rˣ) (z : R) (Qin : Set ℂ := ∅) (Qout : Set ℂ := ∅) :
    Type _ :=
  (Quot (FramedCurves.Isotopic (IsSurfaceTangle F Qin Qout)) →₀ R) ⧸
    Submodule.span R (skeinRelators (thickening F) (IsSurfaceTangle F Qin Qout) x v z)
deriving AddCommGroup, Module R

/-- The class of a framed tangle from the inputs to the outputs, or of a framed link where there
are no distinguished points: the combination with the one coefficient `1`. Isotopic tangles have
one class. Over a plane surface the skein of framed links is that of the diagrams in it
(`Homfly.exists_diagramSkein_equiv`).

See more: aiston-morton-idempotents-hecke p.4
Convention: a diagram with its blackboard parallel enters through the framed tangle it presents; as only the two relations are imposed, the classes of the empty diagram and of a circle alone stay independent, though Aiston–Morton claim the circle value for every D. -/
def CrossingCurlSkein.mk {F Qin Qout : Set ℂ} (x v : Rˣ) (z : R)
    (L : {L // IsSurfaceTangle F Qin Qout L}) : CrossingCurlSkein F x v z Qin Qout :=
  Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L) 1)

end Homfly
