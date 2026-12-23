/-
The framed Homfly skein of a surface in the plane without marked points, with the value of a
trivial circle.
-/
import Canon.Homfly.SurfaceSkein
import Canon.Knot.Standard

/-!
# The framed Homfly skein of link diagrams in a plane surface

For a surface `F` in the plane without marked points the skein consists of combinations of framed
oriented links in the thickened surface. Next to the crossing relation and the curl relation of
`Homfly.SurfaceSkein` it has the relation that removes a small trivial circle, also from the
diagram that consists of this circle alone.

## Main definitions

* `Homfly.ClosedLink F`: framed oriented links in the thickened surface.
* `Homfly.circleRelators F x v z`: the relations of the trivial circles.
* `Homfly.ClosedSkein F x v z`: the skein.
-/

noncomputable section

namespace Homfly

open Set

/-- The framed oriented links in the thickened interior of the subset `F` of the plane: finitely
many smooth disjoint embedded closed curves, each with a field that is nowhere tangent to it and
gives the parallel. A diagram in `F` stands for such a link, with the vertical field.

See more: aiston-morton-idempotents-hecke p.3
Convention: the diagrams without distinguished points, up to Reidemeister II and III, are taken as framed links over the interior of F; the curves have period 1; isotopy is imposed in the skein. -/
abbrev ClosedLink (F : Set ℂ) : Type :=
  {L // IsSurfaceTangle F ∅ ∅ L}

/-- The empty diagram in `F`: the framed link without components. It stands for the unit of the
skein of the annulus and has the value `1` in the plane.

See more: aiston-morton-idempotents-hecke p.3
Convention: it is a framed link over every subset of the plane. -/
def ClosedLink.empty (F : Set ℂ) : ClosedLink F :=
  ⟨⟨0, 0, Fin.elim0, Fin.elim0⟩, fun i => i.elim0, fun j => j.elim0, fun i => i.elim0,
    fun j => j.elim0, fun i => i.elim0, fun i => i.elim0, fun j => j.elim0, by simp, by simp,
    fun i => i.elim0⟩

/-- The framed curves of a link. -/
abbrev ClosedLink.curves {F : Set ℂ} (L : ClosedLink F) : FramedCurves :=
  L.1

/-- The unit circle of the plane at height `0`, run counterclockwise, with the blackboard
framing. -/
def trivialCircle :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  framedPointsOn (Knot.unknot 0) (fun _ => vertical) univ

variable {R : Type*} [CommRing R]

/-- The relations of the trivial circles in the region over `F`: `(v⁻¹ - v) D - z (D ⊔ O)`, where
in some oriented coordinate cube the link `D` has no point and the link `D ⊔ O` shows the
trivial circle, the two being equal outside the cube. -/
def circleRelators (F : Set ℂ) (v : Rˣ) (z : R) :
    Set (Quot (α := ClosedLink F) (FramedCurves.Isotopic _) →₀ R) :=
  {w | ∃ (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (T T' : ClosedLink F), IsChartIn (thickening F) φ ∧
      ShowsPicture φ ∅ T ∧ ShowsPicture φ trivialCircle T' ∧ AgreeOff φ T T' ∧
      w = Finsupp.single (Quot.mk _ T) ((↑v⁻¹ : R) - v) - Finsupp.single (Quot.mk _ T') z}

/-- The framed Homfly skein `S(F)` of a surface `F` in the plane without marked points, such as
the plane, a disc or an annulus: combinations of framed oriented links in `F × ℝ` up to isotopy,
with the blackboard framing for a diagram in `F`, modulo the crossing relation
`x⁻¹ L₊ - x L₋ = z L₀`, the relation that a positive curl is the scalar `x v⁻¹`, and the relation
`z (D ⊔ O) = (v⁻¹ - v) D` for a null-homotopic circle `O` without crossings beside any diagram
`D`, the empty one included. For invertible `z` the circle is the scalar `(v⁻¹ - v) / z`.

See more: aiston-morton-idempotents-hecke p.3
See more: aiston-morton-idempotents-hecke p.4
See more: lukac-idempotents-hecke-algebra p.4
Convention: diagrams up to Reidemeister II, III stand for framed links in F × ℝ; each relation holds in every oriented coordinate cube over the interior of F; the circle relation, cleared of z, also beside the empty diagram; F is any subset of ℂ (sources: planar surfaces); x, v units, z any element of the ring. -/
def ClosedSkein (F : Set ℂ) (x v : Rˣ) (z : R) : Type _ :=
  (Quot (α := ClosedLink F) (FramedCurves.Isotopic _) →₀ R) ⧸
    Submodule.span R (skeinRelators (thickening F) _ x v z ∪ circleRelators F v z)
deriving AddCommGroup, Module R

/-- The element of `S(F)` that a framed link over `F` represents, the combination with the one
coefficient `1`; isotopic links represent one element.

See more: aiston-morton-idempotents-hecke p.4
Convention: the class is taken of the framed link that a diagram presents. -/
def ClosedSkein.mk {F : Set ℂ} (x v : Rˣ) (z : R) (L : ClosedLink F) : ClosedSkein F x v z :=
  Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L) 1)

end Homfly
