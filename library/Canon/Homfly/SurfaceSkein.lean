/-
The framed Homfly skein of a planar surface with distinguished boundary points, after Aiston and
Morton, Idempotents of Hecke algebras of type A, section 2.
-/
import Canon.Homfly.BallSkein
import Canon.Knot.Standard
import Canon.Knot.SurfaceWiring

/-!
# The framed Homfly skein of a planar surface

A diagram in a planar surface `F` stands for a framed tangle in the thickened surface `F × ℝ`
whose parallel is vertical at the ends, and two diagrams that differ by Reidemeister moves of the
second and third type stand for isotopic tangles. The skein of `F` is built from these tangles by
the crossing and curl relations of the skein of a ball and by the relation that removes a
null-homotopic circle. The first two imply the third beside every diagram but the empty one, so
the third matters where there are no marked points: in the plane the empty diagram generates.

## Main definitions

* `Homfly.IsSurfaceTangle F Qin Qout`: the framed tangles in the thickened surface.
* `Homfly.loopRelators U Adm v z`: the relations of the trivial loops.
* `Homfly.SurfaceSkein`: the framed Homfly skein `S(F)`.
* `Homfly.SurfaceSkein.mk`: the class of a tangle in `S(F)`.
-/

noncomputable section

namespace Homfly

open Set
open scoped ContDiff

/-- The point of the plane below the point `p` of three-space. -/
def shadow (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨p 0, p 1⟩

/-- The point of height `0` of three-space over the point `w` of the plane. -/
def onPlane (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[w.re, w.im, 0]

/-- The thickened interior of the subset `F` of the plane: the points of three-space over interior
points of `F`. -/
def thickening (F : Set ℂ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  shadow ⁻¹' interior F

/-- The framed curves `L` form a framed tangle in the thickened surface `F × ℝ` with the inputs
`Qin` and the outputs `Qout`: the arcs and closed curves are smooth, immersed, embedded and
disjoint, with fields that are nowhere tangent; the arcs begin exactly at the inputs and end
exactly at the outputs, drawn at height `0`, with vertical parallel there; every other point of
the curves lies over the interior of `F`. -/
def IsSurfaceTangle (F Qin Qout : Set ℂ) (L : FramedCurves) : Prop :=
  (∀ i, ContDiff ℝ ∞ (L.2.2.1 i).1 ∧ ContDiff ℝ ∞ (L.2.2.1 i).2 ∧
    ∀ t ∈ Icc (0 : ℝ) 1, deriv (L.2.2.1 i).1 t ≠ 0 ∧
      ∀ a : ℝ, (L.2.2.1 i).2 t ≠ a • deriv (L.2.2.1 i).1 t) ∧
  (∀ j, ContDiff ℝ ∞ (L.2.2.2 j).1 ∧ ContDiff ℝ ∞ (L.2.2.2 j).2 ∧
    Function.Periodic (L.2.2.2 j).1 1 ∧ Function.Periodic (L.2.2.2 j).2 1 ∧
    ∀ t, deriv (L.2.2.2 j).1 t ≠ 0 ∧ ∀ a : ℝ, (L.2.2.2 j).2 t ≠ a • deriv (L.2.2.2 j).1 t) ∧
  (∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    (L.2.2.1 i).1 t = (L.2.2.1 i').1 t' → i = i' ∧ t = t') ∧
  (∀ j j', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1,
    (L.2.2.2 j).1 t = (L.2.2.2 j').1 t' → j = j' ∧ t = t') ∧
  (∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t', (L.2.2.1 i).1 t ≠ (L.2.2.2 j).1 t') ∧
  (∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, (L.2.2.1 i).1 t ∈ thickening F) ∧
  (∀ j t, (L.2.2.2 j).1 t ∈ thickening F) ∧
  range (fun i => (L.2.2.1 i).1 0) = onPlane '' Qin ∧
  range (fun i => (L.2.2.1 i).1 1) = onPlane '' Qout ∧
  ∀ i, (L.2.2.1 i).2 0 = vertical ∧ (L.2.2.1 i).2 1 = vertical

variable {R : Type*} [CommRing R]

/-- The relations of the trivial loops in the region `U`: `(v⁻¹ - v) D - z (D ⊔ O)`, where in some
oriented coordinate cube of `U` the admissible curves `D` have no point and `D ⊔ O` shows the unit
circle of the horizontal plane with vertical parallel, the two being equal outside the cube. -/
def loopRelators (U : Set (EuclideanSpace ℝ (Fin 3))) (Adm : FramedCurves → Prop) (v : Rˣ) (z : R) :
    Set (Quot (FramedCurves.Isotopic Adm) →₀ R) :=
  {w | ∃ (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (T T' : {L // Adm L}),
      IsChartIn U φ ∧ ShowsPicture φ ∅ T ∧
      ShowsPicture φ (framedPointsOn (Knot.unknot 0) (fun _ => vertical) univ) T' ∧
      AgreeOff φ T T' ∧
      w = Finsupp.single (Quot.mk _ T) ((↑v⁻¹ : R) - v) - Finsupp.single (Quot.mk _ T') z}

/-- The framed Homfly skein `S(F)` of a planar surface `F`, a subset of the plane that is a compact
surface with boundary or the whole plane, with the distinguished points `Qin` (inputs) and `Qout`
(outputs) on its boundary: linear combinations of framed oriented diagrams in `F`, taken as
framed tangles in `F × ℝ` up to isotopy with fixed ends, modulo the crossing relation
`x⁻¹ D₊ - x D₋ = z D₀`, for a positive curl `D = x v⁻¹ D'` with `D'` the curl removed, and
`z (D ⊔ O) = (v⁻¹ - v) D` for a null-homotopic circle `O` beside any diagram `D`, each imposed in
every coordinate cube over the interior of `F`. So in the plane, for invertible `z`, the unknot is
`(v⁻¹ - v) / z` times the empty diagram.

See more: aiston-morton-idempotents-hecke p.3
See more: aiston-morton-idempotents-hecke p.4
See more: aiston-morton-idempotents-hecke p.3
See more: aiston-morton-idempotents-hecke p.4
Convention: the circle relation, stated as a consequence for every diagram, is imposed, as it is one only beside non-empty diagrams; diagrams with blackboard parallel up to Reidemeister II, III are taken as framed tangles in F × ℝ up to isotopy; F is compact with boundary in ℂ or is ℂ; z need not be invertible. -/
def SurfaceSkein (F Qin Qout : Set ℂ) (_hF : Knot.IsPlanarSurface F ∨ F = univ)
    (_hQ : Qin ∪ Qout ⊆ frontier F) (_hd : Disjoint Qin Qout) (x v : Rˣ) (z : R) : Type _ :=
  (Quot (FramedCurves.Isotopic (IsSurfaceTangle F Qin Qout)) →₀ R) ⧸
    Submodule.span R (skeinRelators (thickening F) (IsSurfaceTangle F Qin Qout) x v z ∪
      loopRelators (thickening F) (IsSurfaceTangle F Qin Qout) v z)
deriving AddCommGroup, Module R

/-- The element of `S(F)` that a framed tangle in the thickened surface represents: the combination
with the one coefficient `1`, so that isotopic tangles represent one element.

See more: standard textbooks
Convention: a diagram with its blackboard parallel enters through the framed tangle it presents. -/
def SurfaceSkein.mk {F Qin Qout : Set ℂ} (hF : Knot.IsPlanarSurface F ∨ F = univ)
    (hQ : Qin ∪ Qout ⊆ frontier F) (hd : Disjoint Qin Qout) (x v : Rˣ) (z : R)
    (L : {L // IsSurfaceTangle F Qin Qout L}) : SurfaceSkein F Qin Qout hF hQ hd x v z :=
  Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L) 1)

end Homfly
