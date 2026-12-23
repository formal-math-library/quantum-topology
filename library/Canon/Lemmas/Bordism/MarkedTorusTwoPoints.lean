/-
The torus with two marked points.
-/
import Canon.Bordism.MarkedSurface
import Canon.Bordism.Monoidal
import Canon.Bordism.Reverse
import Canon.Lemmas.Bordism.IntegralLagrangianSum
import Canon.Lemmas.Bordism.IntegralLagrangianTorus

/-!
# Two marked surfaces with two marked points, made of tori

The marked surface on the torus `ℝ² / ℤ²` with the two marked points `(0, 0)` and `(1/2, 0)`,
the ray of `∂/∂x` at both, and the Lagrangian subgroup spanned by the class dual to the first
circle.  It is the model on which glueing at a pair of marked points is tested: all tangent
planes of the torus are the plane `ℝ²` with its standard orientation.

The second marked surface is the disjoint union of the torus and of the torus with the opposite
orientation, with the origin marked on each: there the tangent planes at the two marked points
are the plane `ℝ²` with its two opposite orientations.

## Main definitions

* `BordismB.torusTwoPoints`: the marked surface on the torus.
* `BordismB.torusTwoPointsFirst`, `BordismB.torusTwoPointsSecond`: its two marked points.
* `BordismB.torusWithMirror`: the marked surface on the torus and its mirror image.
* `BordismB.torusWithMirrorFirst`, `BordismB.torusWithMirrorSecond`: its two marked points.
-/

open AlgebraicTopology Manifold.FlatTorus
open scoped Manifold

noncomputable section

namespace BordismB

/-- The points `(0, 0)` and `(1/2, 0)` of the torus `ℝ² / ℤ²` are different. -/
theorem proj_zero_ne_proj_single_half :
    (proj 0 : Manifold.FlatTorus 2) ≠ proj (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)) := by
  intro h
  obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 h 0
  have h1 : (1 / 2 : ℝ) = n := by simpa using hn
  have h2 : (1 : ℝ) = ((2 * n : ℤ) : ℝ) := by
    push_cast
    linarith
  have h3 : (1 : ℤ) = 2 * n := by exact_mod_cast h2
  omega

/-- The set of the two points `(0, 0)` and `(1/2, 0)` of the torus `ℝ² / ℤ²`. -/
def torusTwoPointSet : Finset (Manifold.FlatTorus 2) :=
  Finset.cons (proj 0 : Manifold.FlatTorus 2)
    {proj (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ))}
    (fun h => proj_zero_ne_proj_single_half (Finset.mem_singleton.1 h))

/-- The elements of `torusTwoPointSet` are the images of `(0, 0)` and of `(1/2, 0)`. -/
theorem mem_torusTwoPointSet {x : Manifold.FlatTorus 2} :
    x ∈ torusTwoPointSet ↔
      x = proj 0 ∨ x = proj (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)) := by
  rw [torusTwoPointSet, Finset.mem_cons, Finset.mem_singleton]

/-- The torus `ℝ² / ℤ²` with the two marked points `(0, 0)` and `(1/2, 0)`, the ray of the first
coordinate vector `∂/∂x` at both of them, and the Lagrangian subgroup spanned by the class dual
to the first circle. -/
def torusTwoPoints : MarkedSurface where
  surface := flatTorus
  points := torusTwoPointSet
  ray := fun _ => rayOfNeZero ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    single_zero_one_ne_zero
  lagrangian := Submodule.span ℤ {windingClassTwo ℤ}
  isIntegralLagrangian := isIntegralLagrangian_flatTorus_span_windingClassTwo

/-- The marked points of `torusTwoPoints` are the images of `(0, 0)` and of `(1/2, 0)`. -/
theorem mem_torusTwoPoints_points {x : Manifold.FlatTorus 2} :
    x ∈ torusTwoPoints.points ↔
      x = proj 0 ∨ x = proj (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)) :=
  mem_torusTwoPointSet

/-- The first marked point of `torusTwoPoints`: the image of the origin. -/
def torusTwoPointsFirst : torusTwoPoints.points :=
  ⟨(proj 0 : Manifold.FlatTorus 2), mem_torusTwoPoints_points.2 (Or.inl rfl)⟩

/-- The second marked point of `torusTwoPoints`: the image of `(1/2, 0)`. -/
def torusTwoPointsSecond : torusTwoPoints.points :=
  ⟨(proj (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)) : Manifold.FlatTorus 2),
    mem_torusTwoPoints_points.2 (Or.inr rfl)⟩

/-- The two marked points of `torusTwoPoints` are different. -/
theorem torusTwoPointsFirst_ne_second : torusTwoPointsFirst ≠ torusTwoPointsSecond := fun h =>
  proj_zero_ne_proj_single_half (congrArg Subtype.val h :)

/-- The disjoint union of the torus `ℝ² / ℤ²` and of the same torus with the opposite
orientation, with the image of the origin marked on each, the ray of the first coordinate vector
`∂/∂x` at both marked points, and the direct sum of the Lagrangian subgroups spanned by the
class dual to the first circle. -/
def torusWithMirror : MarkedSurface where
  surface := flatTorus.sum flatTorus.reverse
  points := Finset.disjSum {(proj 0 : Manifold.FlatTorus 2)} {(proj 0 : Manifold.FlatTorus 2)}
  ray := fun _ => rayOfNeZero ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    single_zero_one_ne_zero
  lagrangian :=
    (Submodule.span ℤ {windingClassTwo ℤ}).comap (singularCohomologyB.map ℤ ℤ 1
        (⟨Sum.inl, continuous_inl⟩ :
          C(flatTorus.carrier, (flatTorus.sum flatTorus.reverse).carrier))) ⊓
      (Submodule.span ℤ {windingClassTwo ℤ}).comap (singularCohomologyB.map ℤ ℤ 1
        (⟨Sum.inr, continuous_inr⟩ :
          C(flatTorus.reverse.carrier, (flatTorus.sum flatTorus.reverse).carrier)))
  isIntegralLagrangian := isIntegralLagrangian_flatTorus_span_windingClassTwo.sum
    isIntegralLagrangian_flatTorus_span_windingClassTwo.reverse

/-- The first marked point of `torusWithMirror`: the origin of the torus. -/
def torusWithMirrorFirst : torusWithMirror.points :=
  ⟨Sum.inl (proj 0 : Manifold.FlatTorus 2),
    Finset.inl_mem_disjSum.2 (Finset.mem_singleton_self _)⟩

/-- The second marked point of `torusWithMirror`: the origin of the mirror image of the torus. -/
def torusWithMirrorSecond : torusWithMirror.points :=
  ⟨Sum.inr (proj 0 : Manifold.FlatTorus 2),
    Finset.inr_mem_disjSum.2 (Finset.mem_singleton_self _)⟩

/-- The two marked points of `torusWithMirror` are different. -/
theorem torusWithMirrorFirst_ne_second : torusWithMirrorFirst ≠ torusWithMirrorSecond := fun h =>
  Sum.inl_ne_inr (congrArg Subtype.val h :)

end BordismB
