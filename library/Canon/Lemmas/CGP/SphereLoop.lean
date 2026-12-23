/-
Marked points of the sphere on a great circle, and the values of the polar class on their
positive loops.
-/
import Canon.CGP.DecoratedSurface
import Canon.Lemmas.CGP.PolarLoop
import Canon.Lemmas.CGP.PositiveLoop
import Canon.Lemmas.CGP.SphereFrame

/-!
# Marked points of the sphere and their positive loops

The decorated spheres of the source carry their marked points on a great circle, framed by the
normal of its plane, and a class given by its values on the positive loops around these points.
This file provides the framed points of the great circle `y = 0` of the sphere `S²`, and the
positive loops, around the points of a finite set containing the two poles `(±1, 0, 0)`, on which
the polar class takes the values `a`, `-a` and `0`.

## Main definitions and results

* `CGP.exists_isPositiveLoopAround`: every point of a finite set of a closed oriented surface has
  a positive loop around it.
* `CGP.exists_loop_polarClass_right`, `CGP.exists_loop_polarClass_left`,
  `CGP.exists_loop_polarClass_of_ne`: a positive loop with the value of the polar class on it.
* `CGP.sphereMark r x hx ε V d hV`: the marked point of the sphere at the point `x` of the great
  circle `y = 0`, framed by the vector `(0, 1, 0)` of space.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2

noncomputable section

namespace CGP

/-- Every point of a finite set `P` of points of a closed oriented surface has a positive loop
around it in the complement of `P`. -/
theorem exists_isPositiveLoopAround (S : ClosedOrientedManifold 2) {P : Set S.carrier}
    (hP : P.Finite) {x : S.carrier} (hx : x ∈ P) :
    ∃ (y : ↥Pᶜ) (γ : Path y y), IsPositiveLoopAround S P x γ :=
  exists_positive_loop_around S hP hx

/-- The points of a complement which are base points, for a family of base points that are all
the same point, are at most one. -/
theorem subsingleton_preimage_range_const {X ι : Type*} {P : Set X} (b : X) :
    (Subtype.val ⁻¹' Set.range (fun _ : ι => b) : Set ↥Pᶜ).Subsingleton := by
  rintro x ⟨i, hi⟩ y ⟨j, hj⟩
  exact Subtype.ext (hi.symm.trans hj)

section Polar

universe v

variable {A : Type v} [AddCommGroup A] {P : Set (ClosedOrientedManifold.sphere 2).carrier}
  (hR : rightPole ∈ P) (hL : leftPole ∈ P) (T : Set ↥Pᶜ) (hT : T.Subsingleton) (a : A)

/-- The polar class takes the value `a` on the positive loops around the pole `(1, 0, 0)`. -/
theorem IsPositiveLoopAround.evalLoop_polarClass_right {y : ↥Pᶜ} {γ : Path y y}
    (h : IsPositiveLoopAround (ClosedOrientedManifold.sphere 2) P rightPole γ) :
    relativeCohomology.evalLoop ℤ A T γ (polarClass P hR hL T hT a) = a :=
  CGP.evalLoop_polarClass_right hR hL T hT a h

/-- The polar class takes the value `-a` on the positive loops around the pole `(-1, 0, 0)`. -/
theorem IsPositiveLoopAround.evalLoop_polarClass_left {y : ↥Pᶜ} {γ : Path y y}
    (h : IsPositiveLoopAround (ClosedOrientedManifold.sphere 2) P leftPole γ) :
    relativeCohomology.evalLoop ℤ A T γ (polarClass P hR hL T hT a) = -a :=
  CGP.evalLoop_polarClass_left hR hL T hT a h

/-- The polar class vanishes on the positive loops around a point other than the poles. -/
theorem IsPositiveLoopAround.evalLoop_polarClass_of_ne
    {x : (ClosedOrientedManifold.sphere 2).carrier} (hxR : x ≠ rightPole) (hxL : x ≠ leftPole)
    {y : ↥Pᶜ} {γ : Path y y}
    (h : IsPositiveLoopAround (ClosedOrientedManifold.sphere 2) P x γ) :
    relativeCohomology.evalLoop ℤ A T γ (polarClass P hR hL T hT a) = 0 :=
  CGP.evalLoop_polarClass_of_ne hR hL T hT a hxR hxL h

/-- Around the pole `(1, 0, 0)` there is a positive loop, on which the polar class takes the
value `a`. -/
theorem exists_loop_polarClass_right (hP : P.Finite) :
    ∃ (y : ↥Pᶜ) (γ : Path y y),
      IsPositiveLoopAround (ClosedOrientedManifold.sphere 2) P rightPole γ ∧
        relativeCohomology.evalLoop ℤ A T γ (polarClass P hR hL T hT a) = a := by
  obtain ⟨y, γ, h⟩ := exists_isPositiveLoopAround (ClosedOrientedManifold.sphere 2) hP hR
  exact ⟨y, γ, h, h.evalLoop_polarClass_right hR hL T hT a⟩

/-- Around the pole `(-1, 0, 0)` there is a positive loop, on which the polar class takes the
value `-a`. -/
theorem exists_loop_polarClass_left (hP : P.Finite) :
    ∃ (y : ↥Pᶜ) (γ : Path y y),
      IsPositiveLoopAround (ClosedOrientedManifold.sphere 2) P leftPole γ ∧
        relativeCohomology.evalLoop ℤ A T γ (polarClass P hR hL T hT a) = -a := by
  obtain ⟨y, γ, h⟩ := exists_isPositiveLoopAround (ClosedOrientedManifold.sphere 2) hP hL
  exact ⟨y, γ, h, h.evalLoop_polarClass_left hR hL T hT a⟩

/-- Around a point of `P` other than the poles there is a positive loop, on which the polar
class vanishes. -/
theorem exists_loop_polarClass_of_ne (hP : P.Finite)
    {x : (ClosedOrientedManifold.sphere 2).carrier} (hx : x ∈ P) (hxR : x ≠ rightPole)
    (hxL : x ≠ leftPole) :
    ∃ (y : ↥Pᶜ) (γ : Path y y),
      IsPositiveLoopAround (ClosedOrientedManifold.sphere 2) P x γ ∧
        relativeCohomology.evalLoop ℤ A T γ (polarClass P hR hL T hT a) = 0 := by
  obtain ⟨y, γ, h⟩ := exists_isPositiveLoopAround (ClosedOrientedManifold.sphere 2) hP hx
  exact ⟨y, γ, h, h.evalLoop_polarClass_of_ne hR hL T hT a hxR hxL⟩

end Polar

section Marks

/-- The vector `(0, 1, 0)` of space is orthogonal to the points of the plane `y = 0`. -/
theorem inner_single_one {x : EuclideanSpace ℝ (Fin 3)} (hx : x 1 = 0) :
    inner ℝ x (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) = 0 := by
  simp [EuclideanSpace.inner_single_right, hx]

/-- The marked point of the sphere at the point `x` of the great circle `y = 0`, framed by the
tangent vector whose image in space is `(0, 1, 0)`, with the sign `ε` and the colour `V`,
homogeneous of degree `d`. -/
def sphereMark (r : ℕ) (x : (ClosedOrientedManifold.sphere 2).carrier) (hx : x.1 1 = 0)
    (ε : Bool) (V : WeightModuleB r) (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hV : WeightModuleB.hasDegree r d V) : MarkedPoint r (ClosedOrientedManifold.sphere 2) where
  pt := x
  positive := ε
  vec := sphereTangent x (EuclideanSpace.single 1 1) (inner_single_one hx)
  vec_ne_zero := sphereTangent_ne_zero x (inner_single_one hx) (by simp)
  colour := V
  degree := d
  hasDegree := hV

theorem rightPole_one : rightPole.1 1 = 0 := by simp [rightPole]

theorem leftPole_one : leftPole.1 1 = 0 := by simp [leftPole]

theorem topPole_one : topPole.1 1 = 0 := by simp [topPole]

theorem bottomPole_one : bottomPole.1 1 = 0 := by simp [bottomPole]

end Marks

end CGP
