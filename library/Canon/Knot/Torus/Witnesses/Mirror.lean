/-
The mirror image of a torus knot is the torus knot with one index negated.
-/
import Canon.Knot.Torus.Witnesses.Isotopies
import Canon.Lemmas.Knot.TrefoilMirror

/-!
# The mirror image of a torus knot

The reflection `(x, y, z) ↦ (x, y, -z)` of `ℝ³` is, under the inverse stereographic projection,
the reflection `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)` of the 3-sphere.  On the Clifford torus
this reflection replaces the second angle `ψ` by `π - ψ`; so it carries the torus knot
`T(p, q)`, the curve of angles `(q t, p t)`, to the curve of angles `(q t, π - p t)`, which is
the torus knot `T(p, -q)` run backwards and turned by a half turn in the second complex
coordinate.  Torus knots being invertible, the mirror image of a knot isotopic to `T(p, q)` is
isotopic to `T(p, -q)`.

## Main results

* `Knot.Link.mirror_toSphere`: the mirror image of a link of `ℝ³`, seen in the 3-sphere, is the
  image of the link under the reflection of the sphere.
* `Knot.mirror_toSphere_isotopic_torusKnot_neg`: the mirror image of a knot isotopic to
  `T(p, q)` is isotopic to `T(p, -q)`.
-/

open Real
open scoped Manifold ContDiff EuclideanSpace

namespace Knot

/-- The mirror image of a link of `ℝ³`, seen in the 3-sphere, is the image of the link under the
reflection `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)` of the sphere. -/
theorem Link.mirror_toSphere {n : ℕ} (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    K.mirror.toSphere = K.toSphere.rotate reflectFour := by
  refine Link.ext fun i t => Subtype.ext ?_
  rw [Link.coe_rotate_apply]
  exact (congrArg Subtype.val (sphereReflect_stereoInv (K i t))).symm

/-- **The mirror image of a torus knot.**  If a knot of `ℝ³` is isotopic, in the 3-sphere, to
the torus knot `T(p, q)`, then its mirror image is isotopic to the torus knot `T(p, -q)`. -/
theorem mirror_toSphere_isotopic_torusKnot_neg (p q : ℤ) (h : Int.gcd p q = 1)
    (h' : Int.gcd p (-q) = 1) (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.toSphere.IsotopicB (torusKnot p q h)) :
    K.mirror.toSphere.IsotopicB (torusKnot p (-q) h') := by
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  rw [Link.mirror_toSphere]
  have i1 : (K.toSphere.rotate reflectFour).IsotopicB ((torusKnot p q h).rotate reflectFour) :=
    hK.map _ _ _ _
  have e : (torusKnot p (-q) h').reverse.rotate (InnerProductGeometry.coordRotation 2 3 h23 π) =
      (torusKnot p q h).rotate reflectFour := by
    refine Link.ext fun i t => Subtype.ext ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [Link.coe_rotate_apply, Link.coe_rotate_apply, coe_torusKnot, reflectFour_apply]
    show InnerProductGeometry.coordRotation 2 3 h23 π
      (torusKnot p (-q) h' 0 (-t) : EuclideanSpace ℝ (Fin 4)) = _
    rw [coe_torusKnot]
    ext k
    simp only [InnerProductGeometry.coordRotation_apply]
    fin_cases k <;> simp [torusPoint]
  have i2 := (torusKnot p (-q) h').reverse.isotopic_rotate_coordRotation h23 π
  rw [e] at i2
  exact i1.trans (i2.symm.trans (torusKnot_isotopic_reverse p (-q) h').symm)

end Knot
