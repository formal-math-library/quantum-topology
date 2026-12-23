/-
Complex lengths of isometries of hyperbolic 3-space along a common axis.
-/
import Canon.Hyperbolic.Cusp

/-!
# Complex lengths

Two commuting isometries of hyperbolic 3-space `H³` that are not parabolic preserve a common
geodesic, along which each of them translates and about which it rotates.

* `Hyperbolic.UpperHalfSpace.axial u`: the isometry with axis the vertical geodesic from `0` to
  `∞` that translates along it by `re u` and rotates about it by `im u`.
* `Hyperbolic.HasAxisLengths h₁ h₂ u v`: the isometries `h₁` and `h₂` preserve a common oriented
  geodesic, along which they have complex lengths `u` and `v`.
* `Hyperbolic.HasFixedPointLogs h₁ h₂ u v`: the isometries `h₁` and `h₂` fix a common point at
  infinity, where the logarithms of their derivatives are `u` and `v`.
-/

open Complex

noncomputable section

namespace Hyperbolic

/-- The isometry of hyperbolic 3-space with axis the vertical geodesic from `0` to `∞` and
complex length `u`: the point `(z, t)` is sent to `(exp u * z, exp (re u) * t)`. It translates
along the axis by the distance `re u` and rotates about it by the angle `im u`. -/
def UpperHalfSpace.axial (u : ℂ) (p : UpperHalfSpace) : UpperHalfSpace :=
  UpperHalfSpace.mk (exp u * p.z) (Real.exp u.re * p.t) (mul_pos (Real.exp_pos _) p.t_pos)

/-- The isometries `h₁` and `h₂` of hyperbolic 3-space preserve a common oriented geodesic, along
which they have complex lengths `u` and `v`: in a coordinate `g` that moves this geodesic to the
vertical geodesic from `0` to `∞`, they are `(z, t) ↦ (exp u * z, exp (re u) * t)` and
`(z, t) ↦ (exp v * z, exp (re v) * t)`. The real part of a complex length is the signed
translation distance along the axis and its imaginary part is the angle of rotation about it.
This is a relation between the two isometries and two complex numbers: the isometries determine
the rotation angles only up to multiples of `2 π`, and reversing the direction of the axis
replaces `(u, v)` by `(-u, -v)`. -/
def HasAxisLengths (h₁ h₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (u v : ℂ) : Prop :=
  ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ, ∀ p,
    h₁ (g • p) = g • UpperHalfSpace.axial u p ∧ h₂ (g • p) = g • UpperHalfSpace.axial v p

/-- The isometries `h₁` and `h₂` of hyperbolic 3-space fix a common point at infinity, where the
logarithms of their derivatives are `u` and `v`: in a coordinate `g` that moves this point to
`∞`, they are the extensions `(z, t) ↦ (exp u * z + c₁, exp (re u) * t)` and
`(z, t) ↦ (exp v * z + c₂, exp (re v) * t)` of the complex affine maps `z ↦ exp u * z + c₁` and
`z ↦ exp v * z + c₂`. Two parabolic isometries with a common fixed point, which in such a
coordinate are the translations `z ↦ z + c₁` and `z ↦ z + c₂`, have logarithms `0` and `0`; two
isometries with a common axis have their complex lengths along it as logarithms. This is a
relation between the two isometries and two complex numbers: the isometries determine each
logarithm only up to multiples of `2 π i`, and when they have two common fixed points, passing to
the other one replaces `(u, v)` by `(-u, -v)`. -/
def HasFixedPointLogs (h₁ h₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (u v : ℂ) : Prop :=
  ∃ (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (c₁ c₂ : ℂ), ∀ p,
    h₁ (g • p) = g • UpperHalfSpace.shift c₁ (UpperHalfSpace.axial u p) ∧
    h₂ (g • p) = g • UpperHalfSpace.shift c₂ (UpperHalfSpace.axial v p)

end Hyperbolic
