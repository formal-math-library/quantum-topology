/-
The rotational Gauss code of a plane diagram with base points, as read by the Hennings algorithm.
-/
import Canon.Diagram.Plane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Reading a plane diagram for the Hennings algorithm

The Hennings algorithm evaluates a diagram of a link in the plane, with an orientation and a base
point on every component, through its *rotational Gauss code* (see `Hennings.bracket`): the
Whitney degree of every component, the list of the passages of every component through the
crossings, each with the number of half-turns that the tangent has made, and the type of every
crossing.  This file says when such a code is the code of a plane diagram with base points.

The height is the second coordinate of the plane.  The direction of a component at a point is
recorded by the angle `θ` from the first coordinate axis to its tangent vector, chosen
continuously along the component: the tangent points upwards when `θ` lies between `0` and `π`
modulo `2π`, and the integer part of `θ / π` increases by one at every extremum of the height that
is passed counterclockwise and decreases by one at every extremum that is passed clockwise.

## Main definitions

* `Hennings.IsRotationalGaussCode D b pos W code`: the data `pos`, `W`, `code` are the rotational
  Gauss code of the plane diagram `D` with the base points of parameters `b`.
-/

namespace Hennings

open Real

/-- The function `θ` is a continuous choice of the angle from the first coordinate axis to the
tangent vector of the plane curve `γ`: at every parameter `t` the tangent vector `γ' t` is a
positive multiple of `(cos (θ t), sin (θ t))`. -/
def IsTangentAngle (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) : Prop :=
  Continuous θ ∧ ∀ t, deriv γ t = ‖deriv γ t‖ • !₂[cos (θ t), sin (θ t)]

/-- The data `pos`, `W`, `code` are the rotational Gauss code of the plane diagram `D` with `n`
components and `m` crossings, the component `i` being run in the direction of its
parametrization from the base point of parameter `b i`.

There are a continuous angle `θ i` of the tangent of every component, with `0 ≤ θ i (b i) < 2π`,
and a numbering of the crossings of `D` by `Fin m`, such that:

* `θ i` increases by `2π · W i` along one turn of the component `i` (its Whitney degree);
* `code i` lists the passages of the component `i` in the order of the parameter from `b i` to
  `b i + 2π`: the passage at the parameter `u` is `(c, o, h)`, where `c` is the number of the
  crossing `D i u`, `o` tells whether this branch passes over and `h` is the integer part of
  `θ i u / π` (the number of half-turns);
* the crossing `c` is positive (`Diagram.PlaneDiagram.localWrithe`) exactly when `pos c` holds
  and the numbers `h` of its two passages have an even sum, or `pos c` fails and the sum is odd.

See more: standard notion (the Gauss code of a plane diagram read from base points, with the rotation of the tangent at every passage, as the Kauffman–Radford bead calculus reads a diagram)
Convention: height is the second coordinate; angles increase counterclockwise; a tangent whose angle modulo `2π` is at least `0` and less than `π` points upwards; the angle at the base point is at least `0` and less than `2π`; the Boolean of a crossing is its sign once both branches are directed upwards. -/
def IsRotationalGaussCode {n m : ℕ} (D : Diagram.PlaneDiagram n) (b : Fin n → ℝ)
    (pos : Fin m → Bool) (W : Fin n → ℤ) (code : Fin n → List (Fin m × Bool × ℤ)) : Prop :=
  ∃ (θ : Fin n → ℝ → ℝ) (pt : Fin m → EuclideanSpace ℝ (Fin 2)) (par : Fin n → List ℝ),
    (∀ i, IsTangentAngle (D i) (θ i) ∧ 0 ≤ θ i (b i) ∧ θ i (b i) < 2 * π ∧
      θ i (b i + 2 * π) - θ i (b i) = 2 * π * W i) ∧
    Function.Injective pt ∧ Set.range pt = D.crossings ∧
    (∀ i, (par i).Pairwise (· < ·) ∧
      (∀ u, u ∈ par i ↔ b i ≤ u ∧ u < b i + 2 * π ∧ D i u ∈ D.crossings) ∧
      List.Forall₂ (fun u p => D i u = pt p.1 ∧ (p.2.1 = true ↔ D.IsOver i u) ∧
        p.2.2 = ⌊θ i u / π⌋) (par i) (code i)) ∧
    ∀ c, pos c = true ↔ (D.localWrithe (pt c) = 1 ↔
      Even (∑ i, (((code i).filter fun p => p.1 = c).map fun p => p.2.2).sum))

end Hennings
