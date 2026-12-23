/-
Links in space that are invariant under a rotation about the vertical axis, and their quotients.
-/
import Canon.Diagram.Plane
import Canon.Knot.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Links with rotational symmetry

Euclidean 3-space is read as `ℂ × ℝ`, the first two coordinates giving the complex number.  The
rotation of order `p` multiplies the complex number by `exp (2 π i / p)`; its axis is the vertical
line, and `(z, h) ↦ (z ^ p, h)` identifies the orbit space of the rotation, off the axis, with
space off the axis.

## Main definitions

* `Knot.Link.IsRotationInvariant p L`: the standard position of a periodic link: the oriented
  link `L` avoids the axis and is carried to itself, with its orientation, by the rotation of
  order `p`.
* `Knot.Link.RotationIsotopic p L L'`: isotopy through such links.
* `Knot.Link.IsRotationQuotient p L L'`: `L'` is the oriented image of `L` under
  `(z, h) ↦ (z ^ p, h)`.
* `Knot.Link.axisLinkingNumber L`: the linking number of `L` with the vertical axis.
* `Diagram.PlaneDiagram.IsRotationInvariant p D`: a periodic plane diagram.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The rotation of `ℝ³` by `2π / p` about the vertical axis, counterclockwise seen from above. -/
def axisTurnBy (p : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (2 * Real.pi / p) * x 0 - Real.sin (2 * Real.pi / p) * x 1,
    Real.sin (2 * Real.pi / p) * x 0 + Real.cos (2 * Real.pi / p) * x 1, x 2]

/-- The map `(z, h) ↦ (z ^ p, h)` of `ℝ³ = ℂ × ℝ`. -/
def axisPower (p : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[((⟨x 0, x 1⟩ : ℂ) ^ p).re, ((⟨x 0, x 1⟩ : ℂ) ^ p).im, x 2]

/-- The point lies on the vertical axis `{0} × ℝ` of `ℝ³ = ℂ × ℝ`. -/
def IsOnAxis (x : EuclideanSpace ℝ (Fin 3)) : Prop := x 0 = 0 ∧ x 1 = 0

namespace Link

variable {n m : ℕ}

/-- The oriented link `L` in `ℝ³ = ℂ × ℝ` is in the standard position of a periodic link: the
rotation `(z, h) ↦ (exp (2 π i / p) z, h)` of order `p` carries it to itself with its orientation,
possibly permuting the components, and it is disjoint from the axis of the rotation.  This is a
condition on the embedding, not the periodicity of a link up to equivalence, for which see
`Knot.Link.IsPeriodic`: an arbitrary smooth symmetry about an unknotted circle.

See more: politarczyk-equivariant-jones-polynomials p.2
Convention: the restated form of p.2 (Smith conjecture), invariance under a rotation of `ℝ³` of order `n` off its axis, coordinates making the axis vertical and the generator the turn by `2π / p`; `p ≥ 2`; a link type is periodic if some representative is invariant; the rotation keeps the orientation. -/
def IsRotationInvariant (p : ℕ) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  1 < p ∧ (∀ i t, ¬ IsOnAxis (L i t)) ∧
    ∀ i t, ∃ (j : Fin n) (s : ℝ), axisTurnBy p (L i t) = L j s ∧ ∃ r : ℝ, 0 < r ∧
      deriv (fun u => axisTurnBy p (L i u)) t = r • deriv (L j) s

/-- Equivariant isotopy for the rotation of order `p`: a smooth family of links, all invariant
under the rotation and disjoint from its axis, leads from `L` to `L'`.

See more: standard textbooks
Convention: an isotopy is a smooth family of parametrized links, as for `Knot.Link.IsotopicB`; each member of the family is invariant with its orientation. -/
def RotationIsotopic (p : ℕ) (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∃ F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
    (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun q : ℝ × ℝ => F q.1 i q.2) ∧
      F 0 = L ∧ F 1 = L' ∧ ∀ u, (F u).IsRotationInvariant p

/-- The link `L'` is the quotient of the rotation invariant link `L` of period `p`: its set of
points is the image of that of `L` under `(z, h) ↦ (z ^ p, h)`, and the orientation of `L'` is the
one that `L` induces, the image of each tangent vector of `L` pointing forwards along `L'`.

See more: politarczyk-equivariant-jones-polynomials p.6
Convention: the orbit space of the rotation off the axis is identified with `ℝ³` off the axis by `(z, h) ↦ (z ^ p, h)`; the numbering and the parametrization of the quotient are free. -/
def IsRotationQuotient (p : ℕ) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) : Prop :=
  L.IsRotationInvariant p ∧ L'.carrier = axisPower p '' L.carrier ∧
    ∀ i t j s, axisPower p (L i t) = L' j s → ∃ r : ℝ, 0 < r ∧
      deriv (fun u => axisPower p (L i u)) t = r • deriv (L' j) s

open scoped Classical in
/-- The linking number of `L` with the vertical axis `Ax = ({0} × ℝ) ∪ {∞}`, directed upwards:
the sum over the components of the number of turns that they make about the axis, counted
positively counterclockwise seen from above.  One component with projection `(x, y)` makes
`(1 / 2π) ∫₀^{2π} (x y' - y x') / (x² + y²)` turns, an integer.

See more: standard textbooks
Convention: the axis points upwards, so a counterclockwise circle about it counts `+1`; the turns are the nearest integer to the integral, which is an integer already; a link that meets the axis, where no linking number is defined, gets the value 0. -/
def axisLinkingNumber (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : ℤ :=
  if ∀ i t, ¬ IsOnAxis (L i t) then
    ∑ i, round ((∫ t in (0 : ℝ)..(2 * Real.pi),
      (L i t 0 * deriv (L i) t 1 - L i t 1 * deriv (L i) t 0) / (L i t 0 ^ 2 + L i t 1 ^ 2)) /
        (2 * Real.pi))
  else 0

end Link

end Knot

namespace Diagram

/-- The rotation of the plane by `2π / p` about the origin, counterclockwise. -/
def planeTurnBy (p : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos (2 * Real.pi / p) * x 0 - Real.sin (2 * Real.pi / p) * x 1,
    Real.sin (2 * Real.pi / p) * x 0 + Real.cos (2 * Real.pi / p) * x 1]

namespace PlaneDiagram

variable {n : ℕ}

/-- The plane diagram `D` is periodic of period `p`: it avoids the origin and the rotation by
`2π / p` about the origin carries it to itself, curves, directions and overcrossings.

See more: politarczyk-equivariant-jones-polynomials p.6
Convention: the centre of the rotation, where the axis meets the plane, is the origin and lies off the diagram; `p ≥ 1`; the diagram is oriented and the rotation keeps its directions; the components may be permuted. -/
def IsRotationInvariant (p : ℕ) (D : PlaneDiagram n) : Prop :=
  0 < p ∧ (∀ i t, D i t ≠ 0) ∧
    ∀ i t, ∃ (j : Fin n) (s : ℝ), planeTurnBy p (D i t) = D j s ∧
      (D.IsOver j s ↔ D.IsOver i t) ∧ ∃ r : ℝ, 0 < r ∧
        deriv (fun u => planeTurnBy p (D i u)) t = r • deriv (D j) s

end PlaneDiagram

end Diagram
