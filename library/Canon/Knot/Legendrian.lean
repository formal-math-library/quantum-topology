/-
Legendrian links in the standard contact space and the Thurston–Bennequin number.
-/
import Canon.Diagram.Plane
import Canon.Knot.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Legendrian links and the Thurston–Bennequin number

In `ℝ³` with the contact structure `ker (dz - y dx)` a link is Legendrian when it is tangent to
the planes.  Its front is its image under `(x, y, z) ↦ (x, z)`: a plane curve with cusps where
`x' = 0`, and with `y` as slope elsewhere.  At a double point of a generic front the branch with
the smaller `y` passes over, as seen from the side of negative `y`, and the crossing is positive
exactly when the two branches move the same way in `x`.  The Thurston–Bennequin number is the
writhe of a generic front minus half its number of cusps.

## Main definitions

* `Knot.Link.IsLegendrian`: the link is tangent to `ker (dz - y dx)`.
* `Knot.Link.LegendrianIsotopic`: isotopy through Legendrian links.
* `Knot.Link.HasGenericFront`: the front has semicubical cusps and ordinary double points only.
* `Knot.Link.IsThurstonBennequinNumber`: the Thurston–Bennequin number of a Legendrian link.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot.Link

variable {n : ℕ}

/-- A link in `ℝ³` is **Legendrian** for the standard contact structure `ker (dz - y dx)`: along
every component `z' = y x'`, that is, the velocity lies in the contact planes.

See more: standard textbooks
Convention: the coordinates `x, y, z` are the components `0, 1, 2` of a point of `ℝ³`; the orientation of a Legendrian link is arbitrary. -/
def IsLegendrian (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∀ i t, deriv (L i) t 2 = L i t 1 * deriv (L i) t 0

/-- Two oriented Legendrian links are **Legendrian isotopic**: after a renumbering of the
components, a smooth family of links, every one of which is Legendrian, leads from the first to
the second.

See more: standard textbooks
Convention: components are unnumbered; the time runs over the real line, the two links standing at `0` and `1`. -/
def LegendrianIsotopic (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
    (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : ℝ × ℝ => F p.1 i p.2) ∧
      F 0 = L.reindex σ ∧ F 1 = L' ∧ ∀ u, (F u).IsLegendrian

/-- The link is Legendrian and its front `t ↦ (x, z)` is **generic**: every cusp is semicubical,
that is `x'' ≠ 0` where `x' = 0`; no double point lies at a cusp; and there is no triple point.  A
double point is a point reached at two parameters which are not the same point of the same circle.
As `y` is the slope of the front, the branches at a double point are then transverse.

See more: standard textbooks
Convention: only Legendrian links have fronts, so being Legendrian is part of the notion. -/
def HasGenericFront (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  L.IsLegendrian ∧ (∀ i t, deriv (L i) t 0 = 0 → deriv (fun u => deriv (L i) u 0) t ≠ 0) ∧
    (∀ i j s t, L i s 0 = L j t 0 → L i s 2 = L j t 2 → ¬ Diagram.SameParam i j s t →
      deriv (L i) s 0 ≠ 0) ∧
    ∀ i j k s t u, L i s 0 = L j t 0 → L i s 2 = L j t 2 → L j t 0 = L k u 0 →
      L j t 2 = L k u 2 →
      Diagram.SameParam i j s t ∨ Diagram.SameParam j k t u ∨ Diagram.SameParam i k s u

/-- The crossings of a front: the pairs of parameter points of one period with the same image in
the `(x, z)`-plane, the over branch, of smaller `y`, first. -/
def frontCrossings (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    Set ((Fin n × ℝ) × (Fin n × ℝ)) :=
  {q | q.1.2 ∈ Set.Ico 0 (2 * Real.pi) ∧ q.2.2 ∈ Set.Ico 0 (2 * Real.pi) ∧
    L q.1.1 q.1.2 0 = L q.2.1 q.2.2 0 ∧ L q.1.1 q.1.2 2 = L q.2.1 q.2.2 2 ∧
    L q.1.1 q.1.2 1 < L q.2.1 q.2.2 1}

/-- The writhe of a front read as an oriented link diagram: the sum over its crossings of the
sign, which is `+1` exactly when the two branches move the same way in `x`. -/
def frontWrithe (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : ℤ :=
  ∑ᶠ q ∈ frontCrossings L,
    if 0 < deriv (L q.1.1) q.1.2 0 * deriv (L q.2.1) q.2.2 0 then 1 else -1

/-- The number of cusps of a front: the parameter points of one period at which `x' = 0`. -/
def frontCuspCount (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : ℕ :=
  {p : Fin n × ℝ | p.2 ∈ Set.Ico 0 (2 * Real.pi) ∧ deriv (L p.1) p.2 0 = 0}.ncard

/-- The integer `z` is read off the front of `L` by the formula of the Thurston–Bennequin number:
it is the writhe of the front minus half the number of cusps. -/
def IsFrontNumber (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (z : ℤ) : Prop :=
  2 * z = 2 * frontWrithe L - frontCuspCount L

/-- The integer `z` is the **Thurston–Bennequin number** of the Legendrian link `L`, computed
from the front projection perturbed generically if necessary: some Legendrian link with a generic
front is Legendrian isotopic to `L`, and `z` is the writhe of that front minus half the number of
its cusps.

See more: standard textbooks
Convention: a perturbation is any Legendrian isotopy to a link with generic front; a crossing of a front has the branch with smaller `y` over, and is positive when both branches move the same way in `x`; the number is a relation, and only Legendrian links have one. -/
def IsThurstonBennequinNumber (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (z : ℤ) : Prop :=
  L.IsLegendrian ∧ ∃ L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
    L.LegendrianIsotopic L' ∧ L'.HasGenericFront ∧ L'.IsFrontNumber z

end Knot.Link
