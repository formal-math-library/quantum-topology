/-
Closed braid diagrams in the plane and curves that wind around a point.
-/
import Canon.Diagram.Plane
import Mathlib.Data.Set.Card

/-!
# Closed braid diagrams

A plane diagram is a closed braid diagram about a point `O` when each of its curves, followed in
its direction, turns steadily counterclockwise around `O`.  The number of strands is the number of
points in which a ray from `O` that avoids the crossings meets it.

## Main definitions

* `Diagram.PlaneDiagram.IsClosedBraidDiagram D O n`: the diagram `D` is a closed `n`-braid
  diagram about the point `O`.
* `Diagram.WindsOnceAround γ O`: the closed curve `γ` winds once counterclockwise around `O`.
* `Diagram.IsNestedFamily γ`: the curves of the family `γ` are simple closed curves, and of any two
  of them one lies inside the other.
-/

namespace Diagram

/-- The point of the plane at distance `r` from `O` in the direction of the angle `φ`, measured
counterclockwise from the first axis. -/
noncomputable def polarPoint (O : EuclideanSpace ℝ (Fin 2)) (r φ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  O + r • !₂[Real.cos φ, Real.sin φ]

/-- The curve `γ` avoids `O` and its polar angle about `O`, read continuously along the curve, is
strictly increasing. -/
def AngleIncreases (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (O : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ ρ θ : ℝ → ℝ, Continuous θ ∧ StrictMono θ ∧
    ∀ t, 0 < ρ t ∧ γ t = polarPoint O (ρ t) (θ t)

/-- The map `γ` is a closed curve, continuous and of period `2π`, that winds once counterclockwise
around the point `O`, that is, its winding number about `O` is `1`: it avoids `O`, and the polar
angle about `O`, read continuously along one period, grows by exactly `2π`.  The angle may go back
in between.

See more: standard textbooks
Convention: closed curves are 2π-periodic maps of the line; counterclockwise is taken for the standard orientation of the plane; only the net turn counts, the angle need not be monotone. -/
def WindsOnceAround (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (O : EuclideanSpace ℝ (Fin 2)) : Prop :=
  Continuous γ ∧ Function.Periodic γ (2 * Real.pi) ∧
    ∃ ρ θ : ℝ → ℝ, Continuous θ ∧ (∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) ∧
      ∀ t, 0 < ρ t ∧ γ t = polarPoint O (ρ t) (θ t)

/-- The map `γ` is a simple closed curve of period `2π`: it is continuous and periodic, and within
one period it passes through no point twice. -/
def IsSimpleClosedCurve (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  Continuous γ ∧ Function.Periodic γ (2 * Real.pi) ∧ Set.InjOn γ (Set.Ico 0 (2 * Real.pi))

/-- The points enclosed by the curve `γ`: those off the curve whose connected component in the
complement of the curve is bounded. -/
def enclosedBy (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ∉ Set.range γ ∧ Bornology.IsBounded (connectedComponentIn (Set.range γ)ᶜ x)}

/-- The maps `γ i` are nested simple closed curves: each is a simple closed curve, and of any two
of them one lies in the region enclosed by the other, the bounded part of the complement of that
curve.

See more: birman-brendle-braids-survey p.17
Convention: inside a simple closed curve means in the bounded connected component of its complement, its interior by the Jordan curve theorem; a family of at most one simple closed curve is nested. -/
def IsNestedFamily {m : ℕ} (γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ i, IsSimpleClosedCurve (γ i)) ∧
    ∀ i j, i ≠ j → Set.range (γ i) ⊆ enclosedBy (γ j) ∨ Set.range (γ j) ⊆ enclosedBy (γ i)

namespace PlaneDiagram

/-- The plane diagram `D` is a closed `n`-braid diagram about the point `O`: along every
component, followed in its direction, the polar angle about `O` strictly increases (in particular
`O` is not on the diagram), and every ray from `O` that avoids the crossings meets the diagram in
exactly `n` points.

See more: birman-brendle-braids-survey p.12
See more: birman-brendle-braids-survey p.13
Convention: the strands travel counterclockwise about the axis point; the angle is required to increase strictly, not to have positive derivative; the empty diagram is a closed 0-braid diagram. -/
def IsClosedBraidDiagram {k : ℕ} (D : PlaneDiagram k) (O : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    Prop :=
  (∀ i, AngleIncreases (D i) O) ∧
    ∀ φ : ℝ, (∀ r, 0 < r → polarPoint O r φ ∉ D.crossings) →
      {q | (∃ r, 0 < r ∧ q = polarPoint O r φ) ∧ ∃ i t, D i t = q}.encard = n

end PlaneDiagram

end Diagram
