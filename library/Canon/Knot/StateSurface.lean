/-
All-A state surfaces of link diagrams.
-/
import Canon.Diagram.Projection
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic

/-!
# All-A state surfaces

A diagram `D` is drawn in the plane `z = 0` of `ℝ³`, and the link `L` above it lies in the plane
except over small boxes about the crossings, where the overcrossing arc rises and the
undercrossing arc sinks. The all-`A` state of `D` replaces, in each box, the two branches by the
two straight corner segments of the `A`-smoothing. The state surface is made of a disc under each
state circle and, over each box, a band with one half twist that joins the two corner segments
and has the two arcs of the link for its free edges.

## Main definition

* `Diagram.PlaneDiagram.IsAllAStateSurface D L F`: `F` is an all-`A` state surface of the link `L`
  for the diagram `D`.
-/

open scoped Manifold ContDiff

namespace Diagram.PlaneDiagram

variable {n : ℕ}

/-- The point of `ℝ³` over the point `q` of the plane at height `z`. -/
def lift (q : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[q 0, q 1, z]

/-- The square `[-1, 1] × [-1, 1]`, the model of a box about a crossing. -/
def square : Set (ℝ × ℝ) := Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1

/-- The two corner segments of the `A`-smoothing in the model square, whose horizontal axis is
the overcrossing branch: from `(1, 0)` to `(0, -1)` and from `(-1, 0)` to `(0, 1)`. -/
def cornerSegments : Set (ℝ × ℝ) :=
  {p | ∃ s u : ℝ, (s = 1 ∨ s = -1) ∧ u ∈ Set.Icc (0 : ℝ) 1 ∧ p = ((1 - u) * s, -(u * s))}

/-- The half-twisted band over the box `φ` between the overcrossing arc of height `a` and the
undercrossing arc of height `b`: the straight segments, in the model, from `(s, 0)` at height
`a s` to `(0, -s)` at height `b (-s)`. -/
def band (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∃ s ∈ Set.Icc (-1 : ℝ) 1, ∃ u ∈ Set.Icc (0 : ℝ) 1,
    p = lift (φ ((1 - u) * s, -(u * s))) ((1 - u) * a s + u * b (-s))}

/-- A box about the crossing `x` of the link `L`: an orientation preserving smooth chart `φ` of the
square centred at `x`, in which the link consists of the arc over the horizontal axis at the
height `a`, positive inside and zero at both ends, and the arc over the vertical axis at the
height `b`, negative inside and zero at both ends. -/
def IsCrossingBox (L : Set (EuclideanSpace ℝ (Fin 3))) (x : EuclideanSpace ℝ (Fin 2))
    (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ → ℝ) : Prop :=
  φ (0, 0) = x ∧ ContDiff ℝ ∞ φ ∧ Set.InjOn φ square ∧
    (∀ p ∈ square, 0 < planeDet (fderiv ℝ φ p (1, 0)) (fderiv ℝ φ p (0, 1))) ∧
    Continuous a ∧ Continuous b ∧ a (-1) = 0 ∧ a 1 = 0 ∧ b (-1) = 0 ∧ b 1 = 0 ∧
    (∀ s ∈ Set.Ioo (-1 : ℝ) 1, 0 < a s ∧ b s < 0) ∧
    L ∩ vertProj ⁻¹' (φ '' square) =
      (fun s => lift (φ (s, 0)) (a s)) '' Set.Icc (-1) 1 ∪
        (fun s => lift (φ (0, s)) (b s)) '' Set.Icc (-1) 1

/-- The set `F` is an **all-`A` state surface** of the link `L` for the plane diagram `D`, the
vertical projection of `L`.

* Disjoint boxes about the crossings of `D` are given. Outside them `L` lies in the plane
  `z = 0`; in a box the overcrossing arc is above the plane and the undercrossing arc below.
* The all-`A` state circles are the diagram outside the boxes together with the corner segments
  of the `A`-smoothing, which turns clockwise from the overcrossing branch.
* Finitely many disjoint tame closed discs lie in `z ≤ 0`, each meeting the plane in its
  boundary circle only, and their boundary circles make up the state circles; they meet the bands of the
  boxes in the corner segments only.
* `F` is the union of these discs and of the half-twisted bands over the boxes.

See more: fkp-guts-surfaces-colored p.7
Convention: the projection sphere is the plane `z = 0` and the point at infinity, seen from above, the discs below it in `ℝ³`, each the flat unit disc in an open embedding of `ℂ × ℝ`; the link is in diagram position, in the plane off the crossing boxes, as every link with a diagram is up to isotopy. -/
def IsAllAStateSurface (D : PlaneDiagram n)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (F : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  D.IsProjectionOf L ∧
    ∃ (φ : D.crossings → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (a b : D.crossings → ℝ → ℝ),
      (∀ x : D.crossings, IsCrossingBox L.carrier x (φ x) (a x) (b x)) ∧
      Pairwise (fun x y => Disjoint (φ x '' square) (φ y '' square)) ∧
      (∀ p ∈ L.carrier, (∀ x, vertProj p ∉ φ x '' square) → p 2 = 0) ∧
      ∃ (m : ℕ) (Δ : Fin m → Metric.closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3)),
        (∀ j, Topology.IsEmbedding (Δ j)) ∧
        (∀ j, ∃ e : ℂ × ℝ → EuclideanSpace ℝ (Fin 3),
          Topology.IsOpenEmbedding e ∧
            ∀ z : Metric.closedBall (0 : ℂ) 1, e ((z : ℂ), 0) = Δ j z) ∧
        Pairwise (fun j k => Disjoint (Set.range (Δ j)) (Set.range (Δ k))) ∧
        (∀ j z, Δ j z 2 ≤ 0 ∧ (Δ j z 2 = 0 ↔ ‖(z : ℂ)‖ = 1)) ∧
        (⋃ j, Δ j '' {z | ‖(z : ℂ)‖ = 1}) =
          (fun q => lift q 0) '' (((⋃ i, Set.range (D i)) \ ⋃ x, φ x '' square) ∪
            ⋃ x, φ x '' cornerSegments) ∧
        (∀ j x, Set.range (Δ j) ∩ band (φ x) (a x) (b x) ⊆
          (fun q => lift q 0) '' (φ x '' cornerSegments)) ∧
        F = (⋃ j, Set.range (Δ j)) ∪ ⋃ x, band (φ x) (a x) (b x)

end Diagram.PlaneDiagram
