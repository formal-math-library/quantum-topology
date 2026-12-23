/-
Reidemeister's theorem for plane knot diagrams: statement.
-/
import Canon.Knot.Basic
import Canon.Diagram.Projection
import Canon.Diagram.PlaneMoves
import Canon.Diagram.UnorientedMoves

/-!
# Reidemeister's theorem

Two knots in `ℝ³` are equivalent exactly when a diagram of the first can be transformed into a
diagram of the second by isotopies of the plane and Reidemeister moves.  The statement has three
parts: for unoriented knots, for oriented knots with all oriented forms of the moves, and the
existence of a proper subset of the oriented forms that is already sufficient.
-/

open scoped Manifold

namespace Diagram

/-- **Reidemeister's theorem.**  Let `K₁` and `K₂` be knots in `ℝ³`, given by parametrizations, and
let `D₁` and `D₂` be plane diagrams of `K₁` and of `K₂`, any two such diagrams.

1. `K₁` and `K₂` are equivalent as unoriented knots if and only if `D₁` can be transformed into
   `D₂`, both taken without their directions, by a finite sequence of isotopies of the plane and
   Reidemeister moves `Ω₁`, `Ω₂`, `Ω₃`.
2. `K₁` and `K₂` are equivalent as oriented knots if and only if `D₁` can be transformed into `D₂`
   by a finite sequence of isotopies of the plane and Reidemeister moves of any of the oriented
   forms; all diagrams of the sequence are directed and the steps keep the directions.
3. There is a set `S` of oriented forms of the moves, not containing all of them, such that part 2
   holds with the moves restricted to the forms in `S`.

Catalogue: qt-thm-reidemeister-theorem

First proved or stated (we believe): Reidemeister (1927), Elementare Begründung der Knotentheorie; Alexander, Briggs (1927), On types of knotted curves.
See more: cdm-vassiliev-book p.21

Convention: an unoriented knot is a parametrized knot up to changes of parameter of either kind; its diagrams are the diagrams of its two parametrized directions taken without their directions, and the relation of part 1 disregards the directions. -/
theorem reidemeister_theorem :
    (∀ (K₁ K₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
        (D₁ D₂ : PlaneDiagram 1), D₁.IsDiagramOf K₁ → D₂.IsDiagramOf K₂ →
        (K₁.UnorientedEquivalent K₂ ↔ D₁.UnorientedReidemeisterEquivalent D₂) ∧
          (K₁.Equivalent K₂ ↔ D₁.OrientedReidemeisterEquivalent D₂)) ∧
      ∃ S : Set (Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool), S ≠ Set.univ ∧
        ∀ (K₁ K₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
          (D₁ D₂ : PlaneDiagram 1), D₁.IsDiagramOf K₁ → D₂.IsDiagramOf K₂ →
          (K₁.Equivalent K₂ ↔ D₁.OrientedReidemeisterEquivalentWithin S D₂) := sorry

end Diagram
