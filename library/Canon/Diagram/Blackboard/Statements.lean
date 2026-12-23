/-
The framed Reidemeister theorem.
-/
import Canon.Diagram.Blackboard
import Canon.Diagram.PlaneMoves

/-!
# The framed Reidemeister theorem

Statement of the Reidemeister theorem for knot diagrams with the blackboard framing: two such
diagrams present isotopic framed knots exactly when they are related by isotopies of the plane,
the framed first move and the second and third Reidemeister moves.
-/

namespace Diagram

namespace PlaneDiagram

/-- The framed Reidemeister theorem.  Let `D₁` and `D₂` be knot diagrams in the plane.  With the
blackboard framing each of them presents a framed knot: there is a framed knot of which `D₁` is the
picture and there is one of which `D₂` is the picture.  Let `K₁` and `K₂` be any framed knots that
`D₁` and `D₂` present in this way.  Then `K₁` and `K₂` are isotopic as framed knots if and only if
`D₁` can be transformed into `D₂` by a finite sequence of isotopies of the plane, framed first
moves `FΩ₁` and Reidemeister moves `Ω₂` and `Ω₃`.  Moreover a first Reidemeister move `Ω₁` cannot
take the place of `FΩ₁`: if `D₁` and `D₂` differ by one move `Ω₁`, then `K₁` and `K₂` are not
isotopic as framed knots.

Catalogue: qt-thm-framed-reidemeister-theorem

Convention: diagrams and framed knots are directed by their parametrizations and the moves keep the directions, the knots of the source being oriented unless said otherwise.
First proved or stated (we believe): Trace (1983), On the Reidemeister moves of a classical knot. -/
theorem framed_reidemeister (D₁ D₂ : PlaneDiagram 1) :
    (∃ K₁ : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1, D₁.IsBlackboardProjectionOf K₁) ∧
      (∃ K₂ : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1, D₂.IsBlackboardProjectionOf K₂) ∧
        ∀ K₁ K₂ : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
          D₁.IsBlackboardProjectionOf K₁ → D₂.IsBlackboardProjectionOf K₂ →
            (K₁.IsotopicB K₂ ↔ D₁.FramedReidemeisterEquivalent D₂) ∧
              (D₁.IsOmega1 D₂ → ¬ K₁.IsotopicB K₂) := sorry

end PlaneDiagram

end Diagram
