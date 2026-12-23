import Canon.Diagram.TangencyMove
import Canon.Diagram.PlaneMoves.Sanity

/-!
# Tests for the tangency move of plane diagrams

The example of the source: two disjoint circles, a diagram `D` without crossings, and the two
diagrams `D₁` in which one circle is pushed over, or under, the other, each with exactly the two
new crossings; the move is seen in an explicit disc, and it passes from `D₁` back to `D`.
Non-examples: a diagram does not differ from itself by the move; the clasp, two circles which
cross twice with different circles on top, is not obtained from the disjoint circles; a curl
inserted in a circle is not a tangency move.  Properties: the relation is symmetric; one diagram
has exactly two crossings more than the other; the two new crossings have opposite signs, so the
writhe is kept; the link of the diagram is kept.  The relation is the second of the three
Reidemeister moves.
-/

namespace Diagram

namespace PlaneDiagram

open Witness

variable {n : ℕ} {D D₁ : PlaneDiagram n}

/-! ### The second Reidemeister move -/

/-- The tangency move is the second of the three Reidemeister moves of plane diagrams. -/
theorem isPlaneTangencyMove_iff_isOmega2 : D.IsPlaneTangencyMove D₁ ↔ D.IsOmega2 D₁ :=
  Iff.rfl

/-- A tangency move is a Reidemeister move. -/
theorem IsPlaneTangencyMove.isReidemeisterMove (h : D.IsPlaneTangencyMove D₁) :
    D.IsReidemeisterMove D₁ :=
  Or.inr (Or.inl h)

/-! ### The example of two circles -/

/-- **The example with `n = 2`**: the two disjoint circles and the diagram in which one of them
is pushed over the other differ by the tangency move; so do the two disjoint circles and the
diagram in which it is pushed under the other. -/
theorem isPlaneTangencyMove_bigonDiagram (o₁ o₂ : Bool) :
    (bigonDiagram false o₁ o₂).IsPlaneTangencyMove (bigonDiagram true true true) ∧
      (bigonDiagram false o₁ o₂).IsPlaneTangencyMove (bigonDiagram true false false) :=
  ⟨isOmega2_bigonDiagram o₁ o₂, isOmega2_bigonDiagram_under o₁ o₂⟩

/-- **From `D₁` back to `D`**: pulling the circle back off the other one is the tangency move
as well. -/
theorem isPlaneTangencyMove_bigonDiagram_symm (o₁ o₂ : Bool) :
    (bigonDiagram true true true).IsPlaneTangencyMove (bigonDiagram false o₁ o₂) :=
  (isOmega2_bigonDiagram o₁ o₂).symm

/-- **The crossings of the example**: the diagram `D` of the two disjoint circles has no
crossing, and each of the two diagrams `D₁` has exactly the two new crossings. -/
theorem crossingNumber_bigonDiagram_isPlaneTangencyMove (o₁ o₂ : Bool) :
    (bigonDiagram false o₁ o₂).crossingNumber = 0 ∧
      (bigonDiagram true true true).crossingNumber = 2 ∧
      (bigonDiagram true false false).crossingNumber = 2 :=
  ⟨crossingNumber_bigonDiagram_false _ _, crossingNumber_bigonDiagram_true _ _,
    crossingNumber_bigonDiagram_true _ _⟩

/-- **The move of the example in an explicit disc**: in the closed disc with centre `bigonCentre`
and radius `5/3` the arc `[π/2, 3π/2]` of the second circle is pushed over the arc `[-π/2, π/2]`
of the first, and the two arcs meet in the two new crossings, at the stated parameters. -/
theorem addsBigon_bigonDiagram_isPlaneTangencyMove (o₁ o₂ : Bool) :
    (bigonDiagram false o₁ o₂).IsPlaneTangencyMove (bigonDiagram true true true) ∧
      AddsBigon (bigonDiagram false o₁ o₂) (bigonDiagram true true true) bigonCentre (5 / 3) 1 0
        (Real.pi / 2) (3 * Real.pi / 2) (-(Real.pi / 2)) (Real.pi / 2)
        (2 * Real.pi / 3, Real.pi / 3) (4 * Real.pi / 3, -(Real.pi / 3)) :=
  isOmega2_bigonDiagram_addsBigon o₁ o₂

/-! ### Non-examples -/

/-- A diagram does not differ from itself by the tangency move. -/
theorem not_isPlaneTangencyMove_self (D : PlaneDiagram n) : ¬ D.IsPlaneTangencyMove D :=
  not_isOmega2_self D

/-- **One arc passes entirely over the other**: the clasp, in which the two circles cross twice
with a different circle on top at each crossing, is not obtained from the two disjoint circles
by the tangency move. -/
theorem not_isPlaneTangencyMove_clasp (o₁ o₂ : Bool) :
    ¬ (bigonDiagram false o₁ o₂).IsPlaneTangencyMove (bigonDiagram true true false) :=
  not_isOmega2_clasp o₁ o₂

/-- A curl inserted in the round circle is not a tangency move: it makes one new crossing. -/
theorem not_isPlaneTangencyMove_kinkDiagram (r₁ r₂ : Bool) :
    ¬ (kinkDiagram false false r₁ r₂).IsPlaneTangencyMove (kinkDiagram true false r₁ r₂) :=
  fun h => by
    have e := IsOmega2.crossingNumber h
    rw [crossingNumber_kinkDiagram_true_false, crossingNumber_kinkDiagram_false_false] at e
    omega

/-! ### Properties -/

/-- The move passes from `D` to `D₁` and from `D₁` back to `D`. -/
theorem IsPlaneTangencyMove.symm (h : D.IsPlaneTangencyMove D₁) : D₁.IsPlaneTangencyMove D :=
  Or.symm h

/-- **`n - 2` and `n` double points**: of two diagrams which differ by the tangency move, one has
exactly two crossings more than the other. -/
theorem IsPlaneTangencyMove.crossingNumber (h : D.IsPlaneTangencyMove D₁) :
    D₁.crossingNumber = D.crossingNumber + 2 ∨ D.crossingNumber = D₁.crossingNumber + 2 :=
  IsOmega2.crossingNumber h

/-- The two new crossings have opposite signs: the tangency move keeps the writhe. -/
theorem IsPlaneTangencyMove.writhe_eq (h : D.IsPlaneTangencyMove D₁) : D₁.writhe = D.writhe :=
  writhe_eq_of_isOmega2 h

section Links

open scoped Manifold

variable {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- The tangency move keeps the link: the two diagrams are diagrams of the same links. -/
theorem IsPlaneTangencyMove.isDiagramOf_iff (h : D.IsPlaneTangencyMove D₁) :
    D.IsDiagramOf L ↔ D₁.IsDiagramOf L :=
  isDiagramOf_iff_of_isReidemeisterMove (Or.inr (Or.inl h))

end Links

end PlaneDiagram

end Diagram
