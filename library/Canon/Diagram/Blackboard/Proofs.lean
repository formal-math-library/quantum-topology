/-
The framed Reidemeister theorem: proof.
-/
import Canon.Diagram.Blackboard.Statements
import Canon.Lemmas.Diagram.BlackboardLift
import Canon.Lemmas.Diagram.FramedReidemeister
import Canon.Lemmas.Diagram.MoveCurls
import Canon.Lemmas.Diagram.PlaneReidemeister
import Canon.Lemmas.Knot.FramedTwistLinking

/-!
# The framed Reidemeister theorem: proof

The statement of `Canon.Diagram.Blackboard.Statements` is
`Diagram.PlaneDiagram.framed_reidemeister`.  Framed knots whose knots are isotopic are isotopic
exactly when their self-linking numbers agree, and the self-linking number of the blackboard
framing is the writhe of the diagram.  So the theorem is Reidemeister's theorem together with the
count of the writhe: the framed moves keep the writhe, a first move changes it by one, and
diagrams of the same writhe that are related by Reidemeister moves are related by framed moves.
-/

namespace Diagram

namespace PlaneDiagram

/-- **The framed Reidemeister theorem**, with the remark that a first move cannot replace the
framed first move; proved.

Route: the source states the theorem without proof.  Existence: every plane diagram is the
vertical projection of a link (`Diagram.PlaneDiagram.exists_isProjectionOf`), and the horizontal
normals of this link are a blackboard framing of it (`Diagram.horizontalFramed`,
`Diagram.inner_leftNormal_self`).  The proof of the equivalence compares framed knots through
their self-linking numbers.  For diagrams with the blackboard framing the framed knots are
isotopic exactly when the knots are isotopic and the writhes agree
(`Diagram.PlaneDiagram.IsProjectionOf.framed_isotopic_iff_toLink_and_writhe_eq`): the writhe of
the diagram is an invariant of the framed knot
(`Diagram.PlaneDiagram.IsProjectionOf.writhe_eq_of_framed_isotopic`), framed knots on isotopic
knots with the same self-linking number are isotopic
(`Knot.FramedLink.isotopic_of_isotopic_toLink_of_linkingIntegral_eq`), and for the blackboard
framing this number is the writhe
(`Diagram.PlaneDiagram.IsProjectionOf.exists_pos_linkingIntegral_pushoff`).  If: isotopies of the
plane, framed first moves and second and third moves keep the knot up to isotopy
(`Diagram.PlaneDiagram.FramedReidemeisterEquivalent.isotopic`) and keep the writhe
(`Diagram.PlaneDiagram.FramedReidemeisterEquivalent.writhe_eq`).  Only if: by Reidemeister's
theorem the diagrams of isotopic knots are related by isotopies of the plane and Reidemeister
moves of all oriented forms (`Diagram.orientedReidemeisterEquivalent_of_isotopic`), and such
diagrams of the same writhe are related by the framed moves
(`Diagram.PlaneDiagram.OrientedReidemeisterEquivalent.framedReidemeisterEquivalent_of_writhe_eq`).
For this trade every first move is paid for by a standard kink (`Diagram.PlaneDiagram.Curled`,
`Diagram.PlaneDiagram.exists_curled`) placed elsewhere on the knot: a standard kink can be slid
along the knot and through crossings by second and third moves
(`Diagram.PlaneDiagram.Curled.framedReidemeisterEquivalent`; an isotopy of links without vertical
tangents gives no first move, `Diagram.framedReidemeisterEquivalent_of_noCusp`), it is carried
along by each of the framed moves (`Diagram.PlaneDiagram.exists_curled_of_generator`), adding it
is a first move of its oriented form (`Diagram.PlaneDiagram.exists_curled_isForwardMove`), a
first move followed by a standard kink of the same turning sense and of the opposite sign is a
framed first move (`Diagram.PlaneDiagram.IsForwardMove.exists_isFOmega1_of_placed`), and two
standard kinks of opposite turning sense cancel by Whitney's trick
(`Diagram.KinkCancel.exists_curled_cancel`, from
`Diagram.RegularHomotopy.framedReidemeisterEquivalent_of_eq_off_arc`); the bookkeeping of the
kinks by their signs is `Diagram.PlaneDiagram.framedReidemeisterEquivalent_of_curled`.  Remark: a
first move changes the writhe by one (`Diagram.PlaneDiagram.IsOmega1.writhe_eq_add_or_sub`).
Departures: knots are smooth and Reidemeister's theorem is used in its smooth form; the moves are
taken in all their oriented forms, as in the statement. -/
theorem framed_reidemeister_proved (D₁ D₂ : PlaneDiagram 1) :
    (∃ K₁ : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1, D₁.IsBlackboardProjectionOf K₁) ∧
      (∃ K₂ : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1, D₂.IsBlackboardProjectionOf K₂) ∧
        ∀ K₁ K₂ : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
          D₁.IsBlackboardProjectionOf K₁ → D₂.IsBlackboardProjectionOf K₂ →
            (K₁.IsotopicB K₂ ↔ D₁.FramedReidemeisterEquivalent D₂) ∧
              (D₁.IsOmega1 D₂ → ¬ K₁.IsotopicB K₂) := by
  -- every diagram with the blackboard framing presents a framed knot
  have hex : ∀ D : PlaneDiagram 1, ∃ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
      D.IsBlackboardProjectionOf K := fun D => by
    obtain ⟨L, hL⟩ := D.exists_isProjectionOf
    exact ⟨horizontalFramed L hL.deriv_horizontal, hL, fun _ _ => ⟨rfl, inner_leftNormal_self _⟩⟩
  refine ⟨hex D₁, hex D₂, fun K₁ K₂ h₁ h₂ => ?_⟩
  have key := h₁.1.framed_isotopic_iff_toLink_and_writhe_eq h₁.2 h₂.1 h₂.2
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun hmove hiso => ?_⟩
  · -- a framed isotopy gives a sequence of framed moves
    obtain ⟨hL, hw⟩ := key.1 h
    exact (orientedReidemeisterEquivalent_of_isotopic h₁.1 h₂.1
      hL).framedReidemeisterEquivalent_of_writhe_eq hw
  · -- a sequence of framed moves gives a framed isotopy
    exact key.2 ⟨h.isotopic h₁.1 h₂.1, h.writhe_eq.symm⟩
  · -- a first move changes the writhe
    have e := (key.1 hiso).2
    rcases hmove.writhe_eq_add_or_sub with e' | e' <;> omega

end PlaneDiagram

end Diagram
