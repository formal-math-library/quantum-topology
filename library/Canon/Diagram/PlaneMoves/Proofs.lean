/-
Reidemeister's theorem for plane knot diagrams: proof.
-/
import Canon.Diagram.PlaneMoves.Statements
import Canon.Lemmas.Diagram.PlaneReidemeister
import Canon.Lemmas.Diagram.ReidemeisterOfProjections

/-!
# Reidemeister's theorem: proof

The statement of `Canon.Diagram.PlaneMoves.Statements` is `Diagram.reidemeister_theorem`.  Its
easy direction is the fact that isotopies of the plane and Reidemeister moves of diagrams come
from isotopies of links.  The hard direction follows a smooth isotopy of knots through its
vertical projection: `Diagram.orientedReidemeisterEquivalentWithin_of_isotopic`.
-/

open scoped Manifold

namespace Diagram

/-- **Reidemeister's theorem**, for unoriented knots, for oriented knots with all oriented forms
of the moves, and with a proper subset of the oriented forms; proved.

Route: the source states the theorem without proof and refers to Reidemeister, to Prasolov and
Sossinsky, to Burde and Zieschang and to Murasugi, who work with polygonal knots and triangle
moves.  Here knots are smooth, and the proof is by general position of a smooth isotopy.
If: two links with a common diagram are isotopic (`Diagram.PlaneDiagram.IsDiagramOf.isotopic`),
an isotopy of the plane changes the links of a diagram at most by the numbering of their
components (`Diagram.PlaneDiagram.NumberedIsotopic.isDiagramOf`,
`Diagram.PlaneDiagram.PlaneIsotopic.exists_isDiagramOf_iff`), and a move in a round disc does not
change them (`Diagram.PlaneDiagram.IsReidemeisterMove.isDiagramOf_iff`); so the links of equivalent
diagrams agree up to this numbering
(`Diagram.PlaneDiagram.ReidemeisterEquivalent.exists_isDiagramOf_iff`), and knots with equivalent
diagrams are isotopic (`Diagram.PlaneDiagram.ReidemeisterEquivalent.isotopic`,
`Diagram.PlaneDiagram.OrientedReidemeisterEquivalent.isotopic`,
`Diagram.PlaneDiagram.OrientedReidemeisterEquivalentWithin.isotopic`).  Without directions: an
isotopy of the plane that disregards the directions is one that keeps them after the reversal of
some curves, which reverses the same components of the links of the diagram
(`Diagram.PlaneDiagram.IsDiagramOf.reorient`), so links with diagrams equivalent as diagrams
without directions are equivalent as unoriented links
(`Diagram.PlaneDiagram.UnorientedReidemeisterEquivalent.unorientedEquivalent`); conversely a
diagram is related to its reverse (`Diagram.PlaneDiagram.unorientedReidemeisterEquivalent_reverse`)
and the relation for directed diagrams is contained in the one for diagrams without directions
(`Diagram.PlaneDiagram.ReidemeisterEquivalent.unorientedReidemeisterEquivalent`), so the
unoriented case follows from the oriented one applied to the knot or to its reverse.
Only if (`Diagram.orientedReidemeisterEquivalentWithin_of_isotopic`): a smooth isotopy between
links with regular projections is perturbed, keeping the heights, to one whose projection is in
general position except at finitely many times, at each of which it has one nondegenerate cusp,
tangency or triple point (`Diagram.exists_generic_isotopy`, by parametric transversality for
multijets).  Between these times the diagrams are plane isotopic, curve by curve
(`Diagram.numberedIsotopic_of_family`, by isotopy extension in the plane).  At such a time the
link shortly after is compared with a hybrid link, which agrees with it near the point of the
event and with the link shortly before elsewhere (`Diagram.exists_hybrid_numberedIsotopic`); the
diagram of the hybrid differs from the diagram before by one move in a round disc
(`Diagram.IsCuspTime.exists_isOmega1`, `Diagram.IsTangencyTime.exists_isOmega2`,
`Diagram.IsTripleTime.exists_isForwardMove`, the three branches of a triple point being listed
from the top to the bottom by `Diagram.IsTripleTime.exists_height_lt`).  The induction over the
event times is `Diagram.numberedEquivalentWithin_of_finite_events`; all these isotopies of the
plane keep the numbering of the curves (`Diagram.numberedEquivalentWithin_of_isotopic`), which
is then forgotten.  Smaller set: all oriented forms except the third move with three positive
crossings.  A triple point at which the
upper strand crosses the middle one positively, in particular one with three positive crossings,
is avoided by a half-twist of the upper strand about the crossing of the other two
(`Diagram.IsTripleTime.exists_detour`); the isotopy so obtained has no positive triple point, and
this survives the perturbation to general position
(`Diagram.NoPositiveTriple.exists_pos_forall_close`,
`Diagram.numberedEquivalentWithin_of_noPositiveTriple`).  The passage from projections
of isotopic knots to the statement is `Diagram.reidemeister_theorem_of_projections`.
Departures: smooth knots and general position of an isotopy instead of polygonal knots and
triangle moves; the sufficient proper subset is not the one the source gives later in terms of
Gauss diagrams, only some proper subset is claimed. -/
theorem reidemeister_theorem_proved :
    (∀ (K₁ K₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
        (D₁ D₂ : PlaneDiagram 1), D₁.IsDiagramOf K₁ → D₂.IsDiagramOf K₂ →
        (K₁.UnorientedEquivalent K₂ ↔ D₁.UnorientedReidemeisterEquivalent D₂) ∧
          (K₁.Equivalent K₂ ↔ D₁.OrientedReidemeisterEquivalent D₂)) ∧
      ∃ S : Set (Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool), S ≠ Set.univ ∧
        ∀ (K₁ K₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
          (D₁ D₂ : PlaneDiagram 1), D₁.IsDiagramOf K₁ → D₂.IsDiagramOf K₂ →
          (K₁.Equivalent K₂ ↔ D₁.OrientedReidemeisterEquivalentWithin S D₂) :=
  reidemeister_theorem_of_projections
    (S₀ := {Sum.inr (Sum.inr (true, true, true))}ᶜ)
    (fun h => (Set.eq_univ_iff_forall.1 h (Sum.inr (Sum.inr (true, true, true)))) rfl)
    fun _ _ _ _ h hD hD' => orientedReidemeisterEquivalentWithin_of_isotopic h hD hD'

end Diagram
