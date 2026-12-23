/-
Relabellings of the records of link diagrams as relabellings of their codes.
-/
import Canon.BarNatan.LinkCode
import Canon.BarNatan.Movie
import Canon.Lemmas.Diagram.Iso

/-!
# Relabellings of records and of codes

A relabelling of the record of a link diagram is a relabelling of the code of the diagram, which
keeps the directions of the darts.

## Main results

* `BarNatan.OrientedTangleDiagram.IsRelabelling.isIsoVia`
* `BarNatan.OrientedTangleDiagram.IsRelabelling.out_dartEquiv`
-/

namespace BarNatan

namespace OrientedTangleDiagram

variable {X Y : OrientedTangleDiagram []} {e : Fin X.numCrossings ≃ Fin Y.numCrossings}
  {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops}

/-- A relabelling of the record of a link diagram is a relabelling of its code. -/
theorem IsRelabelling.isIsoVia (h : X.IsRelabelling Y e r π) :
    (toPD X).IsIsoVia (toPD Y) e r := by
  refine ⟨by simpa [toPD] using Fintype.card_congr π, fun (c : Fin X.numCrossings)
      (i : Fin 4) => ?_,
    fun (c : Fin X.numCrossings) (i : Fin 4) => ?_⟩
  · show dartOf (Y.arcs.pair (Sum.inr ⟨e c, (i + r c : Fin 4)⟩)) = _
    rw [show (Sum.inr ⟨e c, (i + r c : Fin 4)⟩ : ArcEnd (Fin Y.numCrossings) (fun _ => 4) 0) =
      TangleDiagram.relabel e r (Sum.inr ⟨c, i⟩) from rfl, h.1]
    rcases hx : X.arcs.pair (Sum.inr ⟨c, i⟩) with q | ⟨c', i'⟩
    · exact q.elim0
    · have hd : (toPD X).edge (c, i) = (c', i') := congrArg dartOf hx
      erw [hd]
      rfl
  · show (decide (i + r c = 1 ∨ i + r c = 3) == Y.oddOver (e c)) =
      (decide (i = 1 ∨ i = 3) == X.oddOver c)
    rw [h.2.1]
    generalize r c = k
    revert i k
    cases X.oddOver c <;> decide

/-- A relabelling keeps the directions of the darts of the code. -/
theorem IsRelabelling.out_dartEquiv (h : X.IsRelabelling Y e r π) (d : X.toCode.1.Dart) :
    Y.toCode.2.out (h.isIsoVia.dartEquiv d) = X.toCode.2.out d :=
  h.2.2.1 (Sum.inr ⟨d.1, d.2⟩)

end OrientedTangleDiagram

end BarNatan
