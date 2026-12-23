/-
The joins of a relabelling of a diagram on the codes.
-/
import Canon.Bridge.Proofs.BarNatan.RelabelStep
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ActJoins

/-!
# The joins of a relabelling

A relabelling of a diagram joins a marked point of the code to its image under the relabelling of
the codes and to nothing else.

## Main results

* `ClarkMorrisonWalker.relabelJoin_iff`.
-/

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan
open BarNatan.OrientedTangleDiagram (toPD toOrientation)
open Canon.LinkHomology (MarkedPoint)

variable {X Y : OrientedTangleDiagram []} {e : Fin X.numCrossings ≃ Fin Y.numCrossings}
  {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops}

/-- A marked point goes to the renamed point of the oriented code. -/
theorem codePoint_point_relabelling (h : X.IsRelabelling Y e r π)
    (p : MarkedPoint X.linkCode.toUnorientedDiagram) :
    codePoint Y (h.relabelling.point p) =
      Sum.map (fun y => OrientedTangleDiagram.dartOf
        (TangleDiagram.relabel e r (Sum.inr ⟨y.1, y.2⟩))) π (codePoint X p) := by
  rcases p with x | n
  · exact congrArg Sum.inl (h.slotDart_map x)
  · rfl

/-- **The joins of a relabelling** are the pairs of a marked point and its image. -/
theorem relabelJoin_iff (h : X.IsRelabelling Y e r π)
    (u v : MarkedPoint X.linkCode.toUnorientedDiagram ⊕
      MarkedPoint Y.linkCode.toUnorientedDiagram) :
    RelabelJoin e r π (Sum.map (codePoint X) (codePoint Y) u)
        (Sum.map (codePoint X) (codePoint Y) v) ↔
      ∃ p, u = Sum.inl p ∧ v = Sum.inr (h.relabelling.point p) := by
  constructor
  · rintro ⟨w, hu, hv⟩
    obtain ⟨p, rfl⟩ := (codePoint X).surjective w
    rw [← codePoint_point_relabelling h p] at hv
    refine ⟨p, ?_, ?_⟩
    · rcases u with p' | q'
      · exact congrArg Sum.inl ((codePoint X).injective (Sum.inl_injective hu))
      · exact absurd hu Sum.inr_ne_inl
    · rcases v with p' | q'
      · exact absurd hv Sum.inl_ne_inr
      · exact congrArg Sum.inr ((codePoint Y).injective (Sum.inr_injective hv))
  · rintro ⟨p, rfl, rfl⟩
    exact ⟨codePoint X p, rfl, congrArg Sum.inr (codePoint_point_relabelling h p)⟩

end ClarkMorrisonWalker
