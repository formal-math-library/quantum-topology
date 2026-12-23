/-
Movies that only relabel the records of their frames.
-/
import Canon.BarNatan.TangleIsotopy

/-!
# Movies of relabellings

A movie in which nothing happens still gives new names to the marked points of the arcs and to the
closed curves without crossings.

## Main definitions and results

* `BarNatan.TangleStep.exists_eq_relabel`: a step without an elementary string interaction is a
  relabelling.
* `BarNatan.TangleMovie.Renames`: a movie consists of relabellings.
-/

namespace BarNatan

variable {s : List Bool} {X Y : OrientedTangleDiagram s}

namespace TangleStep

/-- A step without an elementary string interaction is a relabelling. -/
theorem exists_eq_relabel (t : TangleStep X Y) (ht : t.interaction = none) :
    ∃ e r π h, t = .relabel e r π h := by
  cases t with
  | act => cases ht
  | relabel e r π h => exact ⟨e, r, π, h, rfl⟩

/-- A relabelling keeps a closed curve under its new number. -/
theorem eq_of_keeps_relabel {e : Fin X.numCrossings ≃ Fin Y.numCrossings}
    {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops}
    {h : X.IsRelabelling Y e r π} {l : Fin X.arcs.loops} {u : Y.arcs.Mark}
    (hu : (TangleStep.relabel e r π h).Keeps (Sum.inr l) u) : u = Sum.inr (π l) := by
  rcases hu with hu | hu
  · exact hu.symm
  · rcases u with x | l'
    · exact nomatch hu
    · exact hu.symm

end TangleStep

/-- The movie `m` consists of relabellings, which together carry the marked points of the arcs by
`f` and the closed curves without crossings by `π`. -/
inductive TangleMovie.Renames : ∀ {Y : OrientedTangleDiagram s}, TangleMovie X Y →
    (ArcEnd (Fin X.numCrossings) (fun _ => 4) s.length →
      ArcEnd (Fin Y.numCrossings) (fun _ => 4) s.length) →
    (Fin X.arcs.loops ≃ Fin Y.arcs.loops) → Prop
  | nil : Renames (TangleMovie.nil X) id (Equiv.refl _)
  | snoc {Y Z : OrientedTangleDiagram s} {m : TangleMovie X Y} {f π} (hm : Renames m f π)
      {e : Fin Y.numCrossings ≃ Fin Z.numCrossings} {r : Fin Y.numCrossings → Fin 4}
      {ρ : Fin Y.arcs.loops ≃ Fin Z.arcs.loops} (h : Y.IsRelabelling Z e r ρ) :
      Renames (m.snoc (.relabel e r ρ h)) (TangleDiagram.relabel e r ∘ f) (π.trans ρ)

end BarNatan
