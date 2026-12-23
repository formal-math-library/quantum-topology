/-
Placing oriented tangle diagrams into the holes of an oriented planar arc diagram: results exist.
-/
import Canon.Lemmas.BarNatan.OrientedSubstExists
import Canon.Lemmas.BarNatan.WireAct

/-!
# Placing oriented tangle diagrams into holes: existence of a result

Oriented tangle diagrams can always be placed into the holes of an oriented planar arc diagram:
the relation `BarNatan.OrientedPlanarArcCode.IsActOriented` is total.

## Main results

* `BarNatan.OrientedPlanarArcCode.exists_isActOriented`: every record of an oriented planar arc
  diagram and all oriented tangle diagrams for its holes have a result.
-/

namespace BarNatan

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}

/-- Oriented tangle diagrams can be placed into the holes of an oriented planar arc diagram. -/
theorem OrientedPlanarArcCode.exists_isActOriented (D : OrientedPlanarArcCode (Fin d) ss s)
    (T : ∀ i, OrientedTangleDiagram (ss i)) : ∃ U : OrientedTangleDiagram s, D.IsActOriented T U := by
  obtain ⟨F, hF⟩ := D.exists_isSubst (fun i => (T i).outside) finSigmaFinEquiv
  exact ⟨_, F, hF, rfl⟩

end BarNatan
