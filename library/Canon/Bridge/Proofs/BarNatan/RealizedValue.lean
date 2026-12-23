import Canon.Bridge.Proofs.BarNatan.IsotopyReading
import Canon.Bridge.Proofs.BarNatan.MoveReading

/-!
# The twisted value of an elementary cobordism

A step all of whose readings have the value as their map, as those of an isotopy of the plane, a
birth or a death do, has its twisted value.

## Main results

* `Knot.MovieStep.hasTwistedValue_of_isStepValue`.
-/

noncomputable section

open CategoryTheory

namespace Knot.MovieStep

open Canon Canon.BarNatan Canon.LinkHomology

variable {X Y : Σ P : Diagram.PD, P.Orientation} {s : MovieStep X Y} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link}

/-- A step all of whose readings have the value as their map has its twisted value. -/
theorem hasTwistedValue_of_isStepValue
    (h : ∀ μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2),
      μ.Underlies s → IsStepValue μ F G E) : s.HasTwistedValue F G E :=
  fun μ _ _ _ hc hc' hμ _ hcc hg =>
    exists_twistedValue_of_isStepValue (h μ hμ) μ.isTwistNatural hc hc' hcc hg

end Knot.MovieStep

end
