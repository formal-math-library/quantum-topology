/-
Crossings between different components of a link diagram.
-/
import Canon.Diagram.Linking

/-!
# Mixed crossings

A crossing of a link diagram is mixed when its two strands belong to different components of the
link, and a self crossing otherwise.

## Main definition

* `Diagram.PD.IsMixedCrossing D c`: the crossing `c` is between two different components.
-/

namespace Diagram

namespace PD

/-- The crossing `c` of a link diagram is mixed: the component passing over at `c` and the
component passing under are different components of the link.

See more: batson-seed-link-splitting-spectral p.6 -/
def IsMixedCrossing (D : PD) (c : Fin D.numCrossings) : Prop :=
  D.overComponent c ≠ D.underComponent c

instance (D : PD) : DecidablePred D.IsMixedCrossing := fun c =>
  inferInstanceAs (Decidable (D.overComponent c ≠ D.underComponent c))

end PD

end Diagram
