/-
Diagrams with a link in general position that shows them.
-/
import Canon.BarNatan.PlaneRecord

/-!
# Drawn records

A drawn record is a diagram together with a link in general position whose projection it records.

## Main definitions

* `Lasagna.DrawnRecord`: a diagram with a frame that shows it.
* `Lasagna.DrawnRecord.link`: its link.
-/

noncomputable section

open BarNatan
open scoped Manifold

namespace Lasagna

/-- A diagram with a link in general position that shows it. -/
structure DrawnRecord : Type where
  /-- The diagram. -/
  diagram : OrientedTangleDiagram []
  /-- The link in general position. -/
  frame : Knot.Frame diagram.toCode
  /-- The link shows the diagram. -/
  shows' : diagram.IsPlaneRecord frame

/-- The underlying link. -/
abbrev DrawnRecord.link (X : DrawnRecord) :
    Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) X.frame.n :=
  X.frame.link

end Lasagna

end
