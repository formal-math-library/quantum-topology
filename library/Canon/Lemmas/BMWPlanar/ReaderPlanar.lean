/-
The code read off a list of slices labelled by `R` and `Q` is planar.
-/
import Canon.Lemmas.BMWPlanar.Bridge
import Canon.Lemmas.BMWPlanar.ReaderFlow
import Canon.Lemmas.Diagram.PlanarityCriterion

/-!
# The code of a list of named slices is planar

A diagram code is planar when every integer flow on it has a face potential
(`Diagram.PD.isPlanar_of_flows_coboundaries`).  For a code that has the arcs of the state read off
a list of named slices (`PlanarAlgebraB.BMW.Model.Presents`), the slices themselves provide the
potential (`PlanarAlgebraB.BMW.Model.exists_flow_potential`).

## Main result

* `PlanarAlgebraB.BMW.Model.Presents.isPlanar`: a code that has the arcs of the state read off an
  admissible list of named slices is planar.
-/

namespace PlanarAlgebraB

namespace BMW

namespace Model

open Diagram

/-- **The code of a list of named slices is planar.**  A code that has the arcs of the state read
off an admissible list of named slices is planar: every integer flow on the code has a face
potential. -/
theorem Presents.isPlanar {nw : List (ℕ × Slice Label)} (hadm : Admissible nw) {fl : List Bool}
    {D : PD} (hD : Presents (boxNames nw) fl (runWord nw init) D) : D.IsPlanar :=
  D.isPlanar_of_flows_coboundaries fun z hz hc =>
    exists_flow_potential hadm hD.num hD.apply_pt z hz hc

end Model

end BMW

end PlanarAlgebraB
