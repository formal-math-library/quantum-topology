/-
Smoothing a crossing of a planar code gives a planar code.
-/
import Canon.Lemmas.Diagram.Resolve

/-!
# Smoothing a crossing keeps a code planar

The arcs of the code `D.resolve c b` are the arcs of `D` with the two arcs of the smoothing of
the crossing `c` cut out, so the smoothing of a crossing of a planar code is planar by
`Diagram.PD.IsPlanar.of_smoothed`, which compares the integer flows and their face potentials on
the two codes, without counting faces or pieces.

## Main results

* `Diagram.PD.IsPlanar.resolve`: smoothing a crossing of a planar code gives a planar code.
-/

namespace Diagram

namespace PD

/-- **Smoothing a crossing of a planar code gives a planar code.**  Whichever of its two
smoothings replaces the crossing `c` of a planar code `D`, the resulting code is planar. -/
theorem IsPlanar.resolve {D : PD} (hD : D.IsPlanar) (c : D.Crossing) (b : Bool) :
    (D.resolve c b).IsPlanar :=
  hD.of_smoothed c (fun _ => b) (skip c) (skip_injective c) (skip_ne c)
    (fun d hd => ⟨unskip c d hd, skip_unskip c d hd⟩)
    fun x => (D.resolveDart_edge c b x).trans (congrFun (D.resolveEdge_eq_detach c b) _)

end PD

end Diagram
