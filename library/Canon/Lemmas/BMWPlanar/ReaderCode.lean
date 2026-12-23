/-
The code read off a closed network labelled by `R` and `Q` has the arcs of its strand state.
-/
import Canon.PlanarAlgebra.BMW.LinkDiagram
import Canon.Lemmas.BMWPlanar.Bridge

/-!
# The code of a closed network and its strand state

The reading of a closed list of slices has the arcs of the strand state of the list
(`PlanarAlgebraB.BMW.Model.reads_foldl_readSlice`).  This file says the same of the code
`PlanarAlgebraB.BMW.diagramOfWord` that is made of the reading.

## Main results

* `PlanarAlgebraB.BMW.presents_diagramOfWord`: the code read off a closed network has the arcs of
  the strand state of the network, for every admissible choice of names.
-/

namespace PlanarAlgebraB

namespace BMW

open Model in
/-- **The code read off a closed network has the arcs of its strand state**, for every
admissible choice of names: its crossings are the boxes, in the order in which they are read,
the arc at an end point of a box ends where the string of the network at this end point ends,
its components without crossings are the closed strings without boxes, and the flags of its
crossings are the labels of the boxes. -/
theorem presents_diagramOfWord {s : Bool} {nw : List (ℕ × Slice Label)}
    (hadm : Model.Admissible nw) (hv : Valid s 0 (nw.map Prod.snd) 0) :
    Model.Presents (Model.boxNames nw) (Model.boxFlags (nw.map Prod.snd))
      (Model.runWord nw Model.init) (diagramOfWord (nw.map Prod.snd)) := by
  have hvv : Valid false 0 (nw.map Prod.snd) 0 ∨ Valid true 0 (nw.map Prod.snd) 0 := by
    cases s
    · exact Or.inl hv
    · exact Or.inr hv
  have h := reads_foldl_readSlice hadm hv
  have hfl := flags_foldl (nw.map Prod.snd) ([], [], 0, [], 0)
  rw [List.nil_append] at hfl
  unfold diagramOfWord
  rw [dif_pos hvv, ← hfl]
  exact ⟨h.num, h.edge, h.loops, fun _ => rfl⟩

end BMW

end PlanarAlgebraB
