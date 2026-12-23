/-
The walk around the regions of a diagram code under a relabelling of the code.
-/
import Canon.Lemmas.Diagram.Iso

/-!
# The walk around the regions and relabellings

The permutation `D.rotPerm * D.edgePerm` of the darts of a code walks around the boundaries of the
regions of the diagram: two darts lie in one of its cycles exactly when the arcs that leave the
crossings at these darts have the same region on their right.  A relabelling of a code carries
this permutation of the one code to that of the other, and so respects its cycles.
-/

namespace Diagram

namespace PD

namespace IsIsoVia

variable {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}

/-- A relabelling of a code carries a step of the walk around the regions to a step of the walk
around the regions of the relabelled code. -/
theorem faceWalk_dartEquiv (h : D.IsIsoVia D' e r) (d : D.Dart) :
    (D'.rotPerm * D'.edgePerm) (h.dartEquiv d) = h.dartEquiv ((D.rotPerm * D.edgePerm) d) := by
  change D'.rot (D'.edge (h.dartEquiv d)) = h.dartEquiv (D.rot (D.edge d))
  rw [h.edge_dartEquiv, h.rot_dartEquiv]

/-- The walk around the regions of a relabelled code is the walk of the code, carried over by the
relabelling. -/
theorem faceWalk_eq_permCongr (h : D.IsIsoVia D' e r) :
    D'.rotPerm * D'.edgePerm = h.dartEquiv.permCongrHom (D.rotPerm * D.edgePerm) := by
  ext d : 1
  have := h.faceWalk_dartEquiv (h.dartEquiv.symm d)
  simpa [Equiv.permCongrHom] using this

/-- Two darts of a code have the same region on their right exactly when the darts that a
relabelling makes of them have. -/
theorem sameCycle_faceWalk_dartEquiv (h : D.IsIsoVia D' e r) (d d' : D.Dart) :
    (D'.rotPerm * D'.edgePerm).SameCycle (h.dartEquiv d) (h.dartEquiv d') ↔
      (D.rotPerm * D.edgePerm).SameCycle d d' := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, h.dartEquiv.injective ?_⟩
    rw [← hk, h.faceWalk_eq_permCongr, ← map_zpow]
    simp [Equiv.permCongrHom]
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [h.faceWalk_eq_permCongr, ← map_zpow, ← hk]
    simp [Equiv.permCongrHom]

end IsIsoVia

end PD

end Diagram
