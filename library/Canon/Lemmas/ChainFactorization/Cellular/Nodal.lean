/-
The conditions on a list that presents a nodal surface, by name.
-/
import Canon.ChainFactorization.SurfaceCells

/-!
# The conditions on a nodal surface

`ChainFactorization.CellList.IsNodal` lists the conditions under which a list of items presents a
nodal surface made of discs and annuli.  Here each of them gets a name.
-/

universe u

namespace ChainFactorization.CellList.IsNodal

variable {L : Type u} {α β : OpenClosedBoundary L} {l : CellList α β} (h : l.IsNodal)
include h

/-- A stable nodal surface is a surface in `G(α, β)`. -/
theorem isSurface (hs : l.IsStable) : l.IsSurface := ⟨h, hs⟩

/-- The slots are distinct. -/
theorem nodup_slots : l.slots.Nodup := h.1

/-- Every slot is met by exactly one edge or boundary. -/
theorem ends_perm : (l.flatMap CellItem.ends).Perm l.slots := h.2.1

/-- Every outgoing circle belongs to one annulus. -/
theorem annulus_perm : (l.filterMap CellItem.annulusIndex).Perm (List.finRange β.numClosed) :=
  h.2.2.1

/-- Every incoming circle occurs once. -/
theorem closedIn_perm :
    ((l.filterMap CellItem.closedInIndex).map Prod.fst).Perm (List.finRange α.numClosed) :=
  h.2.2.2.1

/-- Every incoming interval occurs once. -/
theorem openIn_perm :
    ((l.filterMap CellItem.openInIndex).map Prod.fst).Perm (List.finRange α.numOpen) :=
  h.2.2.2.2.1

/-- Every outgoing interval occurs once. -/
theorem openOut_perm :
    ((l.filterMap CellItem.openOutIndex).map Prod.fst).Perm (List.finRange β.numOpen) :=
  h.2.2.2.2.2.1

/-- A disc that is listed with a word has a slot. -/
theorem disc_ne_nil : ∀ w, CellItem.disc w ∈ l → w ≠ [] := h.2.2.2.2.2.2.1

/-- An annulus has a slot. -/
theorem annulus_ne_nil : ∀ c w, CellItem.annulus c w ∈ l → w ≠ [] := h.2.2.2.2.2.2.2.1

/-- The branes agree along the free boundaries that pass a node. -/
theorem edge_labels : ∀ a b, CellItem.edge a b ∈ l →
    l.labelAfter a = l.labelBefore b ∧ l.labelAfter b = l.labelBefore a :=
  h.2.2.2.2.2.2.2.2.1

/-- An incoming interval runs from its first brane to its second one. -/
theorem openIn_labels : ∀ o a, CellItem.openIn o a ∈ l →
    l.labelBefore a = some (α.src o) ∧ l.labelAfter a = some (α.tgt o) :=
  h.2.2.2.2.2.2.2.2.2.1

/-- An outgoing interval runs from its second brane to its first one. -/
theorem openOut_labels : ∀ o a, CellItem.openOut o a ∈ l →
    l.labelBefore a = some (β.tgt o) ∧ l.labelAfter a = some (β.src o) :=
  h.2.2.2.2.2.2.2.2.2.2.1

/-- There is no brane beside the marked point of an incoming circle. -/
theorem closedIn_labels : ∀ c a, CellItem.closedIn c a ∈ l →
    l.labelBefore a = none ∧ l.labelAfter a = none :=
  h.2.2.2.2.2.2.2.2.2.2.2.1

/-- A boundary circle with a corner without brane is an incoming circle. -/
theorem closed_face : ∀ a ∈ l.slots, l.labelAfter a = none →
    ∃ b ∈ l.closedInSlots, l.faceStep.SameCycle a b :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- An incoming circle has a single marked point. -/
theorem closed_face_unique : ∀ a ∈ l.closedInSlots, ∀ b ∈ l.closedInSlots,
    l.faceStep.SameCycle a b → a = b :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2

end ChainFactorization.CellList.IsNodal

/-- The slots of a surface are distinct. -/
theorem ChainFactorization.CellList.IsSurface.nodup_slots {L : Type u} {α β : OpenClosedBoundary L}
    {l : CellList α β} (h : l.IsSurface) : l.slots.Nodup := h.toIsNodal.nodup_slots
