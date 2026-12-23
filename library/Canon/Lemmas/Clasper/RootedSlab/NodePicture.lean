/-
The tubes and lines of a picture at a node, seen from the root.
-/
import Canon.Clasper.Graph

/-!
# The picture at a node

Two rooted pictures at the slots `1` and `2` of a node give, with the tube at slot `0` and the
root at the far end of the edge at that slot, the tubes and lines of a picture in the coordinates
of the root: turned to their slots, flipped along the edge and squeezed by a map of the plane.

## Main definitions

* `Clasper.RootedSlab.nodeMap`, `nodeTubes`, `nodeLines`.
-/

noncomputable section

namespace Clasper.RootedSlab

/-- The map from the coordinates at slot `k` of a node into those of the root: turn to the slot,
flip along the edge with twist `tw` and squeeze the plane by `σ`. -/
def nodeMap (σ : ℂ → ℂ) (tw : Bool) (k : Fin 3) (p : ℝ × ℂ) : ℝ × ℂ :=
  ((stdFlip tw (slotRot k p)).1, σ (stdFlip tw (slotRot k p)).2)

/-- The tubes at a node seen from the root: the root, the tube opposite to it, and the tubes of
the pictures at the other two slots. -/
def nodeTubes {A B : Type*} (σ : ℂ → ℂ) (tw : Bool) (τA : A → ℝ × ℂ → ℝ × ℂ)
    (τB : B → ℝ × ℂ → ℝ × ℂ) : Option (Option (A ⊕ B)) → ℝ × ℂ → ℝ × ℂ
  | none => stdTube
  | some none => nodeMap σ tw 0 ∘ stdTube
  | some (some (.inl y)) => nodeMap σ tw 1 ∘ τA y
  | some (some (.inr y)) => nodeMap σ tw 2 ∘ τB y

/-- The lines at a node seen from the root. -/
def nodeLines (σ : ℂ → ℂ) (tw : Bool) (ZA ZB : Set ℂ) : Set ℂ :=
  σ '' ((fun u => (stdFlip tw (0, u)).2) ''
    ((fun v => slotDir 1 * v) '' ZA ∪ (fun v => slotDir 2 * v) '' ZB))

end Clasper.RootedSlab
