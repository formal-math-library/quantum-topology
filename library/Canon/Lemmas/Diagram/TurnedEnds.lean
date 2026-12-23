/-
Codes with the ends at the crossings renamed by turns.
-/
import Canon.Lemmas.Diagram.Raw.Relabel

/-!
# Codes with the ends at the crossings renamed by turns

## Main definitions and results

* `Diagram.PD.turnBy`
* `Diagram.PD.isIsoVia_turnBy`
-/

namespace Diagram

namespace PD

open Computability

/-- The code in which the end `i` of the crossing `c` of `D` has the name `i + r c`: the ends at
each crossing are renamed by a turn, and the crossings keep their numbers. -/
def turnBy (D : PD) (r : D.Crossing → ZMod 4) : PD where
  numCrossings := D.numCrossings
  edge d := ((D.edge (d.1, d.2 - r d.1)).1,
    (D.edge (d.1, d.2 - r d.1)).2 + r (D.edge (d.1, d.2 - r d.1)).1)
  edge_edge d := by simp [D.edge_edge]
  edge_ne d h := by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    rw [h1] at h2
    exact D.edge_ne (d.1, d.2 - r d.1) (Prod.ext h1 (eq_sub_of_add_eq h2))
  isOver d := D.isOver (d.1, d.2 - r d.1)
  isOver_rot c i := by
    rw [show i + 1 - r c = i - r c + 1 by ring, D.isOver_rot]
  loops := D.loops
  planar := ⟨⟨fun d => by simp [D.edge_edge],
    planar_of_relabel D.edge_edge _ (Equiv.refl _) r (fun c i => by
      change ((D.edge (c, i + r c - r c)).1,
        (D.edge (c, i + r c - r c)).2 + r (D.edge (c, i + r c - r c)).1) = _
      rw [add_sub_cancel_right]
      rfl) ((isPlanarPairing_iff D.edge_edge).1 D.planar.out)⟩⟩

/-- The code with the ends renamed by turns is a relabelling of the code, by the identity of the
crossings. -/
theorem isIsoVia_turnBy (D : PD) (r : D.Crossing → ZMod 4) :
    D.IsIsoVia (D.turnBy r) (Equiv.refl _) r := by
  refine ⟨rfl, fun c i => ?_, fun c i => ?_⟩
  · change ((D.edge (c, i + r c - r c)).1,
      (D.edge (c, i + r c - r c)).2 + r (D.edge (c, i + r c - r c)).1) = _
    rw [add_sub_cancel_right]
    rfl
  · change D.isOver (c, i + r c - r c) = _
    rw [add_sub_cancel_right]

end PD

end Diagram
