/-
The bigons of an adequate diagram.
-/
import Canon.Diagram.TwistRegions
import Canon.Lemmas.Diagram.PrimeAlternating

/-!
# The bigons of an adequate diagram

The second Reidemeister move removes a bigon one side of which passes over at both ends.  An
`A`-adequate diagram has no such bigon, so its twist regions are chains of alternating bigons.

## Main results

* `Diagram.PD.IsAAdequate.isOver_edge`
* `Diagram.PD.IsAAdequate.sameTwistRegion_iff`
-/

namespace Diagram.PD.IsAAdequate

variable {D : PD} (h : D.IsAAdequate)

include h

/-- The two opposite darts at a crossing lie on different circles of the all-`A` state. -/
theorem dartCircle_ne_rot_rot (d : D.Dart) :
    D.dartCircle (fun _ => false) (D.rot (D.rot d)) ≠ D.dartCircle (fun _ => false) d := by
  obtain ⟨c, i⟩ := d
  rw [show D.rot (D.rot (c, i)) = (c, i + 2) from Prod.ext rfl (add_assoc i 1 1)]
  intro h0
  have h2 := D.sym2_dartCircle_opp (fun _ => false) c i
  rw [h0] at h2
  exact (isAAdequate_iff_dartCircle_ne D).1 h c (Sym2.mk_isDiag_iff.1 (h2 ▸ rfl))

/-- If a side of a bigon arrives at the one corner under the other strand, then so does the other
side at the other corner. -/
private theorem isOver_edge_of_bigon {d : D.Dart} (hd : D.nextCorner (D.nextCorner d) = d)
    (hy : D.isOver (D.edge (D.nextCorner d)) = false) : D.isOver (D.edge d) = false := by
  by_contra hx
  have h1 := D.dartCircle_smooth_self (fun _ => false) (D.edge (D.nextCorner d))
  rw [D.smooth_isOver _ hy, ← D.nextCorner_apply, hd, dartCircle_edge_self] at h1
  have h2 := D.dartCircle_smooth_self (fun _ => false) (D.nextCorner d)
  rw [D.smooth_isOver _ (by rw [D.nextCorner_apply, D.isOver_rot_eq_not]; simpa using hx), ← h1,
    ← D.dartCircle_edge_self _ d] at h2
  exact h.dartCircle_ne_rot_rot _ h2

/-- **The bigons of an `A`-adequate diagram are alternating**: each side passes over at one end and
under at the other. -/
theorem isOver_edge {d : D.Dart} (hd : D.nextCorner (D.nextCorner d) = d) :
    D.isOver (D.edge d) = !D.isOver d := by
  have h1 : D.isOver d = !D.isOver (D.edge (D.nextCorner d)) := by
    rw [← D.isOver_rot_eq_not, ← D.nextCorner_apply, hd]
  rw [h1, Bool.not_not, Bool.eq_iff_iff, ← not_iff_not, Bool.not_eq_true, Bool.not_eq_true]
  exact ⟨fun hx => h.isOver_edge_of_bigon (congrArg D.nextCorner hd) (hd.symm ▸ hx),
    h.isOver_edge_of_bigon hd⟩

/-- **The twist regions of an `A`-adequate diagram** are the maximal chains of alternating bigons:
each of the two sides of the bigons passes over at one end and under at the other. -/
theorem sameTwistRegion_iff {c c' : D.Crossing} :
    D.SameTwistRegion c c' ↔ Relation.EqvGen (fun a b => ∃ d : D.Dart,
      (d.1 = a ∧ (D.nextCorner d).1 = b ∧ D.nextCorner (D.nextCorner d) = d) ∧
        ∀ x ∈ [d, D.nextCorner d], D.isOver (D.edge x) ≠ D.isOver x) c c' := by
  refine ⟨Relation.EqvGen.mono ?_ _ _, Relation.EqvGen.mono ?_ _ _⟩
  · rintro a b ⟨d, hd⟩
    exact ⟨d, hd, by simp [h.isOver_edge hd.2.2, h.isOver_edge (congrArg D.nextCorner hd.2.2)]⟩
  · exact fun a b ⟨d, hd, _⟩ => ⟨d, hd⟩

end Diagram.PD.IsAAdequate
