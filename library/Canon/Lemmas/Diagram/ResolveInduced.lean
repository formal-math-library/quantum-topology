/-
The orientation induced on the smoothing of a crossing that respects an orientation.
-/
import Canon.Lemmas.Diagram.SkeinTriples
import Canon.Lemmas.Diagram.ResolveOriented

/-!
# The induced orientation of the oriented smoothing

The smoothing of a crossing of an oriented diagram that respects the directions of the strands
carries an orientation induced from the diagram: every arc of the smoothed diagram is made of
arcs of the diagram and of arcs of the smoothing, and all of them are traversed in one direction.
Hence every crossing of an oriented diagram belongs to a skein triple.

## Main results

* `Diagram.PD.exists_isInduced`: the oriented smoothing carries an induced orientation.
* `Diagram.PD.exists_isSkeinTriple_of_sign_eq_one`,
  `Diagram.PD.exists_isSkeinTriple_of_sign_eq_neg_one`: an oriented diagram is the diagram `L₊`
  of a skein triple at each of its positive crossings and the diagram `L₋` of one at each of its
  negative crossings.
-/

namespace Diagram

namespace PD

variable (D : PD) (o : D.Orientation) (c : D.Crossing)

/-- The smoothing of a crossing that respects an orientation of the diagram carries an induced
orientation. -/
theorem exists_isInduced :
    ∃ o' : (D.resolve c (D.orientedState o c)).Orientation,
      o.IsInduced c (D.orientedState o c) o' :=
  ⟨⟨fun x => o.out (D.resolveDart c (D.orientedState o c) x),
      fun x => by
        rw [D.resolveDart_edge c (D.orientedState o c) x]
        exact D.out_resolveEdge_orientedState o c _,
      fun x => o.out_opp (D.resolveDart c (D.orientedState o c) x),
      fun i => if h : i.1 < D.loops then o.loopDir ⟨i.1, h⟩
        else o.out (D.resolveLoopDart c (D.orientedState o c) (i.1 - D.loops))⟩,
    fun _ => rfl, fun _ h _ => dif_pos h, fun j _ =>
      (dif_neg (Nat.not_lt.2 (Nat.le_add_right _ _))).trans (by rw [Nat.add_sub_cancel_left])⟩

/-- An oriented diagram is the diagram `L₊` of a skein triple at each of its positive
crossings. -/
theorem exists_isSkeinTriple_of_sign_eq_one (hs : D.sign o c = 1) :
    ∃ Z : Σ D : PD, D.Orientation,
      IsSkeinTriple ⟨D, o⟩ ⟨D.crossingChange c, o.crossingChange c⟩ Z := by
  obtain ⟨o', ho'⟩ := D.exists_isInduced o c
  exact ⟨_, D.isSkeinTriple_of_pos o c _ hs rfl o' ho'⟩

/-- An oriented diagram is the diagram `L₋` of a skein triple at each of its negative
crossings. -/
theorem exists_isSkeinTriple_of_sign_eq_neg_one (hs : D.sign o c = -1) :
    ∃ Z : Σ D : PD, D.Orientation,
      IsSkeinTriple ⟨D.crossingChange c, o.crossingChange c⟩ ⟨D, o⟩ Z := by
  obtain ⟨o', ho'⟩ := (D.crossingChange c).exists_isInduced (o.crossingChange c) c
  exact ⟨_, D.isSkeinTriple_of_neg o c _ hs rfl o' ho'⟩

end PD

end Diagram
