/-
The data of a diagram recorded by darts.
-/
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.StateCircles.Cable

/-!
# The data of a diagram recorded by darts

## Main results

* `Diagram.PD.isOver_smooth_eq_not`
* `Diagram.PD.isBase`
-/

namespace Diagram

namespace PD

open StateCircles LinkPoly

/-- Every smoothing arc joins an end of the over strand to an end of the under strand. -/
theorem isOver_smooth_eq_not (D : PD) (s : D.State) (d : D.Dart) :
    D.isOver (D.smooth s d) = !D.isOver d := by
  obtain ⟨c, i⟩ := d
  unfold smooth
  split_ifs
  · exact D.isOver_rot c i
  · rw [D.isOver_sub_one c i]

/-- A code of a link diagram gives the data of a diagram recorded by darts: the arcs, the
`A`-smoothing and the `B`-smoothing of all crossings, and the bit telling whether a dart lies on
the under strand, at which the `A`-smoothing turns counterclockwise. -/
theorem isBase (D : PD) :
    Cable.IsBase D.edge (D.smooth fun _ => false) (D.smooth fun _ => true)
      (fun d => !D.isOver d) where
  α_α := D.edge_edge
  α_ne := D.edge_ne
  a_a := D.smooth_involutive _
  a_ne := D.smooth_ne _
  b_b := D.smooth_involutive _
  b_ne := D.smooth_ne _
  a_b d := by rw [smooth_false_smooth_true, smooth_true_smooth_false]
  a_ne_b := D.smooth_false_ne_smooth_true
  t_a d := by rw [isOver_smooth_eq_not]
  t_b d := by rw [isOver_smooth_eq_not]

end PD

end Diagram
