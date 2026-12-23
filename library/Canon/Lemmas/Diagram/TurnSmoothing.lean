/-
The quarter turn at a crossing and its smoothings.
-/
import Canon.Diagram.Basic

/-!
# The quarter turn at a crossing and its smoothings

## Main results

* `Diagram.PD.rot_eq_ite_smooth`
-/

namespace Diagram

namespace PD

/-- The quarter turn counterclockwise at a crossing is the `B`-smoothing at the ends of the over
strand and the `A`-smoothing at the ends of the under strand. -/
theorem rot_eq_ite_smooth (D : PD) (d : D.Dart) :
    D.rot d = if D.isOver d then D.smooth (fun _ => true) d else D.smooth (fun _ => false) d := by
  unfold rot smooth
  cases hd : D.isOver d <;> simp

end PD

end Diagram
