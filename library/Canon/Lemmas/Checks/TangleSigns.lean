/-
The signs of the crossings of the mirror image of an oriented tangle diagram.
-/
import Canon.BarNatan.OrientedTangleDiagram

/-!
# Signs of the mirror image

Bar-Natan counts the positive and the negative crossings of an oriented diagram. In the mirror
image, where the other strand passes over at every crossing, the two numbers are exchanged.

## Main definition

* `Checks.TangleSigns.mirror`: the mirror image of an oriented tangle diagram.

## Main results

* `Checks.TangleSigns.numPositive_mirror`
* `Checks.TangleSigns.numNegative_mirror`
-/

open BarNatan

namespace Checks.TangleSigns

variable {s : List Bool}

/-- The mirror image of an oriented tangle diagram: at every crossing the other strand passes
over. -/
def mirror (T : OrientedTangleDiagram s) : OrientedTangleDiagram s :=
  { T with oddOver := fun c => !T.oddOver c }

/-- The mirror image has the opposite signs. -/
theorem sign_mirror (T : OrientedTangleDiagram s) (c : Fin (mirror T).numCrossings) :
    (mirror T).sign c = -T.sign c := by
  show (if (T.start (Sum.inr ⟨c, 0⟩) == T.start (Sum.inr ⟨c, 1⟩)) != !T.oddOver c then (1 : ℤ)
    else -1) = -(if (T.start (Sum.inr ⟨c, 0⟩) == T.start (Sum.inr ⟨c, 1⟩)) != T.oddOver c then 1
    else -1)
  generalize (T.start (Sum.inr ⟨c, 0⟩) == T.start (Sum.inr ⟨c, 1⟩)) = x
  generalize T.oddOver c = y
  revert x y
  decide

/-- The positive crossings of the mirror image are the negative crossings. -/
theorem numPositive_mirror (T : OrientedTangleDiagram s) :
    (mirror T).numPositive = T.numNegative := by
  refine Finset.card_bij (fun c _ => c) (fun c hc => ?_) (fun _ _ _ _ h => h) fun c hc =>
    ⟨c, ?_, rfl⟩
  · have h := (Finset.mem_filter.1 hc).2
    rw [sign_mirror, neg_eq_iff_eq_neg] at h
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (sign_mirror T c).trans (neg_eq_iff_eq_neg.2 (Finset.mem_filter.1 hc).2)⟩

/-- The negative crossings of the mirror image are the positive crossings. -/
theorem numNegative_mirror (T : OrientedTangleDiagram s) :
    (mirror T).numNegative = T.numPositive := by
  have h := numPositive_mirror (mirror T)
  have h2 : mirror (mirror T) = T := by
    cases T
    simp [mirror]
  rw [h2] at h
  exact h.symm

end Checks.TangleSigns
