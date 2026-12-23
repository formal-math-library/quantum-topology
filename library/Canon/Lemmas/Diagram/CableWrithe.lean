/-
The parallel orientation of the blackboard cable of an oriented code, and its writhe.
-/
import Canon.Lemmas.Diagram.CableLinking

/-!
# The writhe of a cable with parallel strands

The cable with `k` copies of every component of an oriented code has an orientation in which
every copy runs in the direction of the strand of the code beside which it lies.  With such an
orientation every crossing of the cable has the sign of the crossing of the code in whose grid it
lies, so the writhe of the cable is `k ^ 2` times the writhe of the code.

## Main results

* `Diagram.PD.exists_orientation_cable_const`: the parallel orientation exists.
* `Diagram.PD.writhe_cable_const`: the writhe of the cable with a parallel orientation.
-/

namespace Diagram

namespace PD

/-- The cable with `k` copies of every component of an oriented code has an orientation in which
a dart of the cable is outgoing exactly when the dart of the code with the same number, at the
crossing in whose grid it lies, is outgoing. -/
theorem exists_orientation_cable_const (P : PD) (o : P.Orientation) (k : ℕ) :
    ∃ oE : (P.cable fun _ => k).Orientation,
      ∀ x, oE.out x = o.out ((P.cableTriple (fun _ => k) x.1).1, x.2) := by
  refine ⟨{ out := fun x => o.out ((P.cableTriple (fun _ => k) x.1).1, x.2)
            out_edge := fun x => ?_
            out_opp := fun x => o.out_opp ((P.cableTriple (fun _ => k) x.1).1, x.2)
            loopDir := fun _ => true }, fun _ => rfl⟩
  change o.out (P.cableEquiv k ((P.cable fun _ => k).edge x)).1 = !o.out (P.cableEquiv k x).1
  rw [cableEquiv_edge]
  by_cases hs : ((P.cableEquiv k x).2.2 : ℕ) = 0
  · have e : StateCircles.Cable.edge P.edge (P.smooth fun _ => false) (P.smooth fun _ => true)
        (fun d => !P.isOver d) k (P.cableEquiv k x) =
        (P.edge (P.cableEquiv k x).1,
          StateCircles.Cable.flip P.edge (fun d => !P.isOver d) k (P.cableEquiv k x).1
            (P.cableEquiv k x).2.1, (P.cableEquiv k x).2.2) := dif_pos hs
    rw [e]
    exact o.out_edge _
  · have e : StateCircles.Cable.edge P.edge (P.smooth fun _ => false) (P.smooth fun _ => true)
        (fun d => !P.isOver d) k (P.cableEquiv k x) =
        (P.smooth (fun _ => false) (P.smooth (fun _ => true) (P.cableEquiv k x).1),
          (P.cableEquiv k x).2.1.rev,
          ⟨k - (P.cableEquiv k x).2.2,
            Nat.sub_lt (P.cableEquiv k x).2.2.pos (Nat.pos_of_ne_zero hs)⟩) := dif_neg hs
    rw [e, P.smooth_false_smooth_true]
    exact o.out_opp _

/-- With a parallel orientation, a crossing of the cable has the sign of the crossing of the code
in whose grid it lies. -/
theorem sign_cable_const (P : PD) (o : P.Orientation) (k : ℕ)
    (oE : (P.cable fun _ => k).Orientation)
    (hoE : ∀ x, oE.out x = o.out ((P.cableTriple (fun _ => k) x.1).1, x.2))
    (q : (P.cable fun _ => k).Crossing) :
    (P.cable fun _ => k).sign oE q = P.sign o (P.cableTriple (fun _ => k) q).1 := by
  unfold sign
  rw [hoE, hoE]
  rfl

/-- The writhe of the cable with `k` copies of every component, all directed as the strands of
the code, is `k ^ 2` times the writhe of the code. -/
theorem writhe_cable_const (P : PD) (o : P.Orientation) (k : ℕ)
    (oE : (P.cable fun _ => k).Orientation)
    (hoE : ∀ x, oE.out x = o.out ((P.cableTriple (fun _ => k) x.1).1, x.2)) :
    (P.cable fun _ => k).writhe oE = (k : ℤ) ^ 2 * P.writhe o := by
  have h1 : (P.cable fun _ => k).writhe oE =
      ∑ q : Fin (∑ c : P.Crossing, P.strandMult (fun _ => k) (c, 1) *
        P.strandMult (fun _ => k) (c, 0)), P.sign o (P.cableCode (fun _ => k) q).1 :=
    Finset.sum_congr rfl fun q _ => P.sign_cable_const o k oE hoE q
  rw [h1, Equiv.sum_comp (P.cableCode fun _ => k) fun s => P.sign o s.1, Fintype.sum_sigma,
    writhe, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  change ∑ _y : Fin (P.strandMult (fun _ => k) (c, 1)) × Fin (P.strandMult (fun _ => k) (c, 0)),
    P.sign o c = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]
  change ((k * k : ℕ) : ℤ) * _ = _
  rw [Nat.cast_mul, sq]

end PD

end Diagram
