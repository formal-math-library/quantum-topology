/-
Negative crossings of a cable with parallel orientations.
-/
import Canon.Lemmas.Diagram.CableWrithe

/-!
# Negative crossings of a cable

A crossing of a code becomes `k ^ 2` crossings of its sign in the cable with `k` parallel copies.

## Main results

* `Diagram.PD.card_negative_cable_const`: the number of negative crossings.
-/

open Diagram Diagram.PD

noncomputable section

namespace Diagram.PD

/-- With a parallel orientation the cable with `k` copies has `k ^ 2` negative crossings for
every negative crossing of the code. -/
theorem card_negative_cable_const (P : PD) (o : P.Orientation) (k : ℕ)
    (oE : (P.cable fun _ => k).Orientation)
    (hoE : ∀ x, oE.out x = o.out ((P.cableTriple (fun _ => k) x.1).1, x.2)) :
    ((Finset.univ.filter fun c => (P.cable fun _ => k).sign oE c = -1).card : ℤ) =
      (k : ℤ) ^ 2 * (Finset.univ.filter fun c => P.sign o c = -1).card := by
  have h1 : (∑ q, if (P.cable fun _ => k).sign oE q = -1 then (1 : ℤ) else 0) =
      ∑ q : Fin (∑ c : P.Crossing, P.strandMult (fun _ => k) (c, 1) *
        P.strandMult (fun _ => k) (c, 0)),
          if P.sign o (P.cableCode (fun _ => k) q).1 = -1 then (1 : ℤ) else 0 :=
    Finset.sum_congr rfl fun q _ => by rw [P.sign_cable_const o k oE hoE q]; rfl
  rw [← Finset.sum_boole, h1,
    Equiv.sum_comp (P.cableCode fun _ => k) fun s => if P.sign o s.1 = -1 then (1 : ℤ) else 0,
    Fintype.sum_sigma, ← Finset.sum_boole, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  change ∑ _y : Fin (P.strandMult (fun _ => k) (c, 1)) × Fin (P.strandMult (fun _ => k) (c, 0)),
    (if P.sign o c = -1 then (1 : ℤ) else 0) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]
  change ((k * k : ℕ) : ℤ) * _ = _
  rw [Nat.cast_mul, sq]

end Diagram.PD

end
