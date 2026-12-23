import Canon.Bridge.Proofs.MullerSkein.ExchangeBoxClass
import Canon.Bridge.Proofs.MullerSkein.ExchangeChart
import Canon.Bridge.Proofs.MullerSkein.ExchangeHeights
import Canon.Bridge.Proofs.MullerSkein.ExchangePicturesTriple

/-!
# The exchange law of lifts

At two neighbouring ends in positive order, the lift with the second end above is `v⁻²` times the
lift with the two ends exchanged, in the orientation of the other part of the library's surface.

## Main results

* `Canon.MarkedSurface.hasLiftExchange`: the exchange law.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open Canon.Skein Canon.Skein.Shift

variable {S : MarkedSurface}

/-- **The exchange law of lifts** holds in the orientation of the other part of the library's surface. -/
theorem hasLiftExchange (hS : S.BoundaryMarked) {R : Type*} [CommRing R] (v : Rˣ) :
    HasLiftExchange hS (_root_.Manifold.Orientation.ofOther S.orientation) v := by
  intro L h h' r r' H H' a b hab hgap hswap hkeep
  obtain ⟨⟨hp, hf⟩, hlt⟩ := Link.mem_inversions.1 hab
  have hne : a ≠ b := fun e => by simp [e] at hlt
  obtain ⟨h₁, r₁, H₁, hr₁, ha, hb, hfar, hord⟩ := exists_neighbour_heights hS H a b hp hlt hgap
  obtain ⟨B⟩ := exists_exchangeBox hS H₁.toIsLinkHeight hp hf ha hb hfar
  rw [liftClass, liftClass, ExchangeBox.mk_liftTangle_eq_of_order hS _ _ H H₁ hord]
  refine B.mk_exchange hS _ _ hne hp ha hb hfar H₁ hr₁
    (B.mk_picTangle_crossPicture hS hne H₁ hr₁ R (v ^ 2)) H' hswap fun x y e hxy hpair => ?_
  have hk := hkeep x y e hxy hpair
  have h1 := hord x y e
  have h2 := hord y x e.symm
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hk with ⟨p, q⟩ | ⟨p, q⟩
  · exact mul_pos (sub_pos.2 (h2.1 (sub_pos.1 p))) q
  · exact mul_pos_of_neg_of_neg (sub_neg.2 (h1.1 (sub_neg.1 p))) q

end Canon.MarkedSurface

end
