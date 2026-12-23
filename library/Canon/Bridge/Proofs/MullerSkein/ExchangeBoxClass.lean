import Canon.Bridge.Proofs.MullerSkein.ExchangeOrder

/-!
# The exchange of two ends in a box

When the crossed picture in a box has `q⁻¹` times the class of the picture with the first end
above, a lift with the second end above has `q⁻¹` times the class of a lift with the two ends
exchanged.

## Main results

* `Canon.MarkedSurface.ExchangeBox.mk_exchange`: the exchange.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {L : Link S} {h : Fin L.numCurves → ℝ → ℝ} {r : ℝ} {a b : L.ends}

namespace ExchangeBox

/-- The exchange of the two ends of a box, given the resolution of the crossing. -/
theorem mk_exchange (B : ExchangeBox L h a b) {R : Type*} [CommRing R] (hS : S.BoundaryMarked)
    (o : _root_.Manifold.Orientation (𝓡∂ 2) S.carrier) (q : Rˣ) (hab : a ≠ b)
    (hp : L.endPoint a = L.endPoint b) (ha : h a.1.1 (endParam a.1.2) = 0)
    (hb : h b.1.1 (endParam b.1.2) = 1)
    (hfar : ∀ z : L.ends, L.endPoint z = L.endPoint a → z ≠ a → z ≠ b →
      6 ≤ |h z.1.1 (endParam z.1.2)|)
    (H : IsLiftHeight L h r) (hr : r ≤ 1 / 4)
    (hmk : _root_.Skein.MullerSkein.mk o (S.marked : Set S.carrier) R q
        (B.picTangle hS hab H hr crossPicture) =
      (↑q⁻¹ : R) • _root_.Skein.MullerSkein.mk o (S.marked : Set S.carrier) R q
        (B.picTangle hS hab H hr posPicture))
    {h' : Fin L.numCurves → ℝ → ℝ} {r' : ℝ} (H' : IsLiftHeight L h' r')
    (hswap : h' b.1.1 (endParam b.1.2) < h' a.1.1 (endParam a.1.2))
    (hkeep : ∀ x y : L.ends, L.endPoint x = L.endPoint y → x ≠ y →
      ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
      0 < (h x.1.1 (endParam x.1.2) - h y.1.1 (endParam y.1.2)) *
        (h' x.1.1 (endParam x.1.2) - h' y.1.1 (endParam y.1.2))) :
    _root_.Skein.MullerSkein.mk o (S.marked : Set S.carrier) R q (liftTangle hS H) =
      (↑q⁻¹ : R) • _root_.Skein.MullerSkein.mk o (S.marked : Set S.carrier) R q
        (liftTangle hS H') := by
  rw [B.mk_liftTangle_neg hS o q hp ha hb hfar hab H hr,
    B.mk_negPicture_eq_crossPicture hS o q hab H hr, hmk,
    B.picTangle_eq_liftTangle hS hab H hr posPicture fun k x => rfl,
    B.mk_liftTangle_pos hS o q hp ha hb hfar hab H hr H' hswap hkeep]

end ExchangeBox

end Canon.MarkedSurface

end
