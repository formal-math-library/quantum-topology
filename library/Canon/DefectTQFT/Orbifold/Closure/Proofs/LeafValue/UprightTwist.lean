/-
The turnings of crossings that stage a picture of two layers.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.CrossingTwist

/-!
# The turnings of a picture of two layers

Besides the heights and sides of the legs, a picture of two layers uses three more facts of a
turning for a large rate: the legs are immersed in the screen of the pole, a bent leg is beside
the coupon where it comes back to its heights, and the map is fixed off the ball of the turning.

## Main definitions

* `FurtherProofs.Orbifold.IsUprightTwist`: a turning with these facts.
-/

open Set RibbonGraphB FieldTheoryResults.Orbifold
open DefectTQFT.DualModel (leg)
open TangleB (spaceEquiv)

noncomputable section

namespace FurtherProofs.Orbifold

/-- **A turning of a crossing as a picture of two layers needs it**: it is immersed on each leg in
the screen of the pole, keeps a bent leg clear of the coupon, and is fixed off the ball. -/
structure IsUprightTwist (above i : Bool) (K r lam : ℝ) (R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop
    extends IsCrossingTwist above i K r lam R where
  immersed : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun t => poleScreen above i K (R (leg j t))) t ≠ 0
  clear : ∀ j, isBent above i j = true → ∀ t ∈ Ioc (0 : ℝ) 1,
    |(poleScreen above i K (R (leg j t))).2| ≤ lam / 20 →
      9 / 20 * lam < outward (twistCorner i j).2 * (poleScreen above i K (R (leg j t))).1
  fixed : ∀ x, 89 / 200 ≤ ‖spaceEquiv x‖ → R x = x

end FurtherProofs.Orbifold

end
