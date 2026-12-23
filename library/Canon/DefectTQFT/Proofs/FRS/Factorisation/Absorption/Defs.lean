/-
Fillings with a gluing cobordism absorbed.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.GluingUnique.DiscSides
import Canon.DefectTQFT.Proofs.FRS.Factorisation.Absorption.Map

/-!
# Absorptions

An absorption maps a filling onto its gluing with a gluing cobordism of caps, identifying just the
caps, and tells the graph of the gluing from that of the filling.

## Main definitions

* `DefectTQFT.FRS.ArcPairs.absorbedSquare`: the coupon of a pair in an absorption.
* `DefectTQFT.FRS.IsAbsorption`.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Filter Topology Function
open Manifold
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R S T : DecoratedSurface C}

/-- The coupon of the pair `i` in an absorption of depth `s`. -/
def ArcPairs.absorbedSquare (P : ArcPairs S) (M : DecoratedCobordism R S) {Z : Type}
    (Q : M.toBordismB.carrier → Z) (s δ : ℝ) (i : Fin P.num) (a : unitSquare) : Z :=
  Q (P.signedCollar M i
    (s * (2 * (a : ℝ × ℝ).2 - 1), meridianPt (δ * ((a : ℝ × ℝ).1 - 1 / 2))))

/-- `Q` is `M` mapped onto its gluing `X` with a gluing cobordism, which is absorbed by the part
of depth `D` of the outgoing collar, its coupons by the part of depth `s`. -/
structure IsAbsorption (P : ArcPairs S) (glue : S.surface.carrier → T.surface.carrier)
    (δ : ℝ) (M : DecoratedCobordism R S) (X : DecoratedCobordism R T)
    (j Q : M.toBordismB.carrier → X.toBordismB.carrier) (D s : ℝ) : Prop where
  continuous : Continuous Q
  surjective : Surjective Q
  /-- The fibres are the identified points of the caps. -/
  eq_iff : ∀ a b, Q a = Q b ↔ a = b ∨ ∃ y y', a = M.toBordismB.outEnd y ∧
    b = M.toBordismB.outEnd y' ∧ P.Identified y y'
  outEnd : ∀ y ∉ P.openCaps, Q (M.toBordismB.outEnd y) = X.toBordismB.outEnd (glue y)
  /-- Below the collar it is the first map of the gluing. -/
  eventuallyEq : ∀ x ∉ M.toBordismB.outCollar '' {p | halfLineCoord p.1 ≤ D}, Q =ᶠ[𝓝 x] j
  /-- Near the old marked points it keeps the collars. -/
  product_near_marks : ∀ p ∈ T.marks, ∃ r > (0 : ℝ), ∀ᶠ z in 𝓝 p.pt, ∃ y, y ∉ P.closedCaps ∧
    glue y = z ∧ ∀ t, 0 ≤ t → t < r →
      Q (M.toBordismB.outCollar (halfLineMk t, y)) = X.toBordismB.outCollar (halfLineMk t, z)
  /-- It is a local diffeomorphism at the points of the graph inside. -/
  isLocalDiffeomorphAt : ∀ x ∈ M.graph.support, x ∉ (𝓡∂ (2 + 1)).boundary M.toBordismB.carrier →
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ Q x
  /-- Smooth across the glued discs, at a signed depth. -/
  isLocalDiffeomorphAt_signed : ∀ i, ∀ x ∈ Icc (-s) s, ∀ w ∈ discSegment δ,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡∂ (2 + 1)) ∞
      (fun z => Q (P.signedCollar M i z)) (x, w)
  /-- The points of the graph of the gluing. -/
  support : X.graph.support = Q '' M.graph.support ∪ ⋃ i, range (P.absorbedSquare M Q s δ i)
  /-- The ribbons over the centres are cut at the depth `s`. -/
  figure_fst : X.graph.figure.1 = (BordismFigure.map Q ({z ∈ M.graph.figure.1 |
    z.1 ∉ M.toBordismB.outCollar '' {p | halfLineCoord p.1 < s ∧ p.2 ∈ P.centres}}, ∅)).1
  /-- There the new coupons begin. -/
  figure_snd : X.graph.figure.2 = (M.graph.figure.map Q).2 ∪
    {w | ∃ i, w.2 = Arrow.mk (P.coupon i) ∧ IsSameCoupon (P.absorbedSquare M Q s δ i) w.1}

end DefectTQFT.FRS

end
