/-
Ribbon graphs given by curves and squares in a bordism, with ends at marked points.
-/
import Canon.Bridge.Proofs.Bordism.CollarModel
import Canon.Bridge.Proofs.Clasper.KnotVEquivalence
import Canon.Bridge.Proofs.Skein.Ribbon.PictureOf
import Canon.DGGPR.DecoratedCobordism

/-!
# Ribbon graphs in a bordism with ends at marked points

A coloured ribbon graph embedded in an oriented 3-manifold consists of framed arcs and circles and
of squares, the coupons.  This file says when such a graph ends at marked points of a part of the
boundary, and when a figure, as that of a `DGGPR.CobordismGraph`, is its picture.

## Main definitions

* `DGGPR.EndsAt o G f top P`: the graph `G` ends at the marked points `P`.
* `DGGPR.IsPictureOf o G T`: the figure `T` is the picture of the graph `G`.
-/

universe v u

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace DGGPR

open Canon (EmbeddedRibbonGraph CouponColour)
open BordismB (ClosedOrientedManifold)
open RibbonGraphB (unitSquare IsSameCoupon)
open RibbonSkein.OtherBridge (labelArrow)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [IsManifold (𝓡∂ (2 + 1)) ∞ X] (o : Manifold.Orientation (𝓡∂ (2 + 1)) X)
  (G : EmbeddedRibbonGraph C (CouponColour C) (𝓡∂ (2 + 1)) X)

/-- The ribbon graph `G` **ends**, on the part `f` of the boundary of its 3-manifold, **at the
marked points** `P`. It has no other points there. At every marked point ends an arc of the same
colour, transversally; it is directed upwards exactly if the point is positive. The base of its band
lies in the boundary, and the vector of the marked point is on the front side of the band. -/
structure EndsAt {F : ClosedOrientedManifold 2} (f : F.carrier → X) (top : Bool)
    (P : Set (MarkedPoint C F)) : Prop where
  exists_mark : ∀ y, f y ∈ G.image → ∃ p ∈ P, p.pt = y
  exists_end : ∀ p ∈ P, ∃ i b k, G.endpoint (i, b) = Sum.inr k ∧ G.edgeColour i = p.colour ∧
    p.positive = (decide (b = 1) == top) ∧ G.curve (Sum.inr i) ((b : ℕ) : ℝ) = f p.pt ∧
    ∃ w : EuclideanSpace ℝ (Fin 2),
      (G.band (Sum.inr i) ((b : ℕ) : ℝ)).2 = mfderiv (𝓡 2) (𝓡∂ (2 + 1)) f p.pt w ∧
      Clasper.IsPositiveFrame o (f p.pt) ![G.velocity (Sum.inr i) ((b : ℕ) : ℝ),
        mfderiv (𝓡 2) (𝓡∂ (2 + 1)) f p.pt w, mfderiv (𝓡 2) (𝓡∂ (2 + 1)) f p.pt p.vec]

/-- The figure `T` is **the picture of the ribbon graph** `G` inside its oriented 3-manifold: its
coupons are the squares of `G` up to their parametrisations, with the same colours, and its coloured
points those of the strands that are not on the boundary, with their directions and with normals on
the front side of the band. -/
structure IsPictureOf (T : BordismFigure C X) : Prop where
  exists_coupon : ∀ w ∈ T.2, ∃ c, w.2 = labelArrow (G.label c) ∧
    IsSameCoupon (fun q : unitSquare => G.coupon c q) w.1
  coupon_mem : ∀ c, ∃ w ∈ T.2, w.2 = labelArrow (G.label c) ∧
    IsSameCoupon (fun q : unitSquare => G.coupon c q) w.1
  exists_strand : ∀ z ∈ T.1, ∃ e, ∃ t ∈ G.domain e, ∃ r : ℝ, 0 < r ∧ z.1 = G.curve e t ∧
    (z.2.1 : EuclideanSpace ℝ (Fin (2 + 1))) = r • G.velocity e t ∧ z.2.2.2 = G.strandColour e ∧
      Clasper.IsPositiveFrame o z.1 ![z.2.1, (G.band e t).2, z.2.2.1]
  strand_mem : ∀ e, ∀ t ∈ G.domain e, (𝓡∂ (2 + 1)).IsInteriorPoint (G.curve e t) →
    ∀ r : ℝ, 0 < r → ∃ n : EuclideanSpace ℝ (Fin (2 + 1)),
      (⟨G.curve e t, r • G.velocity e t, n, G.strandColour e⟩ :
        Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) ∈ T.1

end DGGPR
