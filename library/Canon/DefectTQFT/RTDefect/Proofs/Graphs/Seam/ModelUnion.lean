/-
The sheets of a glued model as unions of pieces which show two graphs.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.BubblePart
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.FlipComposite
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.SeamBands
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.SeamCoords
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.SeamSegment
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.UnionShape

/-!
# Pieces of the sheets of a glued model which show two graphs

On every sheet of a glued model the pieces are placed by the bicollar.  Those of the two sides
show the two graphs pushed into the glued bordism, and the bands along the seams are the bicollar
of the gluing over the annuli of the circles of the common surface.  A fill of such pieces has the
squeezed bubbles of the flip and their legs continued to the legs of the pieces.

## Main definitions

* `FieldTheoryResults.RTDefect.pieceFigure`: the figure of the pieces of one side.
* `FieldTheoryResults.RTDefect.IsModelUnion`: the pieces and bands of a glued model.
* `FieldTheoryResults.RTDefect.IsBubbleFill`: fills by squeezed bubbles.
-/

open Set Function CategoryTheory MonoidalCategory BordismB DGGPR
open DefectTQFT DefectTQFT.FRS DefectTQFT.RTDefect DefectTQFT.FrobeniusNetwork
open RibbonGraphB (unitSquare)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S S' S'' : BordismB.ExtendedSurface}
  {P : CircleModel θ S} {Q : CircleModel θ S'} {R : CircleModel θ S''}
  {V : BordismB S.surface S'.surface} {V' : BordismB S'.surface S''.surface}
  {X : BordismB S.surface S''.surface}

/-- The figure of the pieces of one side of the sheets, placed by their bicollars. -/
def pieceFigure (N : WallModel k P R X) (U : ∀ a, SeamPieces (N.sheet a))
    (side : ∀ a, (U a).Index → Bool) (s : Bool) : BordismFigure C X.carrier :=
  ⨆ a, ⨆ i : {i // side a i = s},
    placedFigure (fun p => N.band a ((U a).union.map i.1 p.1, p.2)) ((U a).double i.1).height
      ((U a).net i.1)

/-- The pieces and the bands of the sheets of a glued model: the pieces of the two sides show the
two graphs, the seams are the circles of the common surface and their bands the bicollar. -/
structure IsModelUnion (j₁ : V.carrier → X.carrier) (j₂ : V'.carrier → X.carrier)
    (N : WallModel k P R X) (U : ∀ a, SeamPieces (N.sheet a)) (B : ∀ a, SeamBands (U a))
    (circle : ∀ a, (U a).Seam → Fin Q.count) (side : ∀ a, (U a).Index → Bool)
    (G : BordismFigure C V.carrier) (G' : BordismFigure C V'.carrier) : Prop where
  /-- The second side of a seam is a piece of the second model. -/
  own : ∀ a l s, side a ((U a).union.own l s) = s
  /-- Every circle is one seam. -/
  circle_bijective : Bijective fun p : Σ a, (U a).Seam => circle p.1 p.2
  /-- The colours of the seams. -/
  algebra_eq : ∀ a l, N.algebra a = Q.algebra (circle a l)
  /-- The bands are the bicollar over the annuli. -/
  band_eq : ∀ a l t z r, |t| < (B a).width →
    N.band a ((B a).band l (t, z), r) = bicollar V V' j₁ j₂ (t, Q.annulus (circle a l) (z, r))
  /-- The pieces of the first side show the first graph. -/
  left : G.map j₁ = pieceFigure N U side false
  /-- The pieces of the second side show the second graph. -/
  right : G'.map j₂ = pieceFigure N U side true

/-- A point of the content box in the band of a seam, squeezed by a profile. -/
def bandContent {Y : Type*} (b : ℝ × Circle → Y) (φ : ℝ → ℝ) (p z : ℝ) : Y :=
  b (φ (seamHeight p), Circle.exp (seamAngle z))

variable {A : C} [FrobeniusObj A] {Y : WorldSheet k A} {U : SeamPieces Y}

/-- The fill has the bubbles squeezed by the profile into the bands and, over either side, their
legs continued to the legs of the pieces. -/
structure IsBubbleFill (F : SeamFill U) (B : SeamBands U) (φ : ℝ → ℝ) (η : ℝ) : Prop where
  /-- The coupons of a bubble. -/
  coupon : ∀ l, ∃ e : (F.bubble l).Coupon ≃ BubbleCoupon, ∀ c,
    (F.bubble l).morph c = Arrow.mk ((bubbleContent A).morph (e c)) ∧ ∀ q ∈ unitSquare,
      (F.bubble l).plaque c q = bandContent (B.band l) φ
        (((bubbleContent A).rect (e c)).1.1 +
          q.1 * (((bubbleContent A).rect (e c)).1.2 - ((bubbleContent A).rect (e c)).1.1))
        (((bubbleContent A).rect (e c)).2.1 +
          q.2 * (((bubbleContent A).rect (e c)).2.2 - ((bubbleContent A).rect (e c)).2.1))
  /-- The inner ribbons of a bubble. -/
  core : ∀ l, ∃ e : (F.bubble l).Inner ≃ InnerRibbon (bubbleContent A) bubbleLegs,
    ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (F.bubble l).core r s = bandContent (B.band l) φ
      ((bubbleContent A).place (e r).1) (((bubbleContent A).levels (e r).1).1 +
        s * (((bubbleContent A).levels (e r).1).2 - ((bubbleContent A).levels (e r).1).1))
  /-- The starts of the segments. -/
  pt : ∀ l j, F.bubblePt l j = bandContent (B.band l) φ (bubbleSlot j 0) (bubbleSlot j 1)
  /-- The segments follow the squeezed legs of the flip and the legs of the pieces. -/
  seg : ∀ l s, ∃ τ u₀, IsSeamLeg (B.band l) B.width η s
      (fun u => U.union.map _ ((U.net _).strand (U.leg l s) u).1) τ u₀ ∧
    F.seg l s '' Icc 0 1 =
      squeezedFlip (B.band l) φ s '' Icc (seamAngle (bubbleSlot (sideSlot s) 1)) 1 ∪
        (fun u => U.union.map _ ((U.net _).strand (U.leg l s) u).1) ''
          {u ∈ Icc (0 : ℝ) 1 | seamLimit s η ≤ τ u ∨ u₀ < u}

end FieldTheoryResults.RTDefect

end
