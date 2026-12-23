/-
Models of the places of the fragments at the insertions and of the shifted boundary.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Agree
import Canon.Lemmas.DefectTQFT.FRS.ModuleNetwork

/-!
# Models

A net is drawn as a network in a model: a collar with an embedding of the surface onto the points
of depth at least `1`, which carries the boundary to the line of the module ribbons, a disc around
each bulk insertion, and a network which gives the fixed parts in these discs and next to the
boundary.

## Main definitions

* `DefectTQFT.FRS.boundaryFan`: the vertices on a boundary segment, one after the other.
* `DefectTQFT.FRS.Model D`: models.
* `DefectTQFT.FRS.Network.IsPlanarNearBoundary`: planar parts at the shifted boundary.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The vertices with one leg each on the ribbon of the module `M`, lowest first: their legs, in
this order from the left, and then the ribbon. -/
def boundaryFan {C : Type u} [Category.{v} C] [MonoidalCategory C] (A M : C) [FrobeniusObj A]
    [ModObj A M] : ∀ n : ℕ, M ⟶ RibbonGraphB.tensorList (List.replicate n A ++ [M])
  | 0 => 𝟙 M
  | 1 => FrobeniusNetwork.coaction A M
  | n + 2 => FrobeniusNetwork.coaction A M ≫ A ◁ boundaryFan A M (n + 1)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- The marks of a world sheet: all its insertion points. -/
def markSet (X : WorldSheet k A) : Set X.carrier :=
  range X.bulkPt ∪ range X.bdryPt

/-- The places of the fragments and of the shifted boundary. -/
structure Model (D : Double X) where
  /-- The depth of the collar. -/
  depth : X.carrier → ℝ
  /-- The projection of the collar. -/
  proj : X.carrier → X.carrier
  isCollar : IsCollar depth proj
  /-- The embedding onto the points of depth at least `1`. -/
  push : X.carrier → X.carrier
  contMDiff_push : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ push
  injective_push : Function.Injective push
  injective_mfderiv_push : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) push x)
  range_push : range push = {x | 1 ≤ depth x}
  push_boundary : ∀ x ∈ (𝓡∂ 2).boundary X.carrier, depth (push x) = 1 ∧ proj (push x) = x
  /-- The discs of the bulk fragments. -/
  zone : X.Bulk → Net.Disc X.carrier
  zone_centre : ∀ b, (zone b).centrePt = X.bulkPt b
  zone_interior : ∀ b, (zone b).carrier ⊆ (𝓡∂ 2).interior X.carrier
  zone_disjoint : ∀ b b', b ≠ b' → Disjoint (zone b).carrier (zone b').carrier
  push_zone : ∀ b, ∀ x ∈ (zone b).carrier, push x = x
  /-- The network that gives the fixed parts. -/
  ref : Network X

namespace Model

variable {D : Double X} (P : Model D)

/-- The fixed part: the discs of the bulk fragments and the outer half of the collar. -/
def fixedPart : Set X.carrier :=
  {x | P.depth x < 1 / 2} ∪ ⋃ b, (P.zone b).openPart

/-- The part of the collar below the line of the module ribbons and over the boundary points of a
set, together with the pushed set. -/
def reach (S : Set X.carrier) : Set X.carrier :=
  P.push '' S ∪ {x | 1 / 2 ≤ P.depth x ∧ P.depth x < 1 ∧ P.proj x ∈ S}

end Model

namespace Network

variable {D : Double X} (P : Model D) (N : Network X)

/-- The coupon is a vertex of any valence on a boundary segment, at the point which names it. -/
def IsBoundaryFan (c : Fin N.graph.coupons) : Prop :=
  ∃ y, N.kind c = .boundaryVertex y ∧ ∃ (m m' : Fin N.graph.ribbons) (top : List _),
    N.LegsAre c [m] (top ++ [m']) ∧ N.colouring.ribbon m = (X.segmentLabel y).X ∧
      N.colouring.ribbon m' = (X.segmentLabel y).X ∧
      (∀ r ∈ top, N.colouring.ribbon r = A) ∧
      Arrow.mk (N.colouring.coupon c) =
        Arrow.mk (boundaryFan A (X.segmentLabel y).X top.length)

/-- The coupon is the field of a boundary insertion, crossing the line of the module ribbons. -/
def IsBoundaryFieldCoupon (c : Fin N.graph.coupons) : Prop :=
  ∃ b, N.kind c = .boundaryField b ∧ N.HasShape c

/-- Over the pushed set `S` and the collar below it the network is planar: vertices and edges
inside, vertices and fields on the line of the module ribbons, module ribbons on that line, and
beyond it only the ribbons of the boundary fields. -/
structure IsPlanarNearBoundary (S : Set X.carrier) : Prop where
  coupon : ∀ c, ∀ q ∈ RibbonGraphB.unitSquare, N.plaque c q ∈ P.reach S →
    (N.IsFanOrEdge c ∧ ∀ q' ∈ RibbonGraphB.unitSquare, 1 < P.depth (N.plaque c q')) ∨
    ((N.IsBoundaryFan c ∨ N.IsBoundaryFieldCoupon c) ∧
      ∃ x₀ ∈ Ioo (0 : ℝ) 1, CrossesAt P.depth (N.plaque c) x₀ ∧
        (∀ y, N.kind c = .boundaryVertex y →
          ∃ t ∈ Icc (0 : ℝ) 1, P.proj (N.plaque c (x₀, t)) = y.1) ∧
        ∀ q' ∈ RibbonGraphB.unitSquare, 1 / 2 < P.depth (N.plaque c q'))
  slice : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ P.reach S → (N.strand r s).2 = 0
  framing : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ P.reach S → N.framing r s = (0, 1)
  inner : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ P.reach S →
    1 < P.depth (N.strand r s).1 →
      N.colouring.ribbon r = A
  line : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ P.reach S →
    P.depth (N.strand r s).1 = 1 → N.EndsAsModule r ∧
      ∀ y : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt),
        P.proj (N.strand r s).1 = y.1 → N.colouring.ribbon r = (X.segmentLabel y).X
  outer : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ P.reach S →
    P.depth (N.strand r s).1 < 1 → ∃ b, N.IsBoundaryLeg b r ∧ P.proj (N.strand r s).1 = X.bdryPt b

end Network

end DefectTQFT.FRS

end
