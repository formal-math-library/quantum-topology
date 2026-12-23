/-
The intermediate forms of the networks of the prescription.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.InRegion

/-!
# Settled networks

On the way to a drawn network a network of the prescription keeps the fragments in discs at the
bulk insertions and the shifted boundary in a collar; then the fragments get a single exit, the
legs of the boundary fields become straight and the other coupons become stars.

## Main definitions

* `DefectTQFT.Net.Disc.cone`: the radial segments to a set on the circle of a disc.
* `DefectTQFT.FRS.Network.coned`: the points of a network with some discs coned.
* `DefectTQFT.FRS.IsInsertionDiscs`: discs at the bulk insertions.
* `DefectTQFT.FRS.Network.IsSettled`: settled networks.
* `DefectTQFT.FRS.Network.HasSingleExit`: one ribbon leaves each fragment.
* `DefectTQFT.FRS.Network.HasStraightLegs`: straight ribbons of boundary fields.
* `DefectTQFT.FRS.Network.IsStarred`: the outer coupons are stars in disjoint discs.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- The discs around the insertions of a normal form. -/
structure IsInsertionDiscs (W : X.Bulk → Net.Disc X.carrier) : Prop where
  centre : ∀ b, (W b).centrePt = X.bulkPt b
  interior : ∀ b, (W b).carrier ⊆ (𝓡∂ 2).interior X.carrier
  disjoint : ∀ b b', b ≠ b' → Disjoint (W b).carrier (W b').carrier

/-- The radial segments of the disc to the points of a set on its circle. -/
def _root_.DefectTQFT.Net.Disc.cone {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X]
    (U : Net.Disc X) (S : Set X) : Set X :=
  {x ∈ U.carrier | ∃ p ∈ S ∩ U.rim, ∃ s ∈ Icc (0 : ℝ) 1,
    U.coord x = U.centre + s • (U.coord p - U.centre)}

/-- The points of a network with the parts in some discs replaced by radial segments to the
points on their circles. -/
def Network.coned {J : Type*} (N : Network X) (U : J → Net.Disc X.carrier) : Set X.carrier :=
  (N.trace \ ⋃ i, (U i).openPart) ∪ ⋃ i, (U i).cone N.trace

/-- A network of the prescription after isotopies and the insertion of one edge next to each bulk
insertion: all is in the slice and in one collar as the prescription says, except inside the discs
at the insertions, each of which holds the fragment and lets two ribbons out along radii; with
these discs coned the faces are discs. -/
structure Network.IsSettled (N : Network X) (D : Double X) (depth : X.carrier → ℝ)
    (proj : X.carrier → X.carrier) (W : X.Bulk → Net.Disc X.carrier) : Prop where
  isCollar : IsCollar depth proj
  shifted : N.IsShiftedBoundary depth proj
  faces : HasDiscFaces depth (N.coned W)
  fragment : ∀ b, (∃! c, N.kind c = .bulkField b) ∧ (∃! c, N.kind c = .pair b) ∧
    ∀ c, (N.kind c = .pair b ∨ N.kind c = .bulkField b) →
      N.HasShape c ∧ N.plaque c '' RibbonGraphB.unitSquare ⊆ (W b).openPart
  boundaryField : ∀ b, ∃! c, N.kind c = .boundaryField b
  boundary : ∀ c, ((∃ b, N.kind c = .boundaryField b) ∨ ∃ y, N.kind c = .boundaryVertex y) →
    N.HasShape c ∧ ∀ b, Disjoint (N.plaque c '' RibbonGraphB.unitSquare) (W b).carrier
  vertex : ∀ c, N.kind c = .vertex → ∃ (n : ℕ) (top : List (Fin N.graph.ribbons)),
    top.length = n + 1 ∧ N.LegsAre c [] top ∧ (∀ r ∈ top, N.colouring.ribbon r = A) ∧
      Arrow.mk (N.colouring.coupon c) = Arrow.mk (FrobeniusNetwork.fan A n)
  edge : ∀ c, N.kind c = .edge → ∃ a b, N.LegsAre c [a, b] [] ∧ N.colouring.ribbon a = A ∧
    N.colouring.ribbon b = A ∧
      Arrow.mk (N.colouring.coupon c) = Arrow.mk (FrobeniusNetwork.pairing A)
  apart : ∀ c, (N.kind c = .vertex ∨ N.kind c = .edge) → ∀ b,
    Disjoint (N.plaque c '' RibbonGraphB.unitSquare) (W b).carrier ∨
      N.plaque c '' RibbonGraphB.unitSquare ⊆ (W b).openPart
  target : ∀ c r, (r, false) ∈ N.graph.legs c true → N.EndsAsModule r ∨
    (N.colouring.ribbon r = A ∧ ((∃ b, N.kind c = .pair b ∧ N.EndsAtBulk b r) ∨
      ∃ e, N.kind e = .edge ∧ (r, true) ∈ N.graph.legs e false))
  free : ∀ r e, N.graph.IsFree (r, e) ↔
    e = false ∧ ((∃ b above, N.IsVertical b above r) ∨ ∃ b, N.IsBoundaryLeg b r)
  slice : ∀ r, N.IsPlanar r → ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).2 = 0
  inside : ∀ r, N.IsPlanar r → ∀ s ∈ Ioc (0 : ℝ) 1,
    (N.strand r s).1 ∈ (𝓡∂ 2).interior X.carrier
  framing : ∀ r, N.IsPlanar r →
    (∀ b, N.IsBoundaryLeg b r → IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b)) →
      ∀ s ∈ Ioo (0 : ℝ) 1, N.framing r s = (0, 1)
  leg : ∀ b r, N.IsBoundaryLeg b r → N.strand r 0 = (X.bdryPt b, 0) ∧
    (¬ IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b) → ∀ s ∈ Ioo (0 : ℝ) 1,
      (N.framing r s).1 = 0 ∨ IsPositivePair X.orientation (N.strand r s).1 (N.framing r s).1
        (curveVelocity (N.strand r) s).1)
  disc_deep : ∀ b, ∀ x ∈ (W b).carrier, 1 < depth x
  region : N.IsInRegion D
  column : ∀ b r above, N.IsVertical b above r → ∀ s ∈ Icc (0 : ℝ) 1,
    (N.strand r s).1 ∈ (W b).openPart
  slab : ∀ b r above, N.IsVertical b above r → ∀ s ∈ Icc (0 : ℝ) 1,
    (N.strand r s).1 ≠ X.bulkPt b → ∀ y ∈ (W b).carrier, (N.strand r s).2 ^ 2 < D.height y
  exits : ∀ b, ∃ (R : ℝ) (t : Fin 2 → ℝ), 0 < R ∧ R < (W b).radius ∧
    Function.Injective (fun j => Net.dir (t j)) ∧
    (∀ x ∈ (W b).carrier, R ≤ dist ((W b).coord x) (W b).centre →
      (x ∈ N.trace ↔ ∃ j ρ, (W b).coord x = Net.polar (W b).centre ρ (t j) ∧ 0 ≤ ρ)) ∧
    (∀ c, ∀ q ∈ RibbonGraphB.unitSquare, N.plaque c q ∈ (W b).carrier →
      dist ((W b).coord (N.plaque c q)) (W b).centre < R) ∧
    ∀ ρ ∈ Icc R (W b).radius, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand i s).1 ∈ (W b).carrier →
      dist ((W b).coord (N.strand i s).1) (W b).centre ≤ ρ → ∀ s' ∈ Icc (0 : ℝ) 1, s' ≤ s →
        (N.strand i s').1 ∈ (W b).carrier ∧
          dist ((W b).coord (N.strand i s').1) (W b).centre ≤ ρ

/-- In the disc of radius `r` inside that of an insertion lie the fragment and the columns, one
ribbon leaves it, and up to the larger circle the network is planar, connected and misses a
radius. -/
structure Network.HasSingleExit (N : Network X) (W : X.Bulk → Net.Disc X.carrier)
    (r : X.Bulk → ℝ) : Prop where
  bound : ∀ b, 0 < r b ∧ r b < (W b).radius
  rim : ∀ b, (N.trace ∩ ((W b).shrink (r b) (bound b).1 (bound b).2.le).rim).Subsingleton ∧
    Net.CutsCleanly ∅ N.trace ((W b).shrink (r b) (bound b).1 (bound b).2.le)
  connected : ∀ b, IsPreconnected (N.trace ∩
    ((W b).carrier \ ((W b).shrink (r b) (bound b).1 (bound b).2.le).openPart))
  planar : ∀ b, N.IsPlanarIn
    ((W b).carrier \ ((W b).shrink (r b) (bound b).1 (bound b).2.le).openPart)
  inner : ∀ b c, (N.kind c = .pair b ∨ N.kind c = .bulkField b) →
    N.plaque c '' RibbonGraphB.unitSquare ⊆
      ((W b).shrink (r b) (bound b).1 (bound b).2.le).openPart
  column : ∀ b i above, N.IsVertical b above i → ∀ s ∈ Icc (0 : ℝ) 1,
    (N.strand i s).1 ∈ ((W b).shrink (r b) (bound b).1 (bound b).2.le).openPart
  gap : ∀ b, ∃ t, ∀ ρ ∈ Icc (r b) (W b).radius,
    (W b).coord.symm (Net.polar (W b).centre ρ t) ∉ N.trace

/-- The legs of the boundary fields are straight in the collar and vertical beyond depth `1/2`. -/
structure Network.HasStraightLegs (N : Network X) (depth : X.carrier → ℝ)
    (proj : X.carrier → X.carrier) : Prop where
  line : ∀ b r, N.IsBoundaryLeg b r →
    StrictMonoOn (fun s => depth (N.strand r s).1) (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, depth (N.strand r s).1 < 1 ∧ proj (N.strand r s).1 = X.bdryPt b
  vertical : ∀ b r, N.IsBoundaryLeg b r → ∀ s ∈ Icc (0 : ℝ) 1,
    1 / 2 ≤ depth (N.strand r s).1 → N.framing r s = (0, 1)

/-- The coupon `c` is a small square around the centre of the disc `U`, out of which the network
runs along rays.  At a boundary coupon the line of depth `1` is the vertical diameter, the centre
over the point which names the coupon, and the part of the coupon in the collar lies over the
open diameter. -/
structure Network.IsStarCoupon (N : Network X) (c : Fin N.graph.coupons)
    (U : Net.Disc X.carrier) (depth : X.carrier → ℝ) (proj : X.carrier → X.carrier) : Prop where
  interior : U.carrier ⊆ (𝓡∂ 2).interior X.carrier
  deep : (N.kind c = .vertex ∨ N.kind c = .edge) → ∀ x ∈ U.carrier, 1 < depth x
  line : ((∃ b, N.kind c = .boundaryField b) ∨ ∃ y, N.kind c = .boundaryVertex y) →
    (∀ x ∈ U.carrier, 1 / 2 < depth x ∧ (depth x = 1 ↔ U.coord x 0 = U.centre 0) ∧
      (depth x < 1 ↔ U.centre 0 < U.coord x 0)) ∧
    ∀ q ∈ RibbonGraphB.unitSquare, depth (N.plaque c q) ≤ 1 →
      ∃ y ∈ U.openPart, depth y = 1 ∧ proj (N.plaque c q) = proj y
  field : ∀ b, N.kind c = .boundaryField b → proj U.centrePt = X.bdryPt b
  named : ∀ y, N.kind c = .boundaryVertex y → proj U.centrePt = y.1
  only : ∀ c', c' ≠ c → Disjoint (N.plaque c' '' RibbonGraphB.unitSquare) U.carrier
  square : ∃ a : ℝ, 0 < a ∧ a * 2 < U.radius ∧
    ∀ x, x ∈ N.plaque c '' RibbonGraphB.unitSquare ↔ x ∈ U.chart.source ∧
      ∀ i, |U.coord x i - U.centre i| ≤ a
  rays : ∃ (n : ℕ) (t : Fin n → ℝ), 0 < n ∧ (N.kind c = .edge → n = 2) ∧
    Function.Injective (fun j => Net.dir (t j)) ∧
    ∀ x ∈ U.carrier, x ∉ N.plaque c '' RibbonGraphB.unitSquare →
      (x ∈ N.trace ↔ ∃ j ρ, U.coord x = Net.polar U.centre ρ (t j) ∧ 0 ≤ ρ)

/-- The coupon lies outside the discs of the insertions. -/
def Network.IsOuterCoupon (N : Network X) (W : X.Bulk → Net.Disc X.carrier)
    (c : Fin N.graph.coupons) : Prop :=
  ∀ b, Disjoint (N.plaque c '' RibbonGraphB.unitSquare) (W b).carrier

/-- The coupons outside the discs of the insertions are stars in disjoint discs. -/
structure Network.IsStarred (N : Network X) (W : X.Bulk → Net.Disc X.carrier)
    (U : {c // N.IsOuterCoupon W c} → Net.Disc X.carrier) (depth : X.carrier → ℝ)
    (proj : X.carrier → X.carrier) : Prop where
  star : ∀ c, N.IsStarCoupon c.1 (U c) depth proj
  disjoint : ∀ c c', c ≠ c' → Disjoint (U c).carrier (U c').carrier
  apart : ∀ c b, Disjoint (U c).carrier (W b).carrier

end DefectTQFT.FRS

end
