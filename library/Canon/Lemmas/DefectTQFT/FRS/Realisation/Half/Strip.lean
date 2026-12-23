/-
Networks that show a drawing with a line in a column chart.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.Column
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.PlaceBoundary
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Model
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Network
import Canon.Lemmas.RibbonGraph.Eval.Centred

/-!
# Strip parts

A network shows a strip in a column chart when over the rectangle it is planar, its coupons are in
the open square or off the rectangle, and near both edges of the square it consists of straight
lines.  The strip has a line when a vertical is covered by module ribbons and coupons of the
boundary that rise along it, with ribbons of `A` on its left and only ribbons of boundary fields on
its right.

## Main definitions

* `DefectTQFT.FRS.IsStripPart Γ N a b`: strips, with the places of their lines.
* `DefectTQFT.FRS.IsEdgeHeading Γ N t a col ε`: colours and directions of the lines at a height.
* `DefectTQFT.FRS.IsHalfStrip Γ N a b ℓ src tgt`: strips with a line.
* `DefectTQFT.FRS.IsStripDrawing Γ N T`: diagrams that draw the strip.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Function
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- Over the rectangle of the chart the network is a planar drawing in the unit square with
straight lines up from the places `a` and down from the places `b`. -/
structure IsStripPart (Γ : ColumnChart X) (N : Network X) {n m : ℕ} (a : Fin n → ℝ)
    (b : Fin m → ℝ) : Prop where
  strictMono : StrictMono a
  strictMono_bottom : StrictMono b
  mem_Ioo : ∀ i, a i ∈ Ioo (0 : ℝ) 1
  mem_Ioo_bottom : ∀ i, b i ∈ Ioo (0 : ℝ) 1
  coupon : ∀ c, N.plaque c '' unitSquare ⊆ Γ '' openSquare ∨
    Disjoint (N.plaque c '' unitSquare) (Γ '' columnRect)
  slice : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ Γ '' columnRect →
    (N.strand r s).2 = 0 ∧ N.framing r s = (0, 1)
  ends : ∀ p, (N.strand p.1 (level p.2)).1 ∈ Γ '' columnRect → ∃ c top, p ∈ N.graph.legs c top
  inside : ∀ q ∈ columnRect, Γ q ∈ N.trace → q.1 ∈ Ioo (0 : ℝ) 1
  straight : ∃ ε > 0, ∀ q ∈ columnRect,
    (1 - ε ≤ q.2 → (Γ q ∈ N.trace ↔ q.1 ∈ range a)) ∧
      (q.2 ≤ ε → (Γ q ∈ N.trace ↔ q.1 ∈ range b))

/-- At the height `t` the lines over the places `a` carry the colours `col` and are run upwards
where `ε` is true, downwards otherwise. -/
def IsEdgeHeading (Γ : ColumnChart X) (N : Network X) (t : ℝ) {n : ℕ} (a : Fin n → ℝ)
    (col : Fin n → C) (ε : Fin n → Bool) : Prop :=
  ∀ i, ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), N.strand r s = (Γ (a i, t), 0) ∧
    curveVelocity (N.strand r) s = (Γ.diff (a i, t) (0, x * outward (ε i)), 0) ∧
    N.colouring.ribbon r = col i

/-- The ribbon runs upwards in the chart at the parameter. -/
def RisesAt (Γ : ColumnChart X) (N : Network X) (r : Fin N.graph.ribbons) (s : ℝ) : Prop :=
  ∃ d : ℝ × ℝ, 0 < d.2 ∧
    curveVelocity (N.strand r) s = (Γ.diff (Γ.inv (N.strand r s).1) d, 0)

/-- The coupon in the square covers the point of the vertical `ℓ` at the height `t`. -/
def CoversLineAt (Γ : ColumnChart X) (N : Network X) (ℓ : ℝ) (c : Fin N.graph.coupons) (t : ℝ) :
    Prop :=
  N.plaque c '' unitSquare ⊆ Γ '' openSquare ∧ (ℓ, t) ∈ Γ.inv '' (N.plaque c '' unitSquare)

/-- A field coupon in the square covers the vertical `ℓ` below the height `t`. -/
def FieldBelow (Γ : ColumnChart X) (N : Network X) (ℓ t : ℝ) : Prop :=
  ∃ c β t', N.kind c = .boundaryField β ∧ CoversLineAt Γ N ℓ c t' ∧ t' < t

/-- The field of the boundary insertion `β` is in the open square. -/
def HasFieldIn (Γ : ColumnChart X) (N : Network X) (β : X.Bdry) : Prop :=
  ∃ c, N.kind c = .boundaryField β ∧ N.plaque c '' unitSquare ⊆ Γ '' openSquare

/-- The strip has the vertical `ℓ` as a line of module ribbons which rises from the module `src`,
changing to `tgt` at the field on it, if there is one. -/
structure IsHalfStrip (Γ : ColumnChart X) (N : Network X) {n m : ℕ} (a : Fin n → ℝ)
    (b : Fin m → ℝ) (ℓ : ℝ) (src tgt : Mod C A) : Prop where
  strip : IsStripPart Γ N a b
  mem_line : ℓ ∈ Ioo (0 : ℝ) 1
  /-- The only line at the top on or right of the vertical is the vertical. -/
  top_line : ∀ i, a i < ℓ ∨ (a i = ℓ ∧ i.1 + 1 = n)
  /-- The lines at the bottom are the vertical and lines right of it. -/
  bottom_line : ∀ i, (i.1 = 0 → b i = ℓ) ∧ (i.1 ≠ 0 → ℓ < b i)
  covered : ∀ t ∈ Icc (-1 : ℝ) 2, Γ (ℓ, t) ∈ N.trace
  /-- Coupons are left of the vertical, or they are of the boundary and cross it upwards. -/
  coupon : ∀ c, N.plaque c '' unitSquare ⊆ Γ '' openSquare →
    (N.IsFanOrEdge c ∧ ∀ q ∈ unitSquare, (Γ.inv (N.plaque c q)).1 < ℓ) ∨
    ((N.IsBoundaryFan c ∨ N.IsBoundaryFieldCoupon c) ∧ ∃ x₀ ∈ Ioo (0 : ℝ) 1,
      (∀ q ∈ unitSquare, ((Γ.inv (N.plaque c q)).1 < ℓ ↔ q.1 < x₀) ∧
        ((Γ.inv (N.plaque c q)).1 = ℓ ↔ q.1 = x₀)) ∧
      StrictMonoOn (fun t => (Γ.inv (N.plaque c (x₀, t))).2) (Icc 0 1))
  left : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ Γ '' columnRect →
    (Γ.inv (N.strand r s).1).1 < ℓ → N.colouring.ribbon r = A
  line : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ Γ '' columnRect →
    (N.EndsAsModule r ↔ (Γ.inv (N.strand r s).1).1 = ℓ) ∧ (N.EndsAsModule r → RisesAt Γ N r s)
  right : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ Γ '' columnRect →
    ((∃ β, N.IsBoundaryLeg β r) ↔ ℓ < (Γ.inv (N.strand r s).1).1)
  /-- Ribbons of boundary fields come into the rectangle from outside. -/
  leg_start : ∀ β r, N.IsBoundaryLeg β r → (N.strand r 0).1 ∉ Γ '' columnRect
  /-- One field at most, from `src` to `tgt`. -/
  field : ∀ c β, N.kind c = .boundaryField β → N.plaque c '' unitSquare ⊆ Γ '' openSquare →
    X.bdrySource β = src ∧ X.bdryTarget β = tgt ∧ m = 2 ∧
      ∀ c' β', N.kind c' = .boundaryField β' → N.plaque c' '' unitSquare ⊆ Γ '' openSquare →
        c' = c
  /-- Without a field there is one bottom place and one module. -/
  no_field : (∀ c β, N.kind c = .boundaryField β →
    ¬ N.plaque c '' unitSquare ⊆ Γ '' openSquare) → m = 1 ∧ src = tgt
  /-- The vertices on the line below the field are at `src`, those above it at `tgt`. -/
  stage : ∀ c y t, N.kind c = .boundaryVertex y → CoversLineAt Γ N ℓ c t →
    (FieldBelow Γ N ℓ t → X.segmentLabel y = tgt) ∧
      (¬ FieldBelow Γ N ℓ t → X.segmentLabel y = src)
  /-- The ribbons of the line carry `src` below the field and `tgt` above it. -/
  line_colour : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    (N.strand r s).1 = Γ (ℓ, t) →
    (FieldBelow Γ N ℓ t → N.colouring.ribbon r = tgt.X) ∧
      (¬ FieldBelow Γ N ℓ t → N.colouring.ribbon r = src.X)
  linked : ∀ x ∈ Γ ⁻¹' N.trace ∩ unitSquare,
    ∃ i, x ∈ connectedComponentIn (Γ ⁻¹' N.trace ∩ unitSquare) (a i, 1)

/-- The strip with a line is normal: its coupons are upright and the ribbons right of the line
rise. -/
structure IsNormalStrip (Γ : ColumnChart X) (N : Network X) {n m : ℕ} (a : Fin n → ℝ)
    (b : Fin m → ℝ) (ℓ : ℝ) (src tgt : Mod C A) : Prop
    extends IsHalfStrip Γ N a b ℓ src tgt where
  upright : IsUprightIn Γ N
  right_rises : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ Γ '' columnRect →
    ℓ < (Γ.inv (N.strand r s).1).1 → RisesAt Γ N r s

/-- The diagram draws the network in the square of the chart. -/
structure IsStripDrawing (Γ : ColumnChart X) (N : Network X) {B B' : Boundary C}
    (T : Diagram B B') : Prop where
  dir : ∀ r, T.graph.dir r = true
  annular : ∀ r, T.graph.annular r = false
  inPlane : T.InCentrePlane
  /-- Each ribbon is a part of one of the network, run alike. -/
  ribbon : ∀ r, ∃ r₀, T.colouring.ribbon r = N.colouring.ribbon r₀ ∧
    ∀ u ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, (T.strand r u).2 ∈ unitSquare ∧
      N.strand r₀ s = (Γ (T.strand r u).2, 0) ∧ ∃ x > (0 : ℝ),
        (x • curveVelocity (N.strand r₀) s : EuclideanSpace ℝ (Fin 2) × ℝ) =
          (Γ.diff (T.strand r u).2 (deriv (T.strand r) u).2, 0)
  coupon : ∀ c, ∃ c₀, N.plaque c₀ '' unitSquare ⊆ Γ '' openSquare ∧
    (∃ l r b t : ℝ, l < r ∧ b < t ∧ ∀ q ∈ unitSquare,
      T.plaque c q = (1 / 2, l + (r - l) * q.1, b + (t - b) * q.2) ∧
        N.plaque c₀ q = Γ (l + (r - l) * q.1, b + (t - b) * q.2)) ∧
    Arrow.mk (T.colouring.coupon c) = Arrow.mk (N.colouring.coupon c₀) ∧
    ∀ top, List.Forall₂ (fun p p₀ => p.2 = p₀.2 ∧
        N.strand p₀.1 (level p₀.2) = (Γ (T.strand p.1 (level p.2)).2, 0) ∧
        T.colouring.ribbon p.1 = N.colouring.ribbon p₀.1)
      (T.graph.legs c top) (N.graph.legs c₀ top)
  trace_eq : FrobeniusNetwork.planarTrace T = Γ ⁻¹' N.trace ∩ unitSquare

end DefectTQFT.FRS

end
