/-
Triangulations of a world sheet and the ribbon graphs placed on them.
-/
import Canon.DefectTQFT.FRS.Network

/-!
# Networks placed on a triangulation

The prescription of Fuchs, Runkel and Schweigert starts from a triangulation of the world sheet, in
the dual sense: few edges at a vertex, any number at a face.  On its vertices and edges it places
fragments of a ribbon graph.  Here these steps are written down as in the source, independently of
the conditions `DefectTQFT.FRS.Network.IsFRS` on the finished graph.

## Main definitions

* `DefectTQFT.FRS.DualTriangulation X`: the triangulations of step (i).
* `DefectTQFT.FRS.DualTriangulation.IsFragment`: the fragments of steps (iii)–(ix).
* `DefectTQFT.FRS.DualTriangulation.Placement T N D`: the network `N` is placed on `T`.

## See more

* J. Fjelstad, J. Fuchs, I. Runkel, C. Schweigert, *TFT construction of RCFT correlators V*,
  Appendix A.2.
-/

open CategoryTheory MonoidalCategory Set Filter
open RibbonGraphB (level unitSquare)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- The curve `f` represents the arc germ of the bulk insertion `b`. -/
def IsBulkArc (b : X.Bulk) (f : ℝ → X.carrier) : Prop :=
  ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ f 0 ∧ f 0 = X.bulkPt b ∧
    ∃ a > (0 : ℝ), (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) f 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
      a • (X.bulkVec b : EuclideanSpace ℝ (Fin 2))

variable (X) in
/-- The triangulations of the world sheet `X` from which the prescription starts: finite graphs with
two- or three-valent vertices, whose faces are open discs.

* Edges cover the boundary.
* The two-valent vertices are the marked points.
* At a bulk insertion edges cover a representative of its arc germ, which arrives on the edge
  `behind` and leaves on the edge `ahead`. -/
structure DualTriangulation where
  /-- The edges inside the surface. -/
  Inner : Type
  /-- The edges on the boundary. -/
  Outer : Type
  finite_inner : Finite Inner
  finite_outer : Finite Outer
  /-- The edges, as curves. -/
  edge : Inner ⊕ Outer → ℝ → X.carrier
  continuousOn_edge : ∀ e, ContinuousOn (edge e) (Icc 0 1)
  /-- Between its ends an edge meets neither itself nor another edge. -/
  edge_injective : ∀ e e', ∀ s ∈ Ioo (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    edge e s = edge e' s' → e = e' ∧ s = s'
  /-- At a marked point two edges end. -/
  card_of_mark : ∀ x ∈ range X.bulkPt ∪ range X.bdryPt,
    Nat.card {h : (Inner ⊕ Outer) × Bool // edge h.1 (level h.2) = x} = 2
  /-- At every other vertex three edges end. -/
  card_of_not_mark : ∀ g : (Inner ⊕ Outer) × Bool,
    edge g.1 (level g.2) ∉ range X.bulkPt ∪ range X.bdryPt →
      Nat.card {h : (Inner ⊕ Outer) × Bool // edge h.1 (level h.2) = edge g.1 (level g.2)} = 3
  /-- Edges cover the boundary. -/
  boundary_eq : (𝓡∂ 2).boundary X.carrier = ⋃ e, edge (.inr e) '' Icc 0 1
  /-- The faces are open discs. -/
  faces : ∀ x ∉ ⋃ e, edge e '' Icc 0 1,
    Nonempty (connectedComponentIn (⋃ e, edge e '' Icc 0 1)ᶜ x ≃ₜ ℝ × ℝ)
  /-- The end of an edge at which the germ of a bulk insertion leaves. -/
  ahead : X.Bulk → Inner × Bool
  /-- The end of an edge at which the germ of a bulk insertion arrives. -/
  behind : X.Bulk → Inner × Bool
  /-- These edges cover the germ. -/
  germ : ∀ b, ∃ f, IsBulkArc b f ∧
    (∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ s ∈ Icc (0 : ℝ) 1, |s - level (ahead b).2| < 1 / 2 ∧
      edge (.inl (ahead b).1) s = f t) ∧
    ∀ᶠ t in 𝓝[<] (0 : ℝ), ∃ s ∈ Icc (0 : ℝ) 1, |s - level (behind b).2| < 1 / 2 ∧
      edge (.inl (behind b).1) s = f t

namespace Network

variable (N : Network X)

/-- The deformation `H` shrinks the coupons of `N` to points, while it takes onto `X` the part of
the slice beyond the depth `1`, the world sheet as it is embedded in its connecting manifold. -/
structure IsShrinking (d : X.carrier → ℝ) (H : ℝ → X.carrier → X.carrier) : Prop where
  continuousOn : ContinuousOn (Function.uncurry H) (Icc 0 1 ×ˢ {x | 1 ≤ d x})
  start : ∀ x, 1 ≤ d x → H 0 x = x
  injOn : ∀ s ∈ Ico (0 : ℝ) 1, InjOn (H s) {x | 1 ≤ d x}
  surjOn : SurjOn (H 1) {x | 1 ≤ d x} univ
  boundary : H 1 '' {x | d x = 1} = (𝓡∂ 2).boundary X.carrier
  eq_iff : ∀ x y, 1 ≤ d x → 1 ≤ d y → (H 1 x = H 1 y ↔
    x = y ∨ ∃ c, x ∈ N.plaque c '' unitSquare ∧ y ∈ N.plaque c '' unitSquare)

/-- The coupon `c` is put on the place `S`: there the deformation `H` shrinks it to a point. -/
def IsPutOn (d : X.carrier → ℝ) (H : ℝ → X.carrier → X.carrier) (c : Fin N.graph.coupons)
    (S : Set X.carrier) : Prop :=
  ∃ x ∈ N.plaque c '' unitSquare, 1 ≤ d x ∧ H 1 x ∈ S

end Network

namespace DualTriangulation

variable (T : DualTriangulation X)

/-- The union of the edges. -/
def carrier : Set X.carrier := ⋃ e, T.edge e '' Icc 0 1

/-- The vertex at an end of an inner edge. -/
def innerEnd (h : T.Inner × Bool) : X.carrier := T.edge (.inl h.1) (level h.2)

/-- The vertex at an end of an edge on the boundary. -/
def outerEnd (g : T.Outer × Bool) : X.carrier := T.edge (.inr g.1) (level g.2)

/-- The ribbons which are placed on a triangulation: one of `A` from each end of an inner edge to
its middle, one of a module on each boundary edge, one of `A` inside the fragment of a bulk
insertion, and those which join the fields to the boundary of the connecting manifold. -/
inductive Band : Type
  | half (e : T.Inner) (i : Bool)
  | module (e : T.Outer)
  | link (b : X.Bulk)
  | column (b : X.Bulk) (above : Bool)
  | leg (b : X.Bdry)

/-- The edge along which a ribbon runs. -/
def Band.edge : T.Band → Option (T.Inner ⊕ T.Outer)
  | .half e _ => some (.inl e)
  | .module e => some (.inr e)
  | .link b => some (.inl (T.behind b).1)
  | .column _ _ => none
  | .leg _ => none

/-- The fragments of the prescription: the kind of the coupon, the vertex or the edge on which it is
placed, and the ribbons at its bottom and at its top, from left to right.

* `vertex`: at an inner vertex three ribbons leave, in any of the cyclic orders of the drawing;
* `edge`: on an inner edge those from its ends meet, in either order;
* `boundaryVertex`, `boundaryField`: at a vertex on the boundary the ribbon of one boundary edge
  arrives and that of the other leaves, together with the ribbon of the inner edge, or of the field;
* `pair`, `bulkField`: at a bulk insertion the ribbon of `A` runs along the germ through the field. -/
inductive IsFragment : CouponKind X → Set X.carrier → List T.Band → List T.Band → Prop
  | vertex (h₁ h₂ h₃ : T.Inner × Bool) (hne : [h₁, h₂, h₃].Nodup) (x : X.carrier)
      (hx : ∀ h ∈ [h₁, h₂, h₃], T.innerEnd h = x) :
      IsFragment .vertex {x} [] [.half h₁.1 h₁.2, .half h₂.1 h₂.2, .half h₃.1 h₃.2]
  | edge (e : T.Inner) (i : Bool) :
      IsFragment .edge (T.edge (.inl e) '' Ioo 0 1) [.half e i, .half e !i] []
  | boundaryVertex (x : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt)) (h : T.Inner × Bool)
      (hx : T.innerEnd h = x) (g g' : T.Outer × Bool) (hne : g ≠ g')
      (hg : ∀ f ∈ [g, g'], T.outerEnd f = x) :
      IsFragment (.boundaryVertex x) {x.1} [.module g.1] [.half h.1 h.2, .module g'.1]
  | boundaryField (b : X.Bdry) (g g' : T.Outer × Bool) (hne : g ≠ g')
      (hg : ∀ f ∈ [g, g'], T.outerEnd f = X.bdryPt b) :
      IsFragment (.boundaryField b) {X.bdryPt b} [.module g.1, .leg b] [.module g'.1]
  | pair (b : X.Bulk) :
      IsFragment (.pair b) (T.edge (.inl (T.behind b).1) '' Ioo 0 1) []
        [.link b, .half (T.behind b).1 (T.behind b).2]
  | bulkField (b : X.Bulk) :
      IsFragment (.bulkField b) {X.bulkPt b} [.column b true, .link b, .column b false]
        [.half (T.ahead b).1 (T.ahead b).2]

/-- The network `N` is the ribbon graph which the prescription places on the triangulation `T`, in
the connecting manifold of the double `D`.

* `ribbon`, `shape`, `fragment`, `free`: its ribbons are those placed on `T`, every coupon with its
  ribbons is a fragment and lies where this is placed, and free ends are starts of ribbons of fields.
* `carrier`, `along`: when the coupons are shrunk to points, the planar part becomes `T`, the
  ribbons running along their edges, those on the boundary at depth `1` and the others deeper.
* `crosses`, `leg`: the fragments on the boundary lie across it, and the ribbons of boundary fields
  run up to them over their insertions.
* `bdryTrack`, `bulkTrack`: the fragments on the boundary are moved to their places along the lines
  of the collar, those at bulk insertions in a disc around their vertical ribbons.
* `drawn`: in the connecting manifold it is drawn as in the figures.

As the coupon of a bulk insertion may turn on its way, `T` is meant up to full turns there. -/
structure Placement (N : Network X) (D : Double X) where
  ribbon : T.Band ≃ Fin N.graph.ribbons
  /-- The depth of a collar of the boundary. -/
  depth : X.carrier → ℝ
  /-- The projection of the collar. -/
  proj : X.carrier → X.carrier
  isCollar : IsCollar depth proj
  /-- The deformation which shrinks the coupons. -/
  deform : ℝ → X.carrier → X.carrier
  isShrinking : N.IsShrinking depth deform
  shape : ∀ c, N.HasShape c
  fragment : ∀ c, ∃ S bot top, T.IsFragment (N.kind c) S bot top ∧
    N.LegsAre c (bot.map ribbon) (top.map ribbon) ∧ N.IsPutOn depth deform c S
  free : ∀ y i, N.graph.IsFree (ribbon y, i) ↔
    i = false ∧ ((∃ b above, y = .column b above) ∨ ∃ b, y = .leg b)
  carrier : ∀ x, 1 ≤ depth x → (deform 1 x ∈ T.carrier ↔ x ∈ N.shadow)
  along : ∀ y e, y.edge = some e → ∀ s ∈ Ioo (0 : ℝ) 1,
    deform 1 (N.strand (ribbon y) s).1 ∈ T.edge e '' Ioo 0 1 ∧
      1 ≤ depth (N.strand (ribbon y) s).1 ∧ (depth (N.strand (ribbon y) s).1 = 1 ↔ e.isRight)
  crosses : ∀ c, ((∃ y, N.kind c = .boundaryVertex y) ∨ ∃ b, N.kind c = .boundaryField b) →
    ∃ x₀ ∈ Ioo (0 : ℝ) 1, CrossesAt depth (N.plaque c) x₀
  leg : ∀ b, (∀ s ∈ Icc (0 : ℝ) 1, depth (N.strand (ribbon (.leg b)) s).1 < 1) ∧
    ∀ x ∈ collarLine depth proj (X.bdryPt b),
      x ∈ (fun s => (N.strand (ribbon (.leg b)) s).1) '' Icc 0 1 ∨
        ∃ c, N.kind c = .boundaryField b ∧ x ∈ N.plaque c '' unitSquare
  bdryTrack : ∀ c, ∀ y ∈ (𝓡∂ 2).boundary X.carrier, N.IsPutOn depth deform c {y} →
    ∃ x ∈ N.plaque c '' unitSquare, depth x = 1 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, deform s x ∈ collarLine depth proj y
  bulkTrack : ∀ b, ∃ U : Set X.carrier, IsOpen U ∧ Nonempty (U ≃ₜ ℝ × ℝ) ∧
    U ∩ range X.bulkPt = {X.bulkPt b} ∧
    (∀ above, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand (ribbon (.column b above)) s).1 ∈ U) ∧
    ∀ c, N.kind c = .bulkField b → ∀ s ∈ Icc (0 : ℝ) 1, deform s '' (N.plaque c '' unitSquare) ⊆ U
  drawn : N.IsPlacedIn D.height

end DualTriangulation

end DefectTQFT.FRS

end
