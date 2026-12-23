/-
Surgery presentations of closed coloured G-graphs and their value.
-/
import Canon.FurtherTheory.GraphHQFT.CouponBraid
import Canon.Lemmas.FurtherTheory.GraphHQFT.Row
import Canon.FieldTheoryResults.SurgeryHQFT.Presentation

/-!
# Surgery presentations of closed coloured `G`-graphs

A `G`-graph in a closed manifold is presented by a framed link and a graph in space.  With a coupon
inserted in each component, the link and the graph form one `G`-graph in the 3-sphere.  It is drawn
as the closure of a braid that passes a page, on which coupons stand and arcs turn.  A colouring of
the given `G`-graph and colours of the link colour the drawing, and the functor of coloured
`G`-graphs has a value on it, which the surgery formula sums over the colours of the link.

## Main definitions

* `FurtherTheory.GraphHQFT.SurgeryPresentation`: presentations of a closed `G`-graph.
* `Supplements.ClosedBraidDiagram`: diagrams of a presentation.
* `FurtherTheory.GraphHQFT.SurgeryPresentation.Drawing`: diagrams with tracks and labels.
* `FurtherTheory.GraphHQFT.SurgeryPresentation.Drawing.boxHom`: the colours of the coupons.
* `FurtherTheory.GraphHQFT.SurgeryPresentation.graphValue`: the value for given colours of the link.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X}

open scoped Manifold ContDiff in
/-- A **surgery presentation** of the closed `G`-graph `P`: a framed link and a graph in space, and
a map from the complement of the link in the 3-sphere that exhibits the manifold as surgery on the
link and carries the graph onto that of `P`.  Every upright `G`-graph in a closed connected manifold
has one (`FurtherTheory.GraphHQFT.exists_drawing`).  The link and the graph together, with a coupon
inserted in each component of the link, form the `G`-graph `Ω̄` in the 3-sphere.  The arc along a
component starts from the input of its coupon and ends at the output.  The base point of `Ω̄` is a
point `z` high above the link and the graph, and that of `P` can be moved there.  The homotopy class
of `Ω̄` is the restriction of that of `P`: it contains a map homotopic to that of `P` that sends all
points as high as `z` to `x`.

See more: turaev-virelizier-3-dimensional-homotopy p.27
See more: turaev-virelizier-3-dimensional-homotopy p.28
Convention: each component of the link has its coupon, whose track `γ(i)` is chosen with a drawing; the base point of `P` moves to `z`; link and graph lie below height `1` and `z` above, heights being third coordinates, the source's second; a framing is given by the linking number with a parallel curve. -/
structure SurgeryPresentation (P : GGraph X x) where
  /-- The number of components of the surgery link. -/
  components : ℕ
  /-- The surgery link. -/
  link : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) components
  /-- The framing of the link. -/
  tube : Knot.Tube link.toSphere
  /-- The surgery map. -/
  surgery : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → P.space.W
  isSurgeryMap : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) tube 0 1
    P.space.orientation.toOrientation surgery
  /-- The `G`-graph `Ω̄`. -/
  stabilised : GGraph X x
  /-- Its manifold is the 3-sphere. -/
  ofSphere : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡∂ (2 + 1)⟯ stabilised.space.W
  preserves_ofSphere : (Manifold.sphereOrientation 3).Preserves
    stabilised.space.orientation.toOrientation ofSphere
  /-- It lies in space, below the viewer. -/
  thick_low : ∀ e, ∀ q ∈ box, ∃ p : EuclideanSpace ℝ (Fin 3), p 2 < 1 ∧
    stabilised.graph.thick e q = ofSphere (Knot.stereoInv p)
  /-- Its arcs: those of `P` and one along each component of the link. -/
  arc : Fin P.graph.arcs ⊕ Fin components ≃ Fin stabilised.graph.arcs
  /-- Its coupons: those of `P` and one inserted in each component of the link. -/
  coupon : Fin P.graph.coupons ⊕ Fin components ≃ Fin stabilised.graph.coupons
  legs_eq : ∀ c top, stabilised.graph.legs (coupon (.inl c)) top =
    (P.graph.legs c top).map (Prod.map (arc ∘ .inl) id)
  legs_link : ∀ i top, stabilised.graph.legs (coupon (.inr i)) top = [(arc (.inr i), !top)]
  /-- The surgery map carries the strata of the graph onto those of `P`. -/
  thick_eq : ∀ e, ∀ q ∈ box, P.graph.thick e q =
    surgery (ofSphere.symm (stabilised.graph.thick (e.map (arc ∘ .inl) (coupon ∘ .inl)) q))
  /-- The arc and the coupon on a component of the link run along it, and a parallel curve along
  their framing links it as often as that of the tube. -/
  framing_eq : ∀ i, ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2, K 0 = link i ∧
    (∀ s, ∃ e, (e = .inl (arc (.inr i)) ∨ e = .inr (coupon (.inr i))) ∧ ∃ t ∈ Icc (0 : ℝ) 1,
      ∀ j : Fin 2, stabilised.graph.thick e (1 / 2, t, (j : ℕ)) =
        ofSphere (Knot.stereoInv (K j s))) ∧
    K.toSphere.sphereLinkingNumber 0 1 = (tube.corePair i).sphereLinkingNumber 0 1
  /-- The point `z` high above the link and the graph. -/
  viewpoint : EuclideanSpace ℝ (Fin 3)
  viewpoint_high : 1 ≤ viewpoint 2
  /-- It is the base point of `Ω̄`. -/
  point_eq : ∀ w ∈ stabilised.points, w = ofSphere (Knot.stereoInv viewpoint)
  /-- A map in the homotopy class of `P`. -/
  map : P.mapClass.Rep
  /-- The map seen from the viewer. -/
  viewed : C(↥P.graph.supportᶜ, X)
  /-- The homotopy to it. -/
  homotopy : map.1.1.Homotopy viewed
  viewed_high : ∀ p : EuclideanSpace ℝ (Fin 3), 1 ≤ p 2 →
    ∀ h, viewed ⟨surgery (Knot.stereoInv p), h⟩ = x
  /-- The base point of `P` can be moved to `z`: they are joined by a path off the graph whose
  image, continued by the homotopy, is trivial. -/
  exists_path : ∀ p : P.Point, ∃ h, ∃ β : Path p.1 ⟨surgery (Knot.stereoInv viewpoint), h⟩,
    ((β.map map.1.1.continuous).trans (homotopy.evalAt _)).Homotopic
      ((Path.refl x).cast (map.1.2 _ p.2) (viewed_high _ viewpoint_high h))
  /-- The homotopy class of `Ω̄` is the restriction. -/
  mapClass_eq : ∃ g : stabilised.mapClass.Rep, ∀ p h h',
    g.1.1 ⟨ofSphere p, h⟩ = viewed ⟨surgery p, h'⟩

/-- The turns of a graph: the arcs with both ends on bottom bases (`false`) or both on top bases. -/
def RibbonGraph.Turn {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) : Type :=
  {a : Fin Γ.arcs × Bool // ∀ e, ∃ c, (a.1, e) ∈ Γ.legs c a.2}
deriving DecidableEq

/-- The boxes of a diagram of `P` with `l` link components: the coupons of `P`, the turns of its
arcs and a coupon on each component of the link. -/
abbrev GGraph.Box (P : GGraph X x) (l : ℕ) : Type :=
  (Fin P.graph.coupons ⊕ P.graph.Turn) ⊕ Fin l

end FurtherTheory.GraphHQFT

namespace Supplements

open FurtherTheory.GraphHQFT
open FieldTheoryResults.SurgeryHQFT (box spacePoint drawnPoint drawnArc)
open RibbonGraphB (level)
open scoped unitInterval

section Page

variable {κ : Type*} [DecidableEq κ] (w : κ → ℕ) (page : List (Option κ)) (c : κ)

/-- What stands to the left of the box `c` on a page of boxes and of strands that pass. -/
def leftBoxes : List (Option κ) :=
  page.takeWhile (· ≠ some c)

/-- The number of slots to the left of the box `c` on a page, where each box `a` takes `w a`. -/
def slotsBefore : ℕ :=
  ((leftBoxes page c).map fun a => a.elim 1 w).sum

/-- The edge of the box `c` on a page: over its slots, or in the gap before the next slot if it has
none.  Such edges stand in their order in a gap. -/
def boxEdge (s : ℝ) : ℝ :=
  slotsBefore w page c + match w c with
    | 0 => ((leftBoxes page c).length + s / 2) / (4 * page.length) - 5 / 8
    | r + 1 => s * (r + 3 / 4) - 3 / 8

/-- The drawn box `c` on a page, from its lower edge over `w false c` slots to its upper edge over
`w true c` slots, with its blackboard thickening. -/
def drawnBox (n : ℕ) (w : Bool → κ → ℕ) (q : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  spacePoint n ((AffineMap.lineMap (boxEdge (w false) page c q.1) (boxEdge (w true) page c q.1)
    (Real.smoothTransition (3 * q.2.1 - 1)) : ℝ) - (q.2.2 / 8 : ℝ) * Complex.I)
      (Real.pi / 4 * (1 - 2 * q.2.1))

end Page

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- The number of slots of a box on its lower (`top = false`) or upper edge.  An arc that joins two
bottom bases turns below them, so both its strands are on the upper edge of its turn. -/
def boxWidth (P : GGraph X x) {l : ℕ} (top : Bool) : P.Box l → ℕ
  | .inl (.inl c) => (P.graph.legs c top).length
  | .inl (.inr a) => bif a.1.2 == top then 0 else 2
  | .inr _ => 1

/-- The end `e` of the arc `r` of `Ω̄` **stands in the slot** `i` on an edge of the page: it is on
the bottom (`top = false`) or the top base of a coupon, and `i` is its place among the slots that
the box of this coupon takes on its lower or upper edge. -/
def StandsIn {P : GGraph X x} (Q : SurgeryPresentation P)
    (boxes : List (Option (P.Box Q.components))) (r : Fin P.graph.arcs ⊕ Fin Q.components)
    (e top : Bool) (i : ℕ) : Prop :=
  ∃ c j, (Q.stabilised.graph.legs (Q.coupon c) top)[j]? = some (Q.arc r, e) ∧
    i = slotsBefore (boxWidth P top) boxes (c.map .inl id) + j

/-- A **diagram** of the graph `Ω̄` of a surgery presentation, which consists of the link and the
graph, as the closure of a braid word on `slots` strands that passes one page.  On the page stand
the coupons, side by side, and arcs turn that join two bottom or two top bases.  Elsewhere the arcs
follow the strands, from the slots in which they leave their coupons to those in which they arrive.
The framing is that of the plane.  Every upright `G`-graph in a closed connected manifold has a
surgery presentation with such a diagram (`Supplements.GraphHQFT.exists_closedBraidDiagram`).  It
is in general position: two points lie over each other only at the crossings, where no third one
lies and no coupon (`Supplements.GraphHQFT.generalPosition`).  The value of the presentation does
not depend on the diagram (`Supplements.GraphHQFT.value_eq`).

See more: cmrss-reshetikhin-turaev-tqfts p.26
Convention: the position, into which link and graph can always be moved, is that of a closed braid with all coupons on one page, seen along the third coordinate; the letters of the word are the crossings, `true` for positive ones. -/
structure ClosedBraidDiagram {P : GGraph X x} (Q : SurgeryPresentation P) where
  /-- The number of strands of the braid, in their slots. -/
  slots : ℕ
  /-- The braid word. -/
  word : List (Fin (slots - 1) × Bool)
  /-- The page, from left to right: boxes, and `none` for every strand that passes. -/
  boxes : List (Option (P.Box Q.components))
  existsUnique_boxes : ∀ c, ∃! i : ℕ, boxes[i]? = some (some c)
  /-- Both edges of the page take all slots. -/
  sum_width : ∀ top, (boxes.map fun a => a.elim 1 (boxWidth P top)).sum = slots
  /-- The coupons are drawn as boxes. -/
  coupon_eq : ∀ c, ∀ q ∈ box, Q.stabilised.graph.coupon (Q.coupon c) q =
    Q.ofSphere (Knot.stereoInv (drawnBox boxes (c.map .inl id) slots (boxWidth P) q))
  /-- Both ends of every arc stand in slots of coupons. -/
  exists_standsIn : ∀ r e, ∃ (top : Bool) (i : Fin slots), StandsIn Q boxes r e top i
  /-- An arc from a bottom base to a top base, like those of the link, follows one strand from the
  slot `i` of its start, `t` times around the axis, to the slot `j` of its end. -/
  arc_eq : ∀ r (i j : Fin slots), StandsIn Q boxes r true false i → StandsIn Q boxes r false true j →
    ∃ t : ℕ, (Braid.strandPerm word ^ t) i = j ∧ ∀ q ∈ box,
      Q.stabilised.graph.arc (Q.arc r) q = Q.ofSphere (Knot.stereoInv (drawnArc word i t q))
  /-- An arc from a top base to a bottom base follows one strand backwards: the strand leads from
  the slot `i` of the end of the arc, `t` times around the axis, to the slot `j` of its start. -/
  arc_eq_up : ∀ r (i j : Fin slots), StandsIn Q boxes r false false i →
    StandsIn Q boxes r true true j → ∃ t : ℕ, (Braid.strandPerm word ^ t) i = j ∧ ∀ q ∈ box,
      Q.stabilised.graph.arc (Q.arc r) (1 - q.1, 1 - q.2.1, q.2.2) =
        Q.ofSphere (Knot.stereoInv (drawnArc word i t q))
  /-- Any other arc follows the strand of the slot of its start to the box of its turn, lies flat in
  it, leaves it over the same edge and follows the strand of the slot of its end. -/
  turn_eq : ∀ (a : P.graph.Turn) (i : Bool → Fin slots),
    (∀ e, StandsIn Q boxes (.inl a.1.1) e a.1.2 (i e)) → ∃ τ : Bool → I, τ false < τ true ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∃ p : ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ z ∈ Icc (-1 : ℝ) 1, Q.stabilised.graph.arc (Q.arc (.inl a.1.1)) (1 / 2, t, z) =
        Q.ofSphere (Knot.stereoInv (p z))) ∧
      (∀ e, t ∈ uIcc (level e) (τ e) → ∃ θ, p = fun z =>
        spacePoint slots (drawnPoint word (i e) θ - (z / 8 : ℝ) * Complex.I) θ) ∧
      (t ∈ Icc (τ false : ℝ) (τ true) → ∃ s ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1,
        (∀ e, t = τ e → u = level !a.1.2) ∧
        p = fun z => drawnBox boxes (.inl (.inr a)) slots (boxWidth P) (s, u, z))
  /-- All strands belong to the graph. -/
  strand_mem : ∀ i : Fin slots,
    Q.ofSphere (Knot.stereoInv (spacePoint slots i (Real.pi / 2))) ∈ Q.stabilised.graph.support
  /-- A component of the link runs once along its strands, from the slot of its coupon. -/
  link_eq : ∀ c (i : Fin slots), (i : ℕ) = slotsBefore (boxWidth P false) boxes (.inr c) → ∀ s : ℝ,
    Q.link c s = spacePoint slots
      (drawnPoint word i (Function.minimalPeriod (Braid.strandPerm word) i * s))
      (Function.minimalPeriod (Braid.strandPerm word) i * s)

end Supplements

namespace FurtherTheory.GraphHQFT

open Supplements
open FieldTheoryResults.SurgeryHQFT (spacePoint LiesAlong)

variable {X : Type v'} [TopologicalSpace X] {x : X}

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

namespace GGraph

/-- A system of tracks of a `G`-graph: one track of every arc and one of every coupon. -/
abbrev TrackSystem (P : GGraph X x) : Type :=
  ∀ e : P.graph.Stratum, (p : P.Point) × P.Track p e

/-- The labels of the slots of a box on its lower (`top = false`) or upper edge, from left to right.
A label `(g, r, ε)` stands for a strand of the arc `r`, run downwards if `ε` is `true`.  The element
`g` is that of the detour between the chosen track of `r` and the track straight down to the strand:
at a coupon this is the track of the coupon, prolonged to the arc, and at a turn `g` is given by
`turn`, with the sign of the left strand. -/
def labels {P : GGraph X x} (t : P.TrackSystem) (turn : P.graph.Turn → G × Bool) {l : ℕ}
    (top : Bool) : P.Box l → List (G × (Fin P.graph.arcs ⊕ Fin l) × Bool)
  | .inl (.inl c) => List.ofFn fun i : Fin (P.graph.legs c top).length =>
    (elem φ ((leg (t (.inr c)).2 top i).trans (t (.inl ((P.graph.legs c top).get i).1)).2.symm),
      .inl ((P.graph.legs c top).get i).1, ((P.graph.legs c top).get i).2 != top)
  | .inl (.inr a) => bif a.1.2 == top then [] else
    [((turn a).1, .inl a.1.1, (turn a).2), ((turn a).1, .inl a.1.1, !(turn a).2)]
  | .inr i => [(1, .inr i, true)]

end GGraph

/-- The degrees of strands run downwards (`true`) or upwards. -/
def signedDegree {ι : Type*} (d : ι → G) (a : ι × Bool) : G :=
  bif a.2 then d a.1 else (d a.1)⁻¹

namespace SurgeryPresentation

section Drawing

variable {P : GGraph X x} (Q : SurgeryPresentation P)

/-- A choice of a track of the coupon on each component of the link. -/
abbrev LinkTracks : Type :=
  ∀ i, (p : Q.stabilised.Point) × Q.stabilised.Track p (.inr (Q.coupon (.inr i)))

/-- The degree `μ_i` of a component of the link: that of the arc along it, for the track `γ i` of
its coupon. -/
def linkDegree (γ : Q.LinkTracks) (i : Fin Q.components) : G :=
  GGraph.degree φ (GGraph.leg (γ i).2 false ⟨0, by rw [Q.legs_link]; exact Nat.one_pos⟩)

/-- The degrees of the strands of a drawing: those of the arcs of `P`, along the tracks `t`, and of
the components of the link, for the tracks `γ`. -/
def degree (t : P.TrackSystem) (γ : Q.LinkTracks) : Fin P.graph.arcs ⊕ Fin Q.components → G :=
  Sum.elim (fun r => GGraph.degree φ (t (.inl r)).2) (Q.linkDegree φ γ)

/-- A **labelled diagram** of the graph `Ω̄`: a diagram of it, a system of tracks of its arcs and
coupons, and the labels of the strands, from which their colours are read off.  The labels are
determined by the diagram and the tracks: `Supplements.GraphHQFT.drawing_ext`.  The plane of the
diagram is a skeleton of the 3-sphere, and the base point `z` high above is the centre of the ball
on this side.  Seen from there, the tracks of the coupons run straight down to them.  The straight
track to a strand of the arc `r` is the chosen one after a detour of element `g`, so the strand has
the label `(g, r, ε)`, where `ε` is `true` if it runs down, and its meridian has the degree
`g μ g⁻¹`, where `μ` is that of the arc.  The label of a strand changes where it passes under
another one.  The diagram is seen from the back, the side of the blackboard framing.

See more: turaev-virelizier-3-dimensional-homotopy p.36
See more: turaev-virelizier-3-dimensional-homotopy p.27
Convention: the diagram `d` of p.36 is a `ClosedBraidDiagram`, with the plane as skeleton; with the tracks it determines the labels, `g` being `α_e`; the tracks of the coupons are those straight down from `z`; seen from the back: rows reversed, as products are, and meridians clockwise. In full: the tracks are picked for a diagram of `Ω̄`, and those of the coupons straight down from `z` above it; diagram and tracks determine the labels, where `g` is the element `α_e` of p.36 (the skeleton is the plane in the 3-sphere, `z` the centre of the ball above it), and their change where a strand passes under another one; seen from the back, the side of the blackboard framing: rows reversed, as products are, and meridians clockwise. -/
structure Drawing extends ClosedBraidDiagram Q where
  /-- The tracks of the arcs and coupons of `P`. -/
  tracks : P.TrackSystem
  /-- The tracks `γ(i)` of the coupons on the components of the link. -/
  linkTrack : Q.LinkTracks
  /-- The element and the sign of the left strand at a turn. -/
  turn : P.graph.Turn → G × Bool
  /-- The label of a slot. -/
  label : Fin slots → G × (Fin P.graph.arcs ⊕ Fin Q.components) × Bool
  /-- The page, from left to right: boxes, and labels of strands that pass. -/
  page : List (P.Box Q.components ⊕ (G × (Fin P.graph.arcs ⊕ Fin Q.components) × Bool))
  page_eq : page.map Sum.getLeft? = boxes
  row_eq : pageLabels (GGraph.labels φ tracks turn false) page = List.ofFn label
  /-- The word leads from the upper edge of the page back to the lower one. -/
  wordRow_eq : wordRow (signedDegree (Q.degree φ tracks linkTrack)) word
    (pageLabels (GGraph.labels φ tracks turn true) page) = List.ofFn label
  meridian : ∀ i : Fin slots, ∃ p : Path x x,
    LiesAlong Q.viewed (fun s => Q.surgery (Knot.stereoInv
      (spacePoint slots (slotLoop i s) (Real.pi / 2)))) p ∧
    φ (FundamentalGroup.Concat.mk p) =
      strandDegree (signedDegree (Q.degree φ tracks linkTrack)) (label i)
  track_eq : ∀ c, ∃ p : Path x (Q.viewed (P.graph.copy (.inr c))),
    LiesAlong Q.viewed (fun s => Q.surgery (Knot.stereoInv
      (drawnBox boxes (.inl (.inl c)) slots (boxWidth P) (1 / 2, 1 / 2, 8 - 7 * s)))) p ∧
    ((tracks (.inr c)).2.map Q.map.1.1).cast (Q.map.1.2 _ (tracks (.inr c)).1.2).symm rfl =
      .mk (p.trans (Q.homotopy.evalAt _).symm)
  /-- The track `γ(i)` of a coupon on the link runs high above and then straight down. -/
  linkTrack_eq : ∀ i, ∃ γ : Path (linkTrack i).1.1 _, (linkTrack i).2 = .mk γ ∧
    ∀ s, ∃ p : EuclideanSpace ℝ (Fin 3), γ s = Q.ofSphere (Knot.stereoInv p) ∧
      (1 ≤ p 2 ∨ ∃ z ∈ Icc (1 : ℝ) 8,
        p = drawnBox boxes (.inr i) slots (boxWidth P) (1 / 2, 1 / 2, z))

end Drawing

variable {φ} {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {S : BraidedGCrossed k G C} {P : ColouredXGraph S φ}
  {Q : SurgeryPresentation P.toXGraph} (D : Q.Drawing φ) (V : Fin Q.components → C)

namespace Drawing

/-- The colours in a drawing: those of the arcs along their tracks and `V` on the link, and their
duals for strands run upwards. -/
def colour (a : (Fin P.graph.arcs ⊕ Fin Q.components) × Bool) : C :=
  signed a.2 (Sum.elim (fun r => P.colouring.colour (D.tracks (.inl r)).2) V a.1)

/-- The object of the labels on an edge of a box. -/
abbrev edge (top : Bool) (c : P.Box Q.components) : C :=
  rowObj S (D.colour V) (GGraph.labels φ D.tracks D.turn top c)

/-- The product of the colours of the arcs on a base of a coupon, along the track of the coupon, is
that of the labels on this base. -/
def baseIso (top : Bool) (c : Fin P.graph.coupons) :
    P.colouring.base (D.tracks (.inr c)).2 top ≅ D.edge V top (.inl (.inl c)) :=
  rowIso S (D.colour V) rfl fun i => signedIso (S.action.F _) (P.colouring.iso _ _ _ (by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]; rfl) _ rfl) rfl

variable [PivotalCategoryB C]

include V in
/-- The colours in a drawing have the degrees of their strands. -/
theorem colour_mem (hS : S.IsGRibbon)
    (hV : ∀ i, S.grading.component (Q.linkDegree φ D.linkTrack i) (V i)) :
    ∀ a, S.grading.component (signedDegree (Q.degree φ D.tracks D.linkTrack) a) (D.colour V a) := by
  have h : ∀ a, S.grading.component (Q.degree φ D.tracks D.linkTrack a)
      (Sum.elim (fun r => P.colouring.colour (D.tracks (.inl r)).2) V a) :=
    Sum.rec (fun r => P.colouring.colour_mem (D.tracks (.inl r)).2) hV
  rintro ⟨a, _ | _⟩
  exacts [hS.dual_mem _ _ (h a), h a]

/-- An object and its dual are in duality in both orders. -/
@[instance_reducible]
def signedPairing (X : C) : ∀ {ε ε' : Bool}, (!ε) = ε' → ExactPairing (signed ε X) (signed ε' X)
  | true, false, _ => inferInstanceAs (ExactPairing X (Xᘁ : C))
  | false, true, _ => PivotalCategoryB.leftDualPairing X

/-- The coevaluation of an object and its dual, in both orders, moved by a functor. -/
def lowerTurn (F : C ⥤ C) [F.Monoidal] (X : C) (ε : Bool) :
    𝟙_ C ⟶ F.obj (signed ε X) ⊗ F.obj (signed (!ε) X) ⊗ 𝟙_ C :=
  Functor.LaxMonoidal.ε F ≫ F.map (signedPairing X rfl).coevaluation' ≫
    Functor.OplaxMonoidal.δ F _ _ ≫ _ ◁ (ρ_ _).inv

/-- The evaluation of an object and its dual, in both orders, moved by a functor. -/
def upperTurn (F : C ⥤ C) [F.Monoidal] (X : C) (ε : Bool) :
    F.obj (signed ε X) ⊗ F.obj (signed (!ε) X) ⊗ 𝟙_ C ⟶ 𝟙_ C :=
  _ ◁ (ρ_ _).hom ≫ Functor.LaxMonoidal.μ F _ _ ≫
    F.map (signedPairing X (Bool.not_not ε)).evaluation' ≫ Functor.OplaxMonoidal.η F

/-- The **colour of a coupon** in a drawing of the coloured graph `Ω̄^λ`, where the objects `V i`
are the colours `λ(i)` of the link: a morphism from the row of the strands below the coupon to that
of the strands above it.  A coupon of `P` has its colour along its track, and the coupon on a
component of the link has the identity.  A turn of an arc counts as a coupon, with the coevaluation
or the evaluation of the colour of the arc.  With these colours of the coupons the functor of
coloured `G`-graphs has the value of `Ω̄^λ` at the closed braid of the drawing
(`Supplements.endScalar_numbered`); if the graph has no turns, the coupons of `P` keep their own
colours (`FurtherTheory.GraphHQFT.SurgeryPresentation.Drawing.boxHom_heq`).

See more: turaev-virelizier-3-dimensional-homotopy p.27
See more: turaev-virelizier-3-dimensional-homotopy p.37
Convention: a row is the product of the colours of its strands along the chosen tracks of the arcs, moved by the detours from these to the tracks that run straight down, see `GGraph.labels`; turns are coupons only in a drawing; colours are taken without the functor `φ_1`, which is isomorphic to the identity. -/
def boxHom : ∀ c : P.Box Q.components, D.edge V false c ⟶ D.edge V true c
  | .inl (.inl c) => (D.baseIso V false c).inv ≫ P.colouring.hom (D.tracks (.inr c)).2 ≫
      (D.baseIso V true c).hom
  | .inl (.inr ⟨(_, false), _⟩) => lowerTurn (S.action.F _) _ _
  | .inl (.inr ⟨(_, true), _⟩) => upperTurn (S.action.F _) _ _
  | .inr _ => 𝟙 _

end Drawing

variable (Q) in
/-- The **value of the coloured graph** `Ω̄^λ` in space under the functor of coloured `G`-graphs,
where the objects `V i` in the degrees of the components of the link are the colours `λ(i)`.  It is
the value of that functor, `graphFunctor`, at the closed braid of the drawing
(`Supplements.endScalar_numbered`), and does not depend on the drawing
(`Supplements.GraphHQFT.graphValue_eq`).  Isomorphic colours of the link give the same value
(`FurtherTheory.GraphHQFT.SurgeryPresentation.Drawing.graphValue_of_iso`), so it is also the value
for the colours `φ_1(λ(i))`.

The objects `V i` and the colouring of `P` colour the graph `Ω̄`: the arcs and coupons of `P` have
their colours along the chosen tracks, the arc on a component of the link has the colour `V i`, and
the coupon on it is the identity.  The value is the trace of the drawing, an endomorphism of the
unit object.

See more: turaev-virelizier-3-dimensional-homotopy p.27
See more: turaev-virelizier-3-dimensional-homotopy p.28
Convention: read off a drawing of `Ω̄`; colours along the chosen tracks without the functor `φ_1`, which is isomorphic to the identity. -/
def graphValue [PivotalCategoryB C] (hS : S.IsGRibbon)
    (hV : ∀ i, S.grading.component (Q.linkDegree φ D.linkTrack i) (V i)) : 𝟙_ C ⟶ 𝟙_ C :=
  PivotalCategoryB.leftTrace (couponBraidHom (D.colour_mem V hS hV) (D.boxHom V) D.word D.page
    D.label D.row_eq D.wordRow_eq)

end SurgeryPresentation

end FurtherTheory.GraphHQFT

end
