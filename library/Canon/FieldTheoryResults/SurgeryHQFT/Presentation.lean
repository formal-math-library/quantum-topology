/-
Surgery presentations of closed manifolds with coloured G-graphs and their value.
-/
import Canon.FieldTheoryResults.SurgeryHQFT.CouponBraid
import Canon.FieldTheoryResults.SurgeryHQFT.Filling

/-!
# Surgery presentations of coloured graphs

A closed manifold with a coloured graph is presented by a framed link and a graph in space, drawn
together as the closure of a braid in which some runs of slots carry coupons on one page.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.SurgeryPresentation`: presentations of a closed filling.
* `FieldTheoryResults.SurgeryHQFT.SurgeryPresentation.value`: the scalar that the surgery formula gives.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-- The point of space over the point `p` of a page at the angle `θ`. -/
def spacePoint (n : ℕ) (p : ℂ) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Braid.ClosedBraid.cyl (Braid.ClosedBraid.pagePos n p) θ

/-- The point of the page where the strand from the slot `k` is at the angle `θ`.  The word is
run through in the middle half of every turn, so near the angle `0` the strands stand still. -/
def drawnPoint {n : ℕ} (w : List (Fin (n - 1) × Bool)) (k : Fin n) (θ : ℝ) : ℂ :=
  Braid.strand w ((Braid.strandPerm w ^ ⌊θ / (2 * Real.pi)⌋) k)
    (w.length * (2 * Int.fract (θ / (2 * Real.pi)) - 1 / 2))

/-- The drawn coupon of size `r` with first slot `p`, about the angle `0`. -/
def drawnCoupon (n p r : ℕ) (q : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  spacePoint n (((p : ℝ) - 3 / 8 + q.1 * ((r : ℝ) - 1 / 4) : ℝ) - (q.2.2 / 8 : ℝ) * Complex.I)
    (Real.pi / 4 * (1 - 2 * q.2.1))

/-- The angle of a drawn arc that makes `r` turns, a fraction `s` of the way along it. -/
def drawnAngle (r : ℕ) (s : ℝ) : ℝ :=
  Real.pi / 4 + 3 * Real.pi / 2 * s +
    2 * Real.pi * ((r : ℝ) - 1) * Real.smoothTransition (3 * s - 1)

/-- The drawn arc of `r` turns from the slot `k`, with its blackboard thickening. -/
def drawnArc {n : ℕ} (w : List (Fin (n - 1) × Bool)) (k : Fin n) (r : ℕ) (q : ℝ × ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  spacePoint n (drawnPoint w k (drawnAngle r (1 - q.2.1)) + (((q.1 - 1 / 2) / 4 : ℝ) : ℂ) -
    (q.2.2 / 8 : ℝ) * Complex.I) (drawnAngle r (1 - q.2.1))

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace Filling

variable (P : Filling S φ) {l : ℕ}

/-- The labels of the inputs of a coupon in a drawing with `l` link components. -/
def drawnInputs (c : Fin P.graph.coupons) : List (G × (P.graph.Arc ⊕ Fin l)) :=
  (P.colouring.inputs c).map (Prod.map id Sum.inl)

/-- The labels of the outputs of a coupon in a drawing with `l` link components. -/
def drawnOutputs (c : Fin P.graph.coupons) : List (G × (P.graph.Arc ⊕ Fin l)) :=
  (P.colouring.outputs c).map (Prod.map id Sum.inl)

/-- The first slot of the coupon `c` along the segments of the page of the coupons. -/
def firstSlot {α : Type*} : List (Fin P.graph.coupons ⊕ α) → Fin P.graph.coupons → ℕ
  | [], _ => 0
  | .inl c' :: r, c => if c' = c then 0 else P.graph.size c' + firstSlot r c
  | .inr _ :: r, c => 1 + firstSlot r c

end Filling

/-- A **surgery presentation** of the closed filling `P`: a framed link and a coloured graph in
space, drawn as the closure of a braid word on `slots` strands with the coupons side by side on
one page, with a map from the complement in the 3-sphere that exhibits the manifold as surgery on
the link and carries the drawn graph, thickened, onto that of `P`.  A map homotopic to that of `P`
sends the space high above the page to `x`; along it the meridian of each slot has the degree
that the labels of the row give, and `shift c` is the element that joins the viewer to the track
of the coupon `c`.

See more: turaev-virelizier-3-dimensional-homotopy p.27
See more: turaev-virelizier-3-dimensional-homotopy p.28
Convention: only drawings of link and graph as one closed braid with coupons on one page, arcs passing it any number of times; blackboard framing; the viewer is on the side of the framing, so pictures are the source's seen from the back, which reverses rows as the products are (see `RibbonGraph`); meridians clockwise in the picture, as for `DefectTQFT.IsXBraidSurgery`. -/
structure SurgeryPresentation (P : Filling S φ) where
  /-- The number of slots. -/
  slots : ℕ
  /-- The number of components of the surgery link. -/
  components : ℕ
  /-- The braid word. -/
  word : List (Fin (slots - 1) × Bool)
  /-- The page of the coupons, from left to right: coupons and strands that pass it. -/
  segments : List (Fin P.graph.coupons ⊕ (G × (P.graph.Arc ⊕ Fin components)))
  segments_perm : (segments.filterMap Sum.getLeft?).Perm (List.finRange P.graph.coupons)
  /-- The element by which the labels at a coupon are moved. -/
  shift : Fin P.graph.coupons → G
  /-- The degree of a component of the link. -/
  linkDegree : Fin components → G
  length_eq : (layerTop P.drawnInputs shift segments).length = slots
  row_eq : wordRow (Sum.elim P.colouring.degree linkDegree) word
    (layerBottom P.drawnOutputs shift segments) = layerTop P.drawnInputs shift segments
  /-- The slot at which an arc starts. -/
  slot : P.graph.Arc → Fin slots
  slot_eq : ∀ a, (slot a : ℕ) = P.firstSlot segments a.1 + a.2
  /-- The number of turns of an arc. -/
  turns : P.graph.Arc → ℕ
  turns_pos : ∀ a, 0 < turns a
  turns_end : ∀ a, (Braid.strandPerm word ^ turns a) (slot a) = slot (P.graph.perm a)
  turns_between : ∀ a i, 0 < i → i < turns a →
    ∀ a', (Braid.strandPerm word ^ i) (slot a) ≠ slot a'
  /-- A slot on each component of the link. -/
  componentSlot : Fin components → Fin slots
  componentSlot_label : ∀ c, ∃ t,
    (layerTop P.drawnInputs shift segments)[(componentSlot c : ℕ)]? = some (t, Sum.inr c)
  componentSlot_unique : ∀ c c',
    (Braid.strandPerm word).SameCycle (componentSlot c) (componentSlot c') → c = c'
  cover : ∀ i : Fin slots, (∃ a j, j < turns a ∧ (Braid.strandPerm word ^ j) (slot a) = i) ∨
    ∃ c, (Braid.strandPerm word).SameCycle (componentSlot c) i
  /-- The surgery link. -/
  link : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) components
  link_eq : ∀ c (s : ℝ), link c s =
    spacePoint slots
      (drawnPoint word (componentSlot c)
        (Function.minimalPeriod (Braid.strandPerm word) (componentSlot c) * s))
      (Function.minimalPeriod (Braid.strandPerm word) (componentSlot c) * s)
  /-- The framing of the link. -/
  tube : Knot.Tube link.toSphere
  framing_eq : ∀ c, (tube.corePair c).sphereLinkingNumber 0 1 =
    ReshetikhinTuraev.linkingMatrix word
      (ReshetikhinTuraev.Component.mk word (componentSlot c))
      (ReshetikhinTuraev.Component.mk word (componentSlot c))
  /-- The surgery map. -/
  surgery : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → P.bare.W
  isSurgeryMap : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) tube 0 1
    P.bare.orientation.toOrientation surgery
  coupon_eq : ∀ c, ∀ q ∈ box, P.graph.coupon c q =
    surgery (Knot.stereoInv (drawnCoupon slots (P.firstSlot segments c) (P.graph.size c) q))
  arc_eq : ∀ a, ∀ q ∈ box,
    P.graph.arc a q = surgery (Knot.stereoInv (drawnArc word (slot a) (turns a) q))
  /-- The map seen from the viewer. -/
  viewed : C(↥P.graph.supportᶜ, X)
  /-- The homotopy to it. -/
  homotopy : P.map.Homotopy viewed
  viewed_high : ∀ p : EuclideanSpace ℝ (Fin 3), 1 ≤ p 2 →
    ∀ h, viewed ⟨surgery (Knot.stereoInv p), h⟩ = x
  meridian : ∀ i : Fin slots, ∃ (p : Path x x) (a : G × (P.graph.Arc ⊕ Fin components)),
    (layerTop P.drawnInputs shift segments)[(i : ℕ)]? = some a ∧
    LiesAlong viewed (fun s => surgery (Knot.stereoInv
      (spacePoint slots (slotLoop i s) (Real.pi / 2)))) p ∧
    φ (FundamentalGroup.Concat.mk p) = strandDegree (Sum.elim P.colouring.degree linkDegree) a
  shift_eq : ∀ c, ∃ p : Path x (viewed (P.graph.couponBase c)),
    LiesAlong viewed (fun s => surgery (Knot.stereoInv (spacePoint slots
      (((P.firstSlot segments c : ℝ) - 3 / 8 + ((P.graph.size c : ℝ) - 1 / 4) / 2 : ℝ) -
        (1 - 7 / 8 * s : ℝ) * Complex.I) 0))) p ∧
    φ (FundamentalGroup.Concat.mk ((p.trans (homotopy.evalAt (P.graph.couponBase c)).symm).trans
      (P.colouring.couponTrack c).symm)) = shift c

namespace SurgeryPresentation

variable {P : Filling S φ} (Q : SurgeryPresentation P) [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The colours in a drawing: those of the arcs, and simple objects on the link. -/
def drawnColour (N : G → ℕ) (R : ∀ a, Fin (N a) → C) (l : ∀ c, Fin (N (Q.linkDegree c))) :
    P.graph.Arc ⊕ Fin Q.components → C :=
  Sum.elim P.colouring.colour fun c => R _ (l c)

/-- The morphism of a coupon in a drawing. -/
def drawnHom (N : G → ℕ) (R : ∀ a, Fin (N a) → C) (l : ∀ c, Fin (N (Q.linkDegree c)))
    (c : Fin P.graph.coupons) :
    rowObj S (Q.drawnColour N R l) (P.drawnInputs c) ⟶
      rowObj S (Q.drawnColour N R l) (P.drawnOutputs c) :=
  eqToHom (rowObj_map S (Q.drawnColour N R l) Sum.inl (P.colouring.inputs c)) ≫ P.colouring.hom c ≫
    eqToHom (rowObj_map S (Q.drawnColour N R l) Sum.inl (P.colouring.outputs c)).symm

/-- The value `Δ^(-m-1) ∑_λ (∏ dim λ(c)) F(Ω_λ)` of a presentation with `m` link components, over
the colourings of the components by the representatives `R` of their degrees.

See more: turaev-virelizier-3-dimensional-homotopy p.28
Convention: the anomaly free formula; `D` stands for the canonical rank `Δ`. -/
def value (D : k) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
    (hR : ∀ a i, S.grading.component a (R a i)) : k :=
  D ^ (-(Q.components : ℤ) - 1) * ∑ l : ∀ c, Fin (N (Q.linkDegree c)),
    (∏ c, PivotalCategoryB.scalarDim k (R _ (l c))) *
      couponBraidTrace S (Q.drawnColour N R l) P.drawnInputs P.drawnOutputs Q.shift
        (Q.drawnHom N R l) (Sum.elim P.colouring.degree Q.linkDegree)
        (fun a => match a with
          | .inl a => P.colouring.colour_mem a
          | .inr c => hR _ (l c))
        Q.word Q.segments Q.row_eq

end SurgeryPresentation

end FieldTheoryResults.SurgeryHQFT

end
