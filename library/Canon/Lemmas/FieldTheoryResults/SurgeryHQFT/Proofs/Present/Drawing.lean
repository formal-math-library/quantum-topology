/-
Braided drawings of the link and graph of a closed filling.
-/
import Canon.Manifold.Orientation.Euclidean
import Canon.FieldTheoryResults.SurgeryHQFT.Presentation

/-!
# Drawings of graphs of closed fillings

A surgery presentation of a closed filling is found in steps.  The thickened graph is lifted to
space along a surgery map (`GraphLift`), the coupons are made straight side by side in a thin
slab about a rectangle of the first page (`GraphLift.IsStraight`), link and graph are drawn as a
closed braid (`GraphBraid`), first with arcs drawn up to their thickening and parameter
(`GraphBraid.IsLoose`), then exactly (`GraphBraid.IsExact`).

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.GraphLift`: the graph in space, off a surgery link.
* `FieldTheoryResults.SurgeryHQFT.GraphBraid`: link and graph as a closed braid with all coupons side by
  side in consecutive slots.
-/

open Set Filter CategoryTheory TensorCat DefectTQFT HQFT
open scoped Manifold ContDiff Topology

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-- An orientation preserving smooth embedding of a neighbourhood of the box into space. -/
def IsSpaceBox (e : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ U : Set (ℝ × ℝ × ℝ), IsOpen U ∧ box ⊆ U ∧ ContDiffOn ℝ ∞ e U ∧ InjOn e U ∧
    ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
      RibbonGraphB.spaceOrientation).PreservesAt (Manifold.Orientation.euclidean 3) e p

/-- The slab of half width `d` about the rectangle of `g` unit squares of the first page. -/
def pageSlab (g : ℕ) (d : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ∈ Icc (1 - d) ((g : ℝ) + 1 + d) ∧ |x 1| ≤ d ∧ |x 2| ≤ 1 / 2 + d}

/-- The straight coupon of half length `b` over the places `p, …, p + r - 1` of `g` places. -/
def straightCoupon (g p r : ℕ) (b : ℝ) (q : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(g : ℝ) + 1 / 2 - ((p : ℝ) - 3 / 8 + q.1 * ((r : ℝ) - 1 / 4)), b * (1 - 2 * q.2.1),
    q.2.2 / 8]

/-- A component of a drawn link, through the slot `k` at the angle `0`. -/
def drawnLoop {n : ℕ} (w : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  spacePoint n (drawnPoint w k (Function.minimalPeriod (Braid.strandPerm w) k * t))
    (Function.minimalPeriod (Braid.strandPerm w) k * t)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace Filling

variable (P : Filling S φ)

/-- The number of inputs of all coupons. -/
def ports : ℕ :=
  ∑ c, P.graph.size c

/-- The place of the first input of a coupon among those of all coupons. -/
def portStart (c : Fin P.graph.coupons) : ℕ :=
  P.firstSlot ((List.finRange P.graph.coupons).map (Sum.inl (β := PUnit.{1}))) c

end Filling

/-- The thickened graph of a filling lifted to space along a surgery map. -/
structure GraphLift (P : Filling S φ) where
  /-- The number of components of the surgery link. -/
  components : ℕ
  /-- The surgery link. -/
  link : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) components
  /-- Its tube. -/
  tube : Knot.Tube link.toSphere
  /-- The surgery map. -/
  surgery : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → P.bare.W
  isSurgeryMap : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) tube 0 1
    P.bare.orientation.toOrientation surgery
  /-- The lifted coupon. -/
  coupon : Fin P.graph.coupons → ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The lifted arc. -/
  arc : P.graph.Arc → ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)
  isSpaceBox_coupon : ∀ c, IsSpaceBox (coupon c)
  isSpaceBox_arc : ∀ a, IsSpaceBox (arc a)
  coupon_eq : ∀ c, ∀ᶠ q in 𝓝ˢ box, (∀ i t, link i t ≠ coupon c q) ∧
    P.graph.coupon c q = surgery (Knot.stereoInv (coupon c q))
  arc_eq : ∀ a, ∀ᶠ q in 𝓝ˢ box, (∀ i t, link i t ≠ arc a q) ∧
    P.graph.arc a q = surgery (Knot.stereoInv (arc a q))

/-- The coupons are straight side by side; link and arcs meet a slab about them only where the
arcs continue the coupons. -/
def GraphLift.IsStraight {P : Filling S φ} (Q : GraphLift P) (d b η : ℝ) : Prop :=
  0 < b ∧ b < d ∧ 0 < η ∧
    (∀ c, ∀ᶠ q in 𝓝ˢ box,
      Q.coupon c q = straightCoupon P.ports (P.portStart c) (P.graph.size c) b q) ∧
    (∀ a : P.graph.Arc, ∀ t : ℝ, |t| < η →
      Q.arc a (1 / 2, t, 0) = straightCoupon P.ports (P.portStart (P.graph.perm a).1)
        (P.graph.size (P.graph.perm a).1) b
        (portPlace (P.graph.size (P.graph.perm a).1) (P.graph.perm a).2 (1 / 2), 1 + 3 * t, 0) ∧
      Q.arc a (1 / 2, 1 + t, 0) = straightCoupon P.ports (P.portStart a.1) (P.graph.size a.1) b
        (portPlace (P.graph.size a.1) a.2 (1 / 2), 3 * t, 0)) ∧
    (∀ i t, Q.link i t ∉ pageSlab P.ports d) ∧
    ∀ a : P.graph.Arc, ∀ t ∈ Icc (0 : ℝ) 1, Q.arc a (1 / 2, t, 0) ∈ pageSlab P.ports d →
      t < η ∨ 1 - η < t

/-- Link and graph of a filling as a closed braid with the coupons side by side in the slots
`first, …, first + ports - 1`; only the middle lines of the arcs are prescribed. -/
structure GraphBraid (P : Filling S φ) where
  /-- The number of slots. -/
  slots : ℕ
  /-- The number of components of the surgery link. -/
  components : ℕ
  /-- The braid word. -/
  word : List (Fin (slots - 1) × Bool)
  /-- The first slot of the coupons. -/
  first : ℕ
  first_add_ports : first + P.ports ≤ slots
  /-- The slot at which an arc starts. -/
  slot : P.graph.Arc → Fin slots
  slot_eq : ∀ a, (slot a : ℕ) = first + P.portStart a.1 + a.2
  /-- The number of turns of an arc. -/
  turns : P.graph.Arc → ℕ
  turns_pos : ∀ a, 0 < turns a
  turns_end : ∀ a, (Braid.strandPerm word ^ turns a) (slot a) = slot (P.graph.perm a)
  turns_between : ∀ a i, 0 < i → i < turns a →
    ∀ a', (Braid.strandPerm word ^ i) (slot a) ≠ slot a'
  /-- A slot on each component of the link. -/
  componentSlot : Fin components → Fin slots
  componentSlot_off : ∀ c a, ¬(Braid.strandPerm word).SameCycle (componentSlot c) (slot a)
  componentSlot_unique : ∀ c c',
    (Braid.strandPerm word).SameCycle (componentSlot c) (componentSlot c') → c = c'
  cover : ∀ i : Fin slots, (∃ a j, j < turns a ∧ (Braid.strandPerm word ^ j) (slot a) = i) ∨
    ∃ c, (Braid.strandPerm word).SameCycle (componentSlot c) i
  /-- The surgery link. -/
  link : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) components
  link_eq : ∀ c t, link c t = drawnLoop word (componentSlot c) t
  /-- Its tube. -/
  tube : Knot.Tube link.toSphere
  /-- The surgery map. -/
  surgery : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → P.bare.W
  isSurgeryMap : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) tube 0 1
    P.bare.orientation.toOrientation surgery
  coupon_eq : ∀ c, ∀ᶠ q in 𝓝ˢ box,
    (∀ i t, link i t ≠ drawnCoupon slots (first + P.portStart c) (P.graph.size c) q) ∧
    P.graph.coupon c q =
      surgery (Knot.stereoInv (drawnCoupon slots (first + P.portStart c) (P.graph.size c) q))
  /-- The arc in space. -/
  arc : P.graph.Arc → ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)
  isSpaceBox_arc : ∀ a, IsSpaceBox (arc a)
  arc_eq : ∀ a, ∀ᶠ q in 𝓝ˢ box, (∀ i t, link i t ≠ arc a q) ∧
    P.graph.arc a q = surgery (Knot.stereoInv (arc a q))

namespace GraphBraid

variable {P : Filling S φ} (Q : GraphBraid P)

/-- The middle lines of the arcs are drawn up to their parameters. -/
def IsLoose : Prop :=
  ∀ a, ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ t, 0 < deriv τ t) ∧ τ 0 = 0 ∧ τ 1 = 1 ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      Q.arc a (1 / 2, t, 0) = drawnArc Q.word (Q.slot a) (Q.turns a) (1 / 2, τ t, 0)

/-- The thickened arcs are drawn exactly and the framings of the link are the blackboard ones. -/
def IsExact : Prop :=
  (∀ c, (Q.tube.corePair c).sphereLinkingNumber 0 1 =
    ReshetikhinTuraev.linkingMatrix Q.word
      (ReshetikhinTuraev.Component.mk Q.word (Q.componentSlot c))
      (ReshetikhinTuraev.Component.mk Q.word (Q.componentSlot c))) ∧
  ∀ a, ∀ q ∈ box, Q.arc a q = drawnArc Q.word (Q.slot a) (Q.turns a) q

end GraphBraid

end FieldTheoryResults.SurgeryHQFT

end
