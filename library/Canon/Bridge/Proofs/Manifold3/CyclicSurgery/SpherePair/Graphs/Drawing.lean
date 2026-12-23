import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Crossing
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Graphs.Drawing

/-!
# The two drawings of the intersection of two sphere levels

The arcs in which good levels of a gluing meet are drawn on both spheres, with the meridian discs
of radius one half as fat vertices. As the meridian of one knot winds about the other as often as
the framing says, the labels round each vertex are the points of the other knot, repeated that
often, and each drawing is a labelled graph with the vertices of the other as labels.

## Main definitions

* `Canon.SpherePair.Gluing.GoodLevels.Drawing`, with its two labelled graphs
  `Drawing.dualMap`, `Drawing.knotMap` and `Drawing.paired`.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff Real

attribute [local instance] finrank_real_complex_fact'

namespace Canon.SpherePair

open PropertyR (SphereGraph mirror)
open GordonLuecke (CircleLift windingPoint windingLabel pairing pairing_fst windingLabel_pairing_snd
  periodic_windingLabel exists_eq_add_of_windingLabel_eq)

instance {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {f : Circle × ℂ → M} (L : SphereLevel f) : NeZero L.points.card :=
  ⟨(zero_lt_one.trans L.one_lt_card_points).ne'⟩

instance (S : Gluing) : NeZero S.framing.natAbs :=
  ⟨Int.natAbs_ne_zero.2 S.framing_ne_zero⟩

namespace Gluing.GoodLevels

variable {S : Gluing} (L : S.GoodLevels)

/-- The points of the level of the knot, off it, that the map sends to the dual level. -/
def knotZeros : Set Sphere2 :=
  {y | L.level.collar (y, 0) ∉ coreCircle S.tube ∧
    L.dualLevel.side (S.map (L.level.collar (y, 0))) = 0}

/-- The images of these points on the dual level. -/
def dualZeros : Set Sphere2 :=
  {y | ∃ x ∉ coreCircle S.tube, L.level.side x = 0 ∧ S.map x = L.dualLevel.collar (y, 0)}

/-- The two drawings of the arcs. -/
structure Drawing where
  /-- Angles numbering the points of the knot on its level. -/
  knotAngle : ℤ → ℝ
  knot_lift : CircleLift L.level.points knotAngle
  /-- Angles numbering the points of the dual knot on its level. -/
  dualAngle : ℤ → ℝ
  dual_lift : CircleLift L.dualLevel.points dualAngle
  /-- Whether a meridian disc of the knot lies positively in its level. -/
  knotSide : ZMod L.level.points.card → Bool
  /-- Whether a meridian disc of the dual knot lies positively in its level. -/
  dualSide : ZMod L.dualLevel.points.card → Bool
  knotSide_eq_iff : ∀ l l', knotSide l = knotSide l' ↔
    L.level.crossingSign (Circle.exp (knotAngle l.val)) =
      L.level.crossingSign (Circle.exp (knotAngle l'.val))
  dualSide_eq_iff : ∀ i i', dualSide i = dualSide i' ↔
    L.dualLevel.crossingSign (Circle.exp (dualAngle i.val)) =
      L.dualLevel.crossingSign (Circle.exp (dualAngle i'.val))
  /-- The drawing on the level of the knot. -/
  knotDraw : SphereGraph (ZMod L.level.points.card)
    (GraphDart (ZMod L.level.points.card) (S.framing.natAbs * L.dualLevel.points.card))
  /-- The drawing on the level of the dual knot. -/
  dualDraw : SphereGraph (ZMod L.dualLevel.points.card)
    (GraphDart (ZMod L.dualLevel.points.card) (S.framing.natAbs * L.level.points.card))
  collar_knotDraw : ∀ l, ∀ w ∈ ball (0 : ℂ) 2,
    L.level.collar (knotDraw.chart l (mirror (knotSide l) w), 0) =
      S.tube (Circle.exp (knotAngle l.val), w / 2)
  collar_dualDraw : ∀ i, ∀ w ∈ ball (0 : ℂ) 2,
    L.dualLevel.collar (dualDraw.chart i (mirror (dualSide i) w), 0) =
      S.dualTube (Circle.exp (dualAngle i.val), w / 2)
  base_knotDraw : ∀ d, knotDraw.base d = d.1
  base_dualDraw : ∀ d, dualDraw.base d = d.1
  point_knotDraw : ∀ d, knotDraw.point d = mirror (knotSide d.1)
    (windingPoint dualAngle (-S.framing) (knotAngle d.1.val) d.2.val : ℂ)
  point_dualDraw : ∀ d, dualDraw.point d = mirror (dualSide d.1)
    (windingPoint knotAngle S.framing (dualAngle d.1.val) d.2.val : ℂ)
  rotation_knotDraw : ∀ d, knotDraw.rotation d =
    (d.1, if knotSide d.1 == decide (S.framing < 0) then d.2 + 1 else d.2 - 1)
  rotation_dualDraw : ∀ d, dualDraw.rotation d =
    (d.1, if dualSide d.1 == decide (0 < S.framing) then d.2 + 1 else d.2 - 1)
  flip_pairing : ∀ d, pairing knot_lift dual_lift S.framing_ne_zero (dualDraw.flip d) =
    knotDraw.flip (pairing knot_lift dual_lift S.framing_ne_zero d)
  parity : ∀ d, (dualSide d.1 == knotSide (windingLabel _ _ d.2)) ≠
    (dualSide (dualDraw.flip d).1 == knotSide (windingLabel _ _ (dualDraw.flip d).2))
  arc_notMem : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1, L.level.collar (knotDraw.arc d t, 0) ∉ coreCircle S.tube
  map_arc : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1,
    S.map (L.level.collar (knotDraw.arc (pairing knot_lift dual_lift S.framing_ne_zero d) t, 0)) =
      L.dualLevel.collar (dualDraw.arc d t, 0)
  /-- Off the carrier the intersection runs in circles, which stay away from it. -/
  isClosed_knotCircles : IsClosed (L.knotZeros \ knotDraw.carrier)
  isClosed_dualCircles : IsClosed (L.dualZeros \ dualDraw.carrier)

namespace Drawing

variable {L} (D : L.Drawing)

/-- The numbering of the ends of the arcs round the points of the dual knot, changed to that round
the points of the knot. -/
def pair : GraphDart (ZMod L.dualLevel.points.card) (S.framing.natAbs * L.level.points.card) ≃
    GraphDart (ZMod L.level.points.card) (S.framing.natAbs * L.dualLevel.points.card) :=
  pairing D.knot_lift D.dual_lift S.framing_ne_zero

theorem pair_fst (d) : (D.pair d).1 = windingLabel _ _ d.2 := pairing_fst _ _ _ d

theorem windingLabel_pair_snd (d) : windingLabel _ _ (D.pair d).2 = d.1 :=
  windingLabel_pairing_snd _ _ _ d

/-- The sign of a vertex on the dual level. -/
def dualSign (i : ZMod L.dualLevel.points.card) : Bool := D.dualSide i == decide (0 < S.framing)

/-- The sign of a vertex on the level of the knot. -/
def knotSign (l : ZMod L.level.points.card) : Bool := D.knotSide l == decide (S.framing < 0)

theorem dualSign_beq_knotSign (i) (l) :
    (D.dualSign i == D.knotSign l) = !(D.dualSide i == D.knotSide l) := by
  rw [dualSign, knotSign]
  rcases S.framing_ne_zero.lt_or_gt with h | h <;>
    cases D.dualSide i <;> cases D.knotSide l <;> simp [h, h.not_gt]

/-- The labelled graph on the dual level: its labels are the points of the knot. -/
def dualMap : LabelledGraph (ZMod L.dualLevel.points.card)
    (S.framing.natAbs * L.level.points.card) where
  edge := D.dualDraw.flip
  edge_edge := D.dualDraw.flip_flip
  edge_ne := D.dualDraw.flip_ne
  sign := D.dualSign
  parity j := D.knotSign (windingLabel _ _ j)
  parity_rule d := by
    simp only [dualSign_beq_knotSign]
    exact fun h => D.parity d (Bool.not_inj h)

/-- The labelled graph on the level of the knot: its labels are the points of the dual knot. -/
def knotMap : LabelledGraph (ZMod L.level.points.card)
    (S.framing.natAbs * L.dualLevel.points.card) where
  edge := D.knotDraw.flip
  edge_edge := D.knotDraw.flip_flip
  edge_ne := D.knotDraw.flip_ne
  sign := D.knotSign
  parity k := D.dualSign (windingLabel _ _ k)
  parity_rule d := by
    obtain ⟨e, rfl⟩ := D.pair.surjective d
    have h : D.knotDraw.flip (D.pair e) = D.pair (D.dualDraw.flip e) := (D.flip_pairing e).symm
    simp only [h, D.pair_fst, D.windingLabel_pair_snd]
    rw [Bool.beq_comm, Bool.beq_comm (a := D.knotSign _)]
    simp only [dualSign_beq_knotSign]
    exact fun h => D.parity e (Bool.not_inj h)

@[simp] theorem dualMap_edge (d) : D.dualMap.edge d = D.dualDraw.flip d := rfl

@[simp] theorem knotMap_edge (d) : D.knotMap.edge d = D.knotDraw.flip d := rfl

@[simp] theorem dualMap_sign (i) : D.dualMap.sign i = D.dualSign i := rfl

@[simp] theorem knotMap_sign (l) : D.knotMap.sign l = D.knotSign l := rfl

theorem before_rotation_dualDraw (d) :
    D.dualMap.before (D.dualDraw.rotation d) = D.dualMap.after d := by
  rw [D.rotation_dualDraw, ← dualSign]
  cases h : D.dualSign d.1 <;> simp [LabelledGraph.before, LabelledGraph.after, h]

theorem before_rotation_knotDraw (d) :
    D.knotMap.before (D.knotDraw.rotation d) = D.knotMap.after d := by
  rw [D.rotation_knotDraw, ← knotSign]
  cases h : D.knotSign d.1 <;> simp [LabelledGraph.before, LabelledGraph.after, h]

/-- The two graphs have the same edges, and the labels of the one on the dual level are the
vertices of the other, each repeated as often as the framing says. -/
def paired : LabelledGraph.Paired D.dualMap D.knotMap where
  dart := D.pair
  dart_edge := D.flip_pairing
  label := windingLabel _ _
  dart_fst := D.pair_fst
  sign_label _ := rfl
  shift := (L.level.points.card : ZMod (S.framing.natAbs * L.level.points.card))
  periodic_label := periodic_windingLabel _ _
  eq_add_of_label_eq _ _ := exists_eq_add_of_windingLabel_eq _ _

theorem card_dual_le : Fintype.card (ZMod L.dualLevel.points.card) ≤
    S.framing.natAbs * L.dualLevel.points.card := by
  rw [ZMod.card]
  exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 S.framing_ne_zero)

end Drawing

end Gluing.GoodLevels

end Canon.SpherePair

end
