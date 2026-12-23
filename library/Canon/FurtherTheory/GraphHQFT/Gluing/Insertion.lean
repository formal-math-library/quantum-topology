/-
Coupons inserted in arcs of G-graphs.
-/
import Canon.FurtherTheory.GraphHQFT.Colouring

/-!
# Inserted coupons

A `G`-graph is stabilised by inserting a small coupon in the middle of an arc.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.Insertion`: a coupon is inserted in an arc.
* `FurtherTheory.GraphHQFT.GGraph.stabilise`: the `G`-graph with this coupon.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2}

/-- The ribbon graph `Γ'` is the ribbon graph `Γ` with a small coupon **inserted** in an arc.

The coupon divides the arc in two pieces, one on its bottom and one on its top base.  The pieces run
along the arc, in its direction and with its framing, and so does the middle line of the coupon, in
either direction.  All the rest is kept.

See more: turaev-virelizier-3-dimensional-homotopy p.13
Convention: the insertion in the ribbon graph alone; `ColouredXGraph.stabilise` restricts the class of maps and the colours of a coloured `G`-graph. -/
structure Insertion (Γ Γ' : RibbonGraph W) where
  /-- The arc of `Γ` of which an arc of `Γ'` is a piece. -/
  arc : Fin Γ'.arcs → Fin Γ.arcs
  /-- The coupons of `Γ'`: those of `Γ` and the new one. -/
  coupon : Option (Fin Γ.coupons) ≃ Fin Γ'.coupons
  /-- The piece on the bottom base of the new coupon, with its end there. -/
  below : Fin Γ'.arcs × Bool
  /-- The piece on the top base of the new coupon. -/
  above : Fin Γ'.arcs
  arc_eq_of_ne : ∀ r, arc r ≠ arc below.1 → EqOn (Γ'.arc r) (Γ.arc (arc r)) box
  /-- The heights on the arc rise with those on a piece, whose box may be narrower. -/
  arc_eq : ∀ r, ∃ h : ℝ → ℝ, StrictMonoOn h (Icc 0 1) ∧ ∀ p ∈ box, h p.2.1 ∈ Icc (0 : ℝ) 1 ∧
    ∃ w ∈ Ioc (0 : ℝ) 1, Γ'.arc r p = Γ.arc (arc r) (1 / 2 + w * (p.1 - 1 / 2), h p.2.1, p.2.2)
  coupon_eq : ∀ c, EqOn (Γ'.coupon (coupon (some c))) (Γ.coupon c) box
  legs_eq : ∀ c top, Γ.legs c top = (Γ'.legs (coupon (some c)) top).map (Prod.map arc id)
  legs_false : Γ'.legs (coupon none) false = [below]
  legs_true : Γ'.legs (coupon none) true = [(above, !below.2)]
  arc_above : arc above = arc below.1
  inserted : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1,
    Γ'.coupon (coupon none) (1 / 2, t, z) = Γ.arc (arc below.1) (1 / 2, t', z)
  /-- The pieces and the middle line of the coupon make up the arc. -/
  arc_subset : ∀ r, Γ.arc r '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0}) ⊆
    (⋃ r', Γ'.arc r' '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0})) ∪
      Γ'.coupon (coupon none) '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0})

namespace Insertion

variable {Γ Γ' : RibbonGraph W} (J : Γ.Insertion Γ')

include J in
theorem support_subset : Γ.support ⊆ Γ'.support := by
  rintro w (h | h) <;> obtain ⟨e, h⟩ := mem_iUnion.1 h
  · obtain ⟨p, hp, rfl⟩ := h
    exact .inl (mem_iUnion.2 ⟨J.coupon (some e), p, hp,
      J.coupon_eq e ⟨hp.1, hp.2.1, by rw [hp.2.2]; norm_num⟩⟩)
  · rcases J.arc_subset e h with h | ⟨p, hp, rfl⟩
    · exact .inr h
    · exact .inl (mem_iUnion.2 ⟨_, p, ⟨by rw [hp.1]; norm_num, hp.2⟩, rfl⟩)

/-- The inclusion of the complements of the graphs. -/
def incl : C(↥Γ'.supportᶜ, ↥Γ.supportᶜ) :=
  ⟨fun w => ⟨w, fun h => w.2 (J.support_subset h)⟩, by fun_prop⟩

/-- The box of a piece is in that of the arc. -/
theorem exists_arc (r : Fin Γ'.arcs) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    ∃ w ∈ Ioc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
      Γ'.arc r p = Γ.arc (J.arc r) (1 / 2 + w * (p.1 - 1 / 2), t, p.2.2) := by
  obtain ⟨h, -, H⟩ := J.arc_eq r
  obtain ⟨ht, w, hw, h'⟩ := H p hp
  exact ⟨w, hw, h p.2.1, ht, h'⟩

/-- The middle line of a piece is on the arc. -/
theorem exists_arc_mid (r : Fin Γ'.arcs) {t z : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) :
    ∃ t' ∈ Icc (0 : ℝ) 1, Γ'.arc r (1 / 2, t, z) = Γ.arc (J.arc r) (1 / 2, t', z) := by
  obtain ⟨w, -, t', ht', h⟩ := J.exists_arc r (p := (1 / 2, t, z)) ⟨by norm_num, ht, hz⟩
  exact ⟨t', ht', by simpa using h⟩

include J

/-- The new graph lies in the components of the manifold that meet the old one. -/
theorem exists_mem_support {w : W.W} (hw : w ∈ Γ'.support) :
    ∃ v ∈ Γ.support, v ∈ connectedComponent w := by
  have hr : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, Γ.arc r (1 / 2, t, 0) ∈ Γ.support := fun r t ht =>
    .inr (mem_iUnion.2 ⟨r, mem_image_of_mem _ ⟨rfl, ht, rfl⟩⟩)
  rcases hw with hw | hw <;> obtain ⟨e, p, hp, rfl⟩ := mem_iUnion.1 hw
  · obtain ⟨_ | c, rfl⟩ := J.coupon.surjective e
    · obtain ⟨t, ht, h⟩ := J.inserted (1 / 2) (by norm_num) 0 (by norm_num)
      have hc := ((convex_Icc (0 : ℝ) 1).prod ((convex_Icc (0 : ℝ) 1).prod
        (convex_singleton (0 : ℝ)))).isPreconnected.image _ ((Γ'.continuousOn_thick
          (.inr (J.coupon none))).mono fun q hq => ⟨hq.1, hq.2.1, by rw [hq.2.2]; norm_num⟩)
      exact ⟨_, h ▸ hr _ t ht, hc.subset_connectedComponent (mem_image_of_mem _ hp)
        (mem_image_of_mem _ (x := (1 / 2, 1 / 2, 0)) ⟨by norm_num, by norm_num, rfl⟩)⟩
    · exact ⟨_, .inl (mem_iUnion.2 ⟨c, p, hp,
        (J.coupon_eq c ⟨hp.1, hp.2.1, by rw [hp.2.2]; norm_num⟩).symm⟩), mem_connectedComponent⟩
  · obtain ⟨s, t, z⟩ := p
    obtain ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩ := hp
    obtain ⟨t', ht', h⟩ := J.exists_arc_mid e ht (z := 0) (by norm_num)
    exact ⟨_, h ▸ hr _ t' ht', mem_connectedComponent⟩

theorem exists_piece (r : Fin Γ'.arcs) : ∃ t ∈ Icc (0 : ℝ) 1,
    Γ'.arc r (1 / 2, 1 / 2, 1) = Γ.arc (J.arc r) (1 / 2, t, 1) :=
  J.exists_arc_mid r (by norm_num) (by norm_num)

/-- The place of the parallel copy of a piece on that of its arc. -/
def place (r : Fin Γ'.arcs) : unitSquare :=
  ⟨(1 / 2, (J.exists_piece r).choose), by norm_num, (J.exists_piece r).choose_spec.1⟩

theorem incl_copy (r : Fin Γ'.arcs) :
    J.incl (Γ'.copy (.inl r)) = Γ.copyPoint (.inl (J.arc r)) (J.place r) :=
  Subtype.ext (J.exists_piece r).choose_spec.2

theorem incl_coupon (c : Fin Γ.coupons) :
    J.incl (Γ'.copy (.inr (J.coupon (some c)))) = Γ.copy (.inr c) :=
  Subtype.ext (J.coupon_eq c ⟨by norm_num [centre], by norm_num [centre], by norm_num⟩)

theorem exists_new : ∃ t ∈ Icc (0 : ℝ) 1, Γ'.coupon (J.coupon none) (1 / 2, 1 / 2, 1) =
    Γ.arc (J.arc J.below.1) (1 / 2, t, 1) :=
  J.inserted _ (by norm_num) _ (by norm_num)

/-- The place of the parallel copy of the new coupon on that of the arc. -/
def newPlace : unitSquare :=
  ⟨(1 / 2, J.exists_new.choose), by norm_num, J.exists_new.choose_spec.1⟩

theorem incl_new : J.incl (Γ'.copy (.inr (J.coupon none))) =
    Γ.copyPoint (.inl (J.arc J.below.1)) J.newPlace :=
  Subtype.ext J.exists_new.choose_spec.2

end Insertion

end RibbonGraph

variable {X : Type v'} [TopologicalSpace X] {x : X}

namespace GGraph

/-- The `G`-graph `P` with a coupon inserted away from the base points.  The class of maps is
restricted to the complement of the new graph. -/
def stabilise (P : GGraph X x) {Γ' : RibbonGraph P.space} (J : P.graph.Insertion Γ')
    (h : Disjoint P.points Γ'.support) : GGraph X x where
  space := P.space
  graph := Γ'
  points := P.points
  point_mem p hp := by
    obtain ⟨-, hb, w, hw, hs⟩ := P.point_mem p hp
    exact ⟨h.notMem_of_mem_left hp, hb, w, hw, J.support_subset hs⟩
  existsUnique_point w hw hb := by
    obtain ⟨v, hv, hc⟩ := J.exists_mem_support hw
    rw [connectedComponent_eq hc] at hb ⊢
    exact P.existsUnique_point v hv hb
  mapClass := P.mapClass.comap J.incl fun _ hp => hp

variable {P : GGraph X x} {Γ' : RibbonGraph P.space} (J : P.graph.Insertion Γ')
  (h : Disjoint P.points Γ'.support)

/-- A base point, as one of the old graph. -/
def oldPoint (p : (P.stabilise J h).Point) : P.Point :=
  ⟨J.incl p.1, p.2⟩

/-- The track of an arc given by a track of one of its pieces. -/
def arcTrack {p : (P.stabilise J h).Point} {r : Fin Γ'.arcs}
    (γ : (P.stabilise J h).Track p (.inl r)) : P.Track (oldPoint J h p) (.inl (J.arc r)) :=
  ((γ.map J.incl).cast rfl (J.incl_copy r).symm).trans
    (.mk (P.graph.copyPath _ (J.place r) RibbonGraph.centre))

/-- A track of an old coupon, as one in the old graph. -/
def couponTrack {p : (P.stabilise J h).Point} {c : Fin P.graph.coupons}
    (γ : (P.stabilise J h).Track p (.inr (J.coupon (some c)))) :
    P.Track (oldPoint J h p) (.inr c) :=
  (γ.map J.incl).cast rfl (J.incl_coupon c).symm

/-- The track of the divided arc given by a track of the new coupon. -/
def newTrack {p : (P.stabilise J h).Point}
    (γ : (P.stabilise J h).Track p (.inr (J.coupon none))) :
    P.Track (oldPoint J h p) (.inl (J.arc J.below.1)) :=
  ((γ.map J.incl).cast rfl J.incl_new.symm).trans
    (.mk (P.graph.copyPath _ J.newPlace RibbonGraph.centre))

end GGraph

end FurtherTheory.GraphHQFT
