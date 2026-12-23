/-
The ribbons of an assembled network as lines of a triangulation.
-/
import Canon.DefectTQFT.FRS.Network
import Mathlib.Data.Set.Card

/-!
# The lines of an assembled network

The lines of the triangulation to which a network of the prescription belongs are its planar ribbons
without those of the boundary fields.  Here the ribbons at the coupons of each kind are read off
from the rules by which the network is assembled.

## Main definitions

* `DefectTQFT.FRS.Network.IsLine N r`: the ribbon `r` is a line.
* `DefectTQFT.FRS.Network.IsOuter N c`: the coupon `c` belongs to the boundary.
* `DefectTQFT.FRS.Network.IsBefore N r r'`: the ribbons of a pair.

## Main results

* `DefectTQFT.FRS.Network.IsAssembled.legs_edge` and its companions: the ribbons at a coupon.
* `DefectTQFT.FRS.Network.IsAssembled.line_cases`: where the lines end.
-/

open CategoryTheory MonoidalCategory MonObj Set
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}
  {c c' : Fin N.graph.coupons} {β : Fin N.graph.ribbons × Bool} {r : Fin N.graph.ribbons}

/-- A base of a ribbon is attached to one base of one coupon. -/
theorem legs_eq_of_mem {top top' : Bool} (h : β ∈ N.graph.legs c top)
    (h' : β ∈ N.graph.legs c' top') : c = c' ∧ top = top' := by
  by_contra hne
  exact N.graph.legs_disjoint c top c' top' (fun e => hne (Prod.ext_iff.1 e)) h h'

variable (hA : N.IsAssembled)

/-- The ribbon `r` is a line of the triangulation: it is planar and belongs to no boundary field. -/
def IsLine (N : Network X) (r : Fin N.graph.ribbons) : Prop :=
  N.IsPlanar r ∧ ∀ b, ¬ N.IsBoundaryLeg b r

/-- The coupon belongs to the boundary: it is the one of a vertex or of a field there. -/
def IsOuter (N : Network X) (c : Fin N.graph.coupons) : Prop :=
  (∃ y, N.kind c = .boundaryVertex y) ∨ ∃ b, N.kind c = .boundaryField b

/-- The ribbons `r` and `r'` leave a pair, `r` towards its bulk field. -/
def IsBefore (N : Network X) (r r' : Fin N.graph.ribbons) : Prop :=
  ∃ q p, N.kind q = .pair p ∧ N.graph.legs q true = [(r, false), (r', false)]

include hA

/-- Ribbons point upwards through coupons. -/
theorem IsAssembled.snd_eq {top : Bool} (h : β ∈ N.graph.legs c top) : β.2 = !top := by
  obtain ⟨bot, tp, ⟨hb, ht⟩, -⟩ := hA.1 c
  cases top
  · rw [hb, List.mem_map] at h
    obtain ⟨r, -, rfl⟩ := h
    rfl
  · rw [ht, List.mem_map] at h
    obtain ⟨r, -, rfl⟩ := h
    rfl

/-- The ribbons at an edge. -/
theorem IsAssembled.legs_edge (hk : N.kind c = .edge) :
    ∃ a b, N.graph.legs c false = [(a, true), (b, true)] ∧ N.graph.legs c true = [] := by
  obtain ⟨bot, top, ⟨hb, ht⟩, eb, et, -⟩ := hA.1 c
  rw [hk] at eb et
  simp only [CouponKind.bottom, CouponKind.top, List.map_eq_cons_iff, List.map_eq_nil_iff] at eb et
  obtain ⟨a, _, rfl, -, b, _, rfl, -, rfl⟩ := eb
  subst et
  exact ⟨a, b, hb, ht⟩

/-- The ribbons at a vertex end at edges. -/
theorem IsAssembled.legs_vertex (hk : N.kind c = .vertex) :
    ∃ a b d, N.graph.legs c false = [] ∧
      N.graph.legs c true = [(a, false), (b, false), (d, false)] ∧
      N.EndsAtEdge a ∧ N.EndsAtEdge b ∧ N.EndsAtEdge d := by
  obtain ⟨bot, top, ⟨hb, ht⟩, eb, et, -⟩ := hA.1 c
  rw [hk] at eb et
  simp only [CouponKind.bottom, CouponKind.top, List.map_eq_cons_iff, List.map_eq_nil_iff] at eb et
  obtain ⟨a, _, rfl, -, b, _, rfl, -, d, _, rfl, -, rfl⟩ := et
  subst eb
  have h (i : ℕ) (r) (hr : (N.graph.legs c true)[i]? = some (r, false)) : N.EndsAtEdge r := by
    simpa [HasTarget, hk] using hA.2.2.2.2.1 c i r hr
  exact ⟨a, b, d, hb, ht, h 0 a (by simp [ht]), h 1 b (by simp [ht]), h 2 d (by simp [ht])⟩

/-- The ribbons of a pair end at its bulk field and at an edge. -/
theorem IsAssembled.legs_pair {p : X.Bulk} (hk : N.kind c = .pair p) :
    ∃ a b, N.graph.legs c false = [] ∧ N.graph.legs c true = [(a, false), (b, false)] ∧
      N.EndsAtBulk p a ∧ N.EndsAtEdge b := by
  obtain ⟨bot, top, ⟨hb, ht⟩, eb, et, -⟩ := hA.1 c
  rw [hk] at eb et
  simp only [CouponKind.bottom, CouponKind.top, List.map_eq_cons_iff, List.map_eq_nil_iff] at eb et
  obtain ⟨a, _, rfl, -, b, _, rfl, -, rfl⟩ := et
  subst eb
  refine ⟨a, b, hb, ht, ?_, ?_⟩
  · simpa [HasTarget, hk] using hA.2.2.2.2.1 c 0 a (by simp [ht])
  · simpa [HasTarget, hk] using hA.2.2.2.2.1 c 1 b (by simp [ht])

/-- The ribbons at a bulk field: two vertical ones, one of its pair and one which ends at an
edge. -/
theorem IsAssembled.legs_bulkField {p : X.Bulk} (hk : N.kind c = .bulkField p) :
    ∃ u a v b, N.graph.legs c false = [(u, true), (a, true), (v, true)] ∧
      N.graph.legs c true = [(b, false)] ∧ N.IsVertical p true u ∧ N.EndsAtBulk p a ∧
      N.IsVertical p false v ∧ N.EndsAtEdge b := by
  obtain ⟨bot, top, ⟨hb, ht⟩, eb, et, -⟩ := hA.1 c
  rw [hk] at eb et
  simp only [CouponKind.bottom, CouponKind.top, List.map_eq_cons_iff, List.map_eq_nil_iff] at eb et
  obtain ⟨u, _, rfl, -, a, _, rfl, -, v, _, rfl, -, rfl⟩ := eb
  obtain ⟨b, _, rfl, -, rfl⟩ := et
  refine ⟨u, a, v, b, hb, ht, ⟨c, hk, by simp [hb]⟩, ⟨c, hk, by simp [hb]⟩,
    ⟨c, hk, by simp [hb]⟩, ?_⟩
  simpa [HasTarget, hk] using hA.2.2.2.2.1 c 0 b (by simp [ht])

/-- The ribbons at a boundary vertex: one which ends at an edge, and two of the boundary module. -/
theorem IsAssembled.legs_boundaryVertex {y} (hk : N.kind c = .boundaryVertex y) :
    ∃ m a m', N.graph.legs c false = [(m, true)] ∧
      N.graph.legs c true = [(a, false), (m', false)] ∧ N.EndsAsModule m ∧ N.EndsAtEdge a ∧
      N.EndsAsModule m' := by
  obtain ⟨bot, top, ⟨hb, ht⟩, eb, et, -⟩ := hA.1 c
  rw [hk] at eb et
  simp only [CouponKind.bottom, CouponKind.top, List.map_eq_cons_iff, List.map_eq_nil_iff] at eb et
  obtain ⟨m, _, rfl, -, rfl⟩ := eb
  obtain ⟨a, _, rfl, -, m', _, rfl, -, rfl⟩ := et
  refine ⟨m, a, m', hb, ht, ⟨c, .inl ⟨y, hk⟩, by simp [hb]⟩, ?_, ?_⟩
  · simpa [HasTarget, hk] using hA.2.2.2.2.1 c 0 a (by simp [ht])
  · simpa [HasTarget, hk] using hA.2.2.2.2.1 c 1 m' (by simp [ht])

/-- The ribbons at a boundary field: two of boundary modules and its own. -/
theorem IsAssembled.legs_boundaryField {b : X.Bdry} (hk : N.kind c = .boundaryField b) :
    ∃ m u m', N.graph.legs c false = [(m, true), (u, true)] ∧
      N.graph.legs c true = [(m', false)] ∧ N.EndsAsModule m ∧ N.IsBoundaryLeg b u ∧
      N.EndsAsModule m' := by
  obtain ⟨bot, top, ⟨hb, ht⟩, eb, et, -⟩ := hA.1 c
  rw [hk] at eb et
  simp only [CouponKind.bottom, CouponKind.top, List.map_eq_cons_iff, List.map_eq_nil_iff] at eb et
  obtain ⟨m, _, rfl, -, u, _, rfl, -, rfl⟩ := eb
  obtain ⟨m', _, rfl, -, rfl⟩ := et
  refine ⟨m, u, m', hb, ht, ⟨c, .inr ⟨b, hk⟩, by simp [hb]⟩, ⟨c, hk, by simp [hb]⟩, ?_⟩
  simpa [HasTarget, hk] using hA.2.2.2.2.1 c 0 m' (by simp [ht])

omit hA in
/-- Where a ribbon ends that ends at an edge. -/
theorem EndsAtEdge.kind_eq {top : Bool} (h : N.EndsAtEdge r) (hc : (r, true) ∈ N.graph.legs c top) :
    N.kind c = .edge := by
  obtain ⟨c', hk, h'⟩ := h
  exact (legs_eq_of_mem h' hc).1 ▸ hk

omit hA in
/-- Where a ribbon ends that ends at a bulk field. -/
theorem EndsAtBulk.kind_eq {p : X.Bulk} {top : Bool} (h : N.EndsAtBulk p r)
    (hc : (r, true) ∈ N.graph.legs c top) : N.kind c = .bulkField p := by
  obtain ⟨c', hk, h'⟩ := h
  exact (legs_eq_of_mem (List.mem_of_getElem? h') hc).1 ▸ hk

omit hA in
/-- Where the ribbon of a boundary module ends. -/
theorem EndsAsModule.isOuter {top : Bool} (h : N.EndsAsModule r)
    (hc : (r, true) ∈ N.graph.legs c top) : N.IsOuter c := by
  obtain ⟨c', hk, h'⟩ := h
  exact (legs_eq_of_mem (List.mem_of_getElem? h') hc).1 ▸ hk

omit hA in
theorem EndsAtEdge.not_endsAtBulk {p : X.Bulk} (h : N.EndsAtEdge r) : ¬ N.EndsAtBulk p r := by
  obtain ⟨c, hk, hc⟩ := h
  exact fun h => by simpa using hk.symm.trans (h.kind_eq hc)

omit hA in
theorem EndsAsModule.not_endsAtEdge (h : N.EndsAsModule r) : ¬ N.EndsAtEdge r := by
  rintro ⟨c, hk, hc⟩
  rcases h.isOuter hc with ⟨y, h⟩ | ⟨b, h⟩ <;> simpa using hk.symm.trans h

omit hA in
theorem EndsAsModule.not_endsAtBulk {p : X.Bulk} (h : N.EndsAsModule r) : ¬ N.EndsAtBulk p r := by
  rintro ⟨c, hk, hc⟩
  rcases h.isOuter (List.mem_of_getElem? hc) with ⟨y, h⟩ | ⟨b, h⟩ <;> simpa using hk.symm.trans h

omit hA in
/-- A base of a coupon holds a base of a ribbon once. -/
theorem eq_of_getElem? {top : Bool} {i j : ℕ} (h : (N.graph.legs c top)[i]? = some β)
    (h' : (N.graph.legs c' top)[j]? = some β) : i = j := by
  obtain rfl := (legs_eq_of_mem (List.mem_of_getElem? h) (List.mem_of_getElem? h')).1
  exact (List.getElem?_inj (List.getElem?_eq_some_iff.1 h).1 (N.graph.legs_nodup c top)).1
    (h.trans h'.symm)

omit hA in
theorem EndsAtEdge.isLine (h : N.EndsAtEdge r) : N.IsLine r := by
  refine ⟨fun p above ⟨c, hk, hc⟩ => ?_, fun b ⟨c, hk, hc⟩ => ?_⟩
  · simpa using (h.kind_eq (List.mem_of_getElem? hc)).symm.trans hk
  · simpa using (h.kind_eq (List.mem_of_getElem? hc)).symm.trans hk

omit hA in
theorem EndsAtBulk.isLine {p : X.Bulk} (h : N.EndsAtBulk p r) : N.IsLine r := by
  refine ⟨fun p' above ⟨c, hk, hc⟩ => ?_, fun b ⟨c, hk, hc⟩ => ?_⟩
  · obtain ⟨c', -, h'⟩ := h
    have := eq_of_getElem? h' hc
    cases above <;> simp at this
  · simpa using (h.kind_eq (List.mem_of_getElem? hc)).symm.trans hk

omit hA in
theorem EndsAsModule.isLine (h : N.EndsAsModule r) : N.IsLine r := by
  refine ⟨fun p above ⟨c, hk, hc⟩ => ?_, fun b ⟨c, hk, hc⟩ => ?_⟩
  · rcases h.isOuter (List.mem_of_getElem? hc) with ⟨y, h'⟩ | ⟨b, h'⟩ <;>
      simpa using h'.symm.trans hk
  · obtain ⟨c', -, h'⟩ := h
    simpa using eq_of_getElem? h' hc

/-- Every ribbon ends at a coupon. -/
theorem IsAssembled.exists_tip (r : Fin N.graph.ribbons) :
    ∃ c, (r, true) ∈ N.graph.legs c false := by
  have h : ¬ N.graph.IsFree (r, true) := fun h => by simpa using ((hA.2.2.2.2.2 r true).1 h).1
  simp only [RibbonGraphB.IsFree, N.annular_eq r, true_and, not_forall, not_not] at h
  obtain ⟨c, top, h⟩ := h
  obtain rfl : top = false := by simpa using (hA.snd_eq h).symm
  exact ⟨c, h⟩

/-- Every line starts at a coupon. -/
theorem IsAssembled.exists_root (hr : N.IsLine r) : ∃ c, (r, false) ∈ N.graph.legs c true := by
  have h : ¬ N.graph.IsFree (r, false) := fun h => by
    rcases ((hA.2.2.2.2.2 r false).1 h).2 with ⟨p, above, h⟩ | ⟨b, h⟩
    exacts [hr.1 p above h, hr.2 b h]
  simp only [RibbonGraphB.IsFree, N.annular_eq r, true_and, not_forall, not_not] at h
  obtain ⟨c, top, h⟩ := h
  obtain rfl : top = true := by simpa using (hA.snd_eq h).symm
  exact ⟨c, h⟩

/-- **The lines** end at edges, at bulk fields or as boundary modules. -/
theorem IsAssembled.line_cases (hr : N.IsLine r) :
    N.EndsAtEdge r ∨ (∃ p, N.EndsAtBulk p r) ∨ N.EndsAsModule r := by
  obtain ⟨c, hc⟩ := hA.exists_tip r
  match hk : N.kind c with
  | .edge => exact .inl ⟨c, hk, hc⟩
  | .vertex =>
    obtain ⟨-, -, -, h, -⟩ := hA.legs_vertex hk
    simp [h] at hc
  | .pair p =>
    obtain ⟨-, -, h, -⟩ := hA.legs_pair hk
    simp [h] at hc
  | .bulkField p =>
    obtain ⟨u, a, v, -, h, -, hu, ha, hv, -⟩ := hA.legs_bulkField hk
    simp only [h, List.mem_cons, Prod.mk.injEq, and_true, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    exacts [absurd hu (hr.1 _ _), .inr (.inl ⟨p, ha⟩), absurd hv (hr.1 _ _)]
  | .boundaryVertex y =>
    obtain ⟨m, -, -, h, -, hm, -⟩ := hA.legs_boundaryVertex hk
    simp only [h, List.mem_cons, Prod.mk.injEq, and_true, List.not_mem_nil, or_false] at hc
    exact .inr (.inr (hc ▸ hm))
  | .boundaryField b =>
    obtain ⟨m, u, -, h, -, hm, hu, -⟩ := hA.legs_boundaryField hk
    simp only [h, List.mem_cons, Prod.mk.injEq, and_true, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    exacts [.inr (.inr hm), absurd hu (hr.2 b)]

/-- Where the ribbon of a boundary module starts. -/
theorem IsAssembled.isOuter_of_root (hr : N.EndsAsModule r)
    (hc : (r, false) ∈ N.graph.legs c true) : N.IsOuter c := by
  have hne := hr.not_endsAtEdge
  match hk : N.kind c with
  | .edge =>
    obtain ⟨-, -, -, h⟩ := hA.legs_edge hk
    simp [h] at hc
  | .vertex =>
    obtain ⟨a, b, d, -, h, ha, hb, hd⟩ := hA.legs_vertex hk
    simp only [h, List.mem_cons, Prod.mk.injEq, and_true, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    exacts [absurd ha hne, absurd hb hne, absurd hd hne]
  | .pair p =>
    obtain ⟨a, b, -, h, ha, hb⟩ := hA.legs_pair hk
    simp only [h, List.mem_cons, Prod.mk.injEq, and_true, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    exacts [absurd ha hr.not_endsAtBulk, absurd hb hne]
  | .bulkField p =>
    obtain ⟨-, -, -, b, -, h, -, -, -, hb⟩ := hA.legs_bulkField hk
    simp only [h, List.mem_cons, Prod.mk.injEq, and_true, List.not_mem_nil, or_false] at hc
    exact absurd (hc ▸ hb) hne
  | .boundaryVertex y => exact .inl ⟨y, hk⟩
  | .boundaryField b => exact .inr ⟨b, hk⟩

end DefectTQFT.FRS.Network

end
