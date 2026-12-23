/-
The ribbons of an assembled network as ribbons placed on a triangulation.
-/
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.Arms
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.Basic

/-!
# The ribbons of an assembled network

The ribbons of an assembled network are halves of inner edges, ribbons of modules, or they belong to
the fragment of an insertion, like those which the prescription places on a triangulation.

## Main definitions

* `DefectTQFT.FRS.Network.IsBandSystem N half link column leg ahead behind`: these are the ribbons.

## Main results

* `DefectTQFT.FRS.Network.IsAssembled.exists_isBandSystem`
* `DefectTQFT.FRS.Network.IsBandSystem.bijective`: there are no others.
-/

open CategoryTheory MonoidalCategory Set

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}
  {c : Fin N.graph.coupons} {r : Fin N.graph.ribbons}

/-- The ribbons of the network `N` without those of modules: `half` runs from an end of an inner
edge to its middle, `link` from the pair of a bulk insertion to the field, `column` and `leg` belong
to fields; beside a bulk insertion `b` lie `half (ahead b)` and `half (behind b)`. -/
structure IsBandSystem (N : Network X)
    (half : {c // N.kind c = .edge} × Bool → Fin N.graph.ribbons)
    (link : X.Bulk → Fin N.graph.ribbons) (column : X.Bulk → Bool → Fin N.graph.ribbons)
    (leg : X.Bdry → Fin N.graph.ribbons)
    (ahead behind : X.Bulk → {c // N.kind c = .edge} × Bool) : Prop where
  edge : ∀ c, N.LegsAre c.1 [half (c, false), half (c, true)] []
  exists_half : ∀ r, N.EndsAtEdge r → ∃ h, half h = r
  bulkField : ∀ b c, N.kind c = .bulkField b →
    N.LegsAre c [column b true, link b, column b false] [half (ahead b)]
  pair : ∀ b c, N.kind c = .pair b → N.LegsAre c [] [link b, half (behind b)]
  boundaryField : ∀ b c, N.kind c = .boundaryField b →
    ∃ m m', N.LegsAre c [m, leg b] [m'] ∧ N.EndsAsModule m ∧ N.EndsAsModule m'

theorem IsAssembled.exists_isBandSystem (hA : N.IsAssembled) :
    ∃ half link column leg ahead behind, N.IsBandSystem half link column leg ahead behind := by
  have h : ∀ c : {c // N.kind c = .edge}, ∃ f : Bool → Fin N.graph.ribbons,
      N.LegsAre c.1 [f false, f true] [] := fun c => by
    obtain ⟨a, b, h⟩ := hA.legs_edge c.2
    exact ⟨fun i => if i then b else a, h⟩
  choose f hf using h
  have hex : ∀ r, N.EndsAtEdge r → ∃ h : {c // N.kind c = .edge} × Bool, f h.1 h.2 = r := by
    rintro r ⟨c, hk, hr⟩
    rw [(hf ⟨c, hk⟩).1] at hr
    simp only [List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq, and_true,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [⟨(⟨c, hk⟩, false), rfl⟩, ⟨(⟨c, hk⟩, true), rfl⟩]
  have h' : ∀ b, ∃ (l : Fin N.graph.ribbons) (g : Bool → Fin N.graph.ribbons)
      (h h' : {c // N.kind c = .edge} × Bool),
      (∀ c, N.kind c = .bulkField b → N.LegsAre c [g true, l, g false] [f h.1 h.2]) ∧
        ∀ c, N.kind c = .pair b → N.LegsAre c [] [l, f h'.1 h'.2] := fun b => by
    obtain ⟨c, hk, hc⟩ := hA.2.1 b
    obtain ⟨c', hk', hc'⟩ := hA.2.2.1 b
    obtain ⟨u, a, v, t, h₁, h₂, -, -, -, ht⟩ := hA.legs_bulkField hk
    obtain ⟨a', t', h₁', h₂', ⟨c'', hk'', ha'⟩, ht'⟩ := hA.legs_pair hk'
    obtain rfl : a' = a := by
      obtain rfl := hc c'' hk''
      simpa [h₁] using ha'.symm
    obtain ⟨h, rfl⟩ := hex t ht
    obtain ⟨h', rfl⟩ := hex t' ht'
    exact ⟨a', fun i => if i then u else v, h, h', fun q hq => hc q hq ▸ ⟨h₁, h₂⟩,
      fun q hq => hc' q hq ▸ ⟨h₁', h₂'⟩⟩
  have h'' : ∀ b, ∃ u, ∀ c, N.kind c = .boundaryField b →
      ∃ m m', N.LegsAre c [m, u] [m'] ∧ N.EndsAsModule m ∧ N.EndsAsModule m' := fun b => by
    obtain ⟨c, hk, hc⟩ := hA.2.2.2.1 b
    obtain ⟨m, u, m', h₁, h₂, hm, -, hm'⟩ := hA.legs_boundaryField hk
    exact ⟨u, fun q hq => hc q hq ▸ ⟨m, m', ⟨h₁, h₂⟩, hm, hm'⟩⟩
  choose l g h h' hb using h'
  choose u hu using h''
  exact ⟨fun h => f h.1 h.2, l, g, u, h, h', hf, hex, fun b => (hb b).1, fun b => (hb b).2, hu⟩

namespace IsBandSystem

variable {half : {c // N.kind c = .edge} × Bool → Fin N.graph.ribbons}
  {link : X.Bulk → Fin N.graph.ribbons} {column : X.Bulk → Bool → Fin N.graph.ribbons}
  {leg : X.Bdry → Fin N.graph.ribbons} {ahead behind : X.Bulk → {c // N.kind c = .edge} × Bool}
  (hB : N.IsBandSystem half link column leg ahead behind)

include hB

/-- The place at which a half of an edge ends. -/
theorem getElem?_half (h : {c // N.kind c = .edge} × Bool) :
    (N.graph.legs h.1.1 false)[h.2.toNat]? = some (half h, true) := by
  obtain ⟨c, _ | _⟩ := h <;> simp [(hB.edge c).1]

theorem endsAtEdge (h : {c // N.kind c = .edge} × Bool) : N.EndsAtEdge (half h) :=
  ⟨h.1.1, h.1.2, List.mem_of_getElem? (hB.getElem?_half h)⟩

variable (hA : N.IsAssembled)

include hA

theorem endsAtBulk (b : X.Bulk) : N.EndsAtBulk b (link b) := by
  obtain ⟨c, hk, -⟩ := hA.2.1 b
  exact ⟨c, hk, by simp [(hB.bulkField b c hk).1]⟩

theorem isBefore (b : X.Bulk) : N.IsBefore (link b) (half (behind b)) := by
  obtain ⟨c, hk, -⟩ := hA.2.2.1 b
  exact ⟨c, b, hk, (hB.pair b c hk).2⟩

theorem isBoundaryLeg_iff {b : X.Bdry} : N.IsBoundaryLeg b r ↔ r = leg b := by
  constructor
  · rintro ⟨c, hk, hc⟩
    obtain ⟨m, m', hl, -⟩ := hB.boundaryField b c hk
    simpa [hl.1, eq_comm] using hc
  · rintro rfl
    obtain ⟨c, hk, -⟩ := hA.2.2.2.1 b
    obtain ⟨m, m', hl, -⟩ := hB.boundaryField b c hk
    exact ⟨c, hk, by simp [hl.1]⟩

theorem isVertical_iff {b : X.Bulk} {above : Bool} :
    N.IsVertical b above r ↔ r = column b above := by
  constructor
  · rintro ⟨c, hk, hc⟩
    cases above <;> simpa [(hB.bulkField b c hk).1, eq_comm] using hc
  · rintro rfl
    obtain ⟨c, hk, -⟩ := hA.2.1 b
    exact ⟨c, hk, by cases above <;> simp [(hB.bulkField b c hk).1]⟩

end IsBandSystem

/-- A ribbon placed on the triangulation `T` ends at the place `i` at the bottom of the coupon `c`;
the coupon `f e` is that of the inner edge `e`. -/
def IsTip (N : Network X) {T : DualTriangulation X} (f : T.Inner → Fin N.graph.coupons)
    (c : Fin N.graph.coupons) (i : ℕ) : T.Band → Prop
  | .half e j => c = f e ∧ i = j.toNat
  | .module _ => N.IsOuter c ∧ i = 0
  | .link b => N.kind c = .bulkField b ∧ i = 1
  | .column b above => N.kind c = .bulkField b ∧ i = if above then 0 else 2
  | .leg b => N.kind c = .boundaryField b ∧ i = 1

theorem IsTip.unique {T : DualTriangulation X} {f : T.Inner → Fin N.graph.coupons}
    (hf : Function.Injective f) (hk : ∀ e, N.kind (f e) = .edge) {i : ℕ} {y y' : T.Band}
    (h : N.IsTip f c i y) (h' : N.IsTip f c i y')
    (hm : ∀ r r', y = .module r → y' = .module r' → r = r') : y = y' := by
  rcases y with ⟨e, _ | _⟩ | _ | _ | ⟨_, _ | _⟩ | _ <;>
    rcases y' with ⟨e', _ | _⟩ | _ | _ | ⟨_, _ | _⟩ | _ <;> simp_all [IsTip, IsOuter, hf.eq_iff]

/-- **The ribbons of an assembled network** are those which are placed on a triangulation `T` with
the edges `e` and `e'`. -/
theorem IsBandSystem.bijective
    {half : {c // N.kind c = .edge} × Bool → Fin N.graph.ribbons}
    {link : X.Bulk → Fin N.graph.ribbons} {column : X.Bulk → Bool → Fin N.graph.ribbons}
    {leg : X.Bdry → Fin N.graph.ribbons} {ahead behind : X.Bulk → {c // N.kind c = .edge} × Bool}
    (hB : N.IsBandSystem half link column leg ahead behind) (hA : N.IsAssembled)
    {T : DualTriangulation X} (e : T.Inner ≃ {c // N.kind c = .edge})
    (e' : T.Outer ≃ {r // N.EndsAsModule r}) :
    Function.Bijective fun y : T.Band => match y with
      | .half a i => half (e a, i)
      | .module a => e' a
      | .link b => link b
      | .column b above => column b above
      | .leg b => leg b := by
  set F : T.Band → Fin N.graph.ribbons := fun y => match y with
    | .half a i => half (e a, i)
    | .module a => e' a
    | .link b => link b
    | .column b above => column b above
    | .leg b => leg b with hF
  have htip : ∀ y, ∃ c i, (N.graph.legs c false)[i]? = some (F y, true) ∧
      N.IsTip (T := T) (fun a => e a) c i y := by
    rintro (⟨a, j⟩ | a | b | ⟨b, above⟩ | b)
    · exact ⟨_, _, hB.getElem?_half (e a, j), rfl, rfl⟩
    · obtain ⟨c, hc, hr⟩ := (e' a).2
      exact ⟨c, 0, hr, hc, rfl⟩
    · obtain ⟨c, hk, -⟩ := hA.2.1 b
      exact ⟨c, 1, by simp [F, (hB.bulkField b c hk).1], hk, rfl⟩
    · obtain ⟨c, hk, -⟩ := hA.2.1 b
      exact ⟨c, _, by cases above <;> simp [F, (hB.bulkField b c hk).1], hk, rfl⟩
    · obtain ⟨c, hk, -⟩ := hA.2.2.2.1 b
      obtain ⟨m, m', hl, -⟩ := hB.boundaryField b c hk
      exact ⟨c, 1, by simp [F, hl.1], hk, rfl⟩
  refine ⟨fun y y' he => ?_, fun r => ?_⟩
  · obtain ⟨c, i, h₁, h₂⟩ := htip y
    obtain ⟨c', i', h₁', h₂'⟩ := htip y'
    rw [← he] at h₁'
    obtain rfl := (legs_eq_of_mem (List.mem_of_getElem? h₁) (List.mem_of_getElem? h₁')).1
    obtain rfl := eq_of_getElem? h₁ h₁'
    refine h₂.unique (Subtype.val_injective.comp e.injective) (fun a => (e a).2) h₂' ?_
    rintro a a' rfl rfl
    exact e'.injective (Subtype.ext he)
  · obtain ⟨c, hc⟩ := hA.exists_tip r
    have hm : N.EndsAsModule r → ∃ y, F y = r := fun hr =>
      ⟨.module (e'.symm ⟨r, hr⟩), by simp [F]⟩
    match hk : N.kind c with
    | .edge =>
      obtain ⟨⟨a, i⟩, rfl⟩ := hB.exists_half r ⟨c, hk, hc⟩
      exact ⟨.half (e.symm a) i, by simp [F]⟩
    | .vertex =>
      obtain ⟨-, -, -, hl, -⟩ := hA.legs_vertex hk
      simp [hl] at hc
    | .pair b => simp [(hB.pair b c hk).1] at hc
    | .bulkField b =>
      simp only [(hB.bulkField b c hk).1, List.map_cons, List.map_nil, List.mem_cons,
        Prod.mk.injEq, and_true, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      exacts [⟨.column b true, rfl⟩, ⟨.link b, rfl⟩, ⟨.column b false, rfl⟩]
    | .boundaryVertex y =>
      obtain ⟨m, -, -, hl, -, hr, -⟩ := hA.legs_boundaryVertex hk
      simp only [hl, List.mem_cons, Prod.mk.injEq, and_true, List.not_mem_nil, or_false] at hc
      exact hm (hc ▸ hr)
    | .boundaryField b =>
      obtain ⟨m, m', hl, hr, -⟩ := hB.boundaryField b c hk
      simp only [hl.1, List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq, and_true,
        List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      exacts [hm hr, ⟨.leg b, rfl⟩]

end DefectTQFT.FRS.Network

end
