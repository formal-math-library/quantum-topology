/-
The incidences of settled networks.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Settled

/-!
# Incidences in settled networks

In a settled network the ribbons point upwards through all coupons, a coupon is outer or lies
inside one disc of an insertion, and the ribbons in the collar are module ribbons, legs of
boundary fields or ends at boundary coupons.

## Main results

* `DefectTQFT.FRS.Network.IsSettled.mem_legs`: ribbons leave top bases and enter bottom bases.
* `DefectTQFT.FRS.Network.IsSettled.coupon_cases`: coupons are outer or inside.
* `DefectTQFT.FRS.Network.IsSettled.source`: the start of a ribbon.
* `DefectTQFT.FRS.Network.IsSettled.collar_cases`: the ribbons in the collar.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {N : Network X}

/-- The coupon of a boundary segment or field. -/
def IsLineCoupon (N : Network X) (c : Fin N.graph.coupons) : Prop :=
  (∃ b, N.kind c = .boundaryField b) ∨ ∃ y, N.kind c = .boundaryVertex y

/-- A base of a ribbon is attached to one coupon base at most. -/
theorem eq_of_mem_legs {c c' : Fin N.graph.coupons} {top top' : Bool}
    {b : Fin N.graph.ribbons × Bool} (h : b ∈ N.graph.legs c top)
    (h' : b ∈ N.graph.legs c' top') : c = c' ∧ top = top' := by
  by_contra hne
  exact N.graph.legs_disjoint c top c' top' (fun e => hne (Prod.mk.inj e)) h h'

/-- A ribbon point on a square is an attached end. -/
theorem exists_level_of_mem_plaque {c : Fin N.graph.coupons} {r : Fin N.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (h0 : (N.strand r s).2 = 0) {q : ℝ × ℝ}
    (hq : q ∈ RibbonGraphB.unitSquare) (he : (N.strand r s).1 = N.plaque c q) :
    ∃ e top, (r, e) ∈ N.graph.legs c top ∧ s = RibbonGraphB.level e ∧
      q.2 = RibbonGraphB.level top :=
  N.strand_plaque r c s hs q hq (Prod.ext he h0)

namespace IsSettled

variable {D : Double X} {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier}
  {W : X.Bulk → Net.Disc X.carrier} (hN : N.IsSettled D depth proj W)
include hN

/-- Every coupon has the ribbons going upwards through it. -/
theorem exists_legsAre (c : Fin N.graph.coupons) : ∃ bot top, N.LegsAre c bot top := by
  have key : N.HasShape c → ∃ bot top, N.LegsAre c bot top :=
    fun ⟨bot, top, h, _⟩ => ⟨bot, top, h⟩
  cases hk : N.kind c with
  | vertex =>
    obtain ⟨n, top, -, h, -, -⟩ := hN.vertex c hk
    exact ⟨[], top, h⟩
  | edge =>
    obtain ⟨a, b, h, -, -, -⟩ := hN.edge c hk
    exact ⟨[a, b], [], h⟩
  | pair b => exact key ((hN.fragment b).2.2 c (Or.inl hk)).1
  | bulkField b => exact key ((hN.fragment b).2.2 c (Or.inr hk)).1
  | boundaryVertex y => exact key (hN.boundary c (Or.inr ⟨y, hk⟩)).1
  | boundaryField b => exact key (hN.boundary c (Or.inl ⟨b, hk⟩)).1

/-- Ribbons start at top bases and end at bottom bases. -/
theorem mem_legs {c : Fin N.graph.coupons} {top e : Bool} {r : Fin N.graph.ribbons}
    (h : (r, e) ∈ N.graph.legs c top) : e = !top := by
  obtain ⟨bot, tp, h1, h2⟩ := hN.exists_legsAre c
  cases top
  · rw [h1] at h
    obtain ⟨_, -, e'⟩ := List.mem_map.1 h
    exact (Prod.mk.inj e').2.symm
  · rw [h2] at h
    obtain ⟨_, -, e'⟩ := List.mem_map.1 h
    exact (Prod.mk.inj e').2.symm

/-- A coupon is outer or lies in the disc of one insertion. -/
theorem coupon_cases (c : Fin N.graph.coupons) :
    N.IsOuterCoupon W c ∨ ((∀ b, N.kind c ≠ .boundaryField b) ∧
      (∀ y, N.kind c ≠ .boundaryVertex y) ∧
      ∃ b, N.plaque c '' RibbonGraphB.unitSquare ⊆ (W b).openPart) := by
  classical
  cases hk : N.kind c with
  | boundaryVertex y => exact Or.inl (hN.boundary c (Or.inr ⟨y, hk⟩)).2
  | boundaryField b => exact Or.inl (hN.boundary c (Or.inl ⟨b, hk⟩)).2
  | pair b => exact Or.inr ⟨fun _ => nofun, fun _ => nofun, b,
      ((hN.fragment b).2.2 c (Or.inl hk)).2⟩
  | bulkField b => exact Or.inr ⟨fun _ => nofun, fun _ => nofun, b,
      ((hN.fragment b).2.2 c (Or.inr hk)).2⟩
  | vertex =>
    by_cases h : N.IsOuterCoupon W c
    · exact Or.inl h
    · obtain ⟨b, hb⟩ := not_forall.1 h
      exact Or.inr ⟨fun _ => nofun, fun _ => nofun, b,
        (hN.apart c (Or.inl hk) b).resolve_left hb⟩
  | edge =>
    by_cases h : N.IsOuterCoupon W c
    · exact Or.inl h
    · obtain ⟨b, hb⟩ := not_forall.1 h
      exact Or.inr ⟨fun _ => nofun, fun _ => nofun, b,
        (hN.apart c (Or.inr hk) b).resolve_left hb⟩

/-- A ribbon outside the discs of the insertions is planar. -/
theorem isPlanar_of_notMem {r : Fin N.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : ∀ b, (N.strand r s).1 ∉ (W b).openPart) : N.IsPlanar r :=
  fun b above hv => h b (hN.column b r above hv s hs)

/-- A ribbon with a shallow point is planar. -/
theorem isPlanar_of_depth {r : Fin N.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : depth (N.strand r s).1 ≤ 1) : N.IsPlanar r :=
  hN.isPlanar_of_notMem hs fun b hb =>
    not_lt.2 h (hN.disc_deep b _ ((W b).openPart_subset_carrier hb))

/-- Planar ribbons through one point are one ribbon at one time. -/
theorem eq_of_fst_eq {r r' : Fin N.graph.ribbons} (hr : N.IsPlanar r) (hr' : N.IsPlanar r')
    {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (he : (N.strand r s).1 = (N.strand r' s').1) : r = r' ∧ s = s' :=
  N.strand_injective r r' s hs s' hs'
    (Prod.ext he ((hN.slice r hr s hs).trans (hN.slice r' hr' s' hs').symm))

/-- The start of a planar ribbon is the start of a leg of a boundary field or on a top base; the
end is on a bottom base. -/
theorem source {r : Fin N.graph.ribbons} (hr : N.IsPlanar r) (e : Bool) :
    (e = false ∧ ∃ b, N.IsBoundaryLeg b r) ∨ ∃ c, (r, e) ∈ N.graph.legs c (!e) := by
  by_cases hf : N.graph.IsFree (r, e)
  · obtain ⟨he, ⟨b, above, hv⟩ | h⟩ := (hN.free r e).1 hf
    · exact absurd hv (hr b above)
    · exact Or.inl ⟨he, h⟩
  · simp only [RibbonGraphB.IsFree, N.annular_eq, true_and, not_forall, not_not] at hf
    obtain ⟨c, top, hc⟩ := hf
    obtain rfl := hN.mem_legs hc
    rw [Bool.not_not]
    exact Or.inr ⟨c, hc⟩

/-- **In the collar** a ribbon is one of a module, the leg of a boundary field, or it ends there
at a boundary coupon. -/
theorem collar_cases {r : Fin N.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : depth (N.strand r s).1 ≤ 1) : N.EndsAsModule r ∨ (∃ b, N.IsBoundaryLeg b r) ∨
      ∃ c, N.IsLineCoupon c ∧ ∃ e, (r, e) ∈ N.graph.legs c (!e) ∧ s = RibbonGraphB.level e := by
  have hr := hN.isPlanar_of_depth hs h
  have hmem : (N.strand r s).1 ∈ collarPart depth N.shadow :=
    ⟨Or.inr (mem_iUnion₂.2 ⟨r, hr, s, hs, rfl⟩), h⟩
  rcases hN.shifted.2.2.2.2 _ hmem with
    (⟨r', hr', s', hs', he⟩ | ⟨c, hc, q, hq, he⟩) | ⟨b, r', hb, s', hs', he⟩
  · have hd : depth (N.strand r' s').1 ≤ 1 := (hN.shifted.2.1 r' hr' s' hs').le
    exact Or.inl ((hN.eq_of_fst_eq hr (hN.isPlanar_of_depth hs' hd) hs hs' he.symm).1 ▸ hr')
  · obtain ⟨e, top, hl, hse, -⟩ :=
      exists_level_of_mem_plaque hs (hN.slice r hr s hs) hq he.symm
    obtain rfl := hN.mem_legs hl
    exact Or.inr (Or.inr ⟨c, hc.symm, !top, by rwa [Bool.not_not], hse⟩)
  · have he' : (N.strand r' s').1 = (N.strand r s).1 := he
    have hd : depth (N.strand r' s').1 ≤ 1 := he' ▸ h
    exact Or.inr (Or.inl
      ⟨b, (hN.eq_of_fst_eq hr (hN.isPlanar_of_depth hs' hd) hs hs' he'.symm).1 ▸ hb⟩)

end IsSettled

end DefectTQFT.FRS.Network

end
