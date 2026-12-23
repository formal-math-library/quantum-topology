/-
Substitutions at waiting squares keep networks nearly prescribed.
-/
import Canon.DefectTQFT.Proofs.FRS.Filling.Carry
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.NearlyFRS
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.SheetNetwork
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Copy

/-!
# Substitutions at waiting squares

A network which nearly follows the prescription gives way inside a region, beyond the collar,
around waiting squares to fragments of vertices and edges.  The spliced network follows the
prescription nearly, with fewer waiting squares, as soon as its faces are discs, and fillings
carry it.

## Main definitions

* `FieldTheoryResults.RTDefect.IsSubstitutedNear`: the splice with its hypotheses.

## Main results

* `FieldTheoryResults.RTDefect.IsSubstitutedNear.isNearlyFRS`,
  `FieldTheoryResults.RTDefect.IsSubstitutedNear.ncard_lt`,
  `FieldTheoryResults.RTDefect.IsSubstitutedNear.exists_isCarried`.
-/

open CategoryTheory MonoidalCategory Set DGGPR DefectTQFT.FRS
open DefectTQFT.FRS.Network
open RibbonGraphB (level unitSquare)
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- The ribbon ends at an edge or at a waiting square. -/
def EndsAtEdgeOrPending (N : Network X) (r : Fin N.graph.ribbons) : Prop :=
  N.EndsAtEdge r ∨ EndsPending N r

/-- The network `H'` has the fragments of `N` in the region `O`, which lies beyond the collar, and
is `H` outside.  In the region `H` has waiting squares only, one at least, and its ribbons cross
the frontier as legs of these. -/
structure IsSubstitutedNear (d : X.carrier → ℝ) (O : Set X.carrier) (N H H' : Network X) : Prop
    where
  isOpen : IsOpen O
  deep : ∀ x ∈ closure O, 1 < d x
  inner : closure O ⊆ (𝓡∂ 2).interior X.carrier
  spliceable : ∃ U, N.IsSpliceable O U ∧ H.IsSpliceable O U
  splice : IsSplice O N H H'
  /-- The fragments consist of vertices and edges. -/
  fragment : ∀ c, N.HasShape c ∧ (N.kind c = .vertex ∨ N.kind c = .edge)
  /-- Ribbons of the fragments which end in the region do so at edges. -/
  finish : ∀ ρ, (N.strand ρ 1).1 ∈ O → N.EndsAtEdge ρ
  /-- No ribbon of the fragments begins freely in the region. -/
  start : ∀ ρ, N.graph.IsFree (ρ, false) → (N.strand ρ 0).1 ∉ O
  slice : ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand ρ s).2 = 0
  vertical : ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, N.framing ρ s = (0, 1)
  /-- The coupons of `H` in the region wait. -/
  waiting : ∀ c, H.plaque c '' unitSquare ⊆ O → IsPendingCoupon H c
  exists_waiting : ∃ c, H.plaque c '' unitSquare ⊆ O
  /-- The crossing ribbons of `H` are legs of these. -/
  cross : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, (H.strand r t).1 ∈ frontier O →
    ∃ c e top, H.plaque c '' unitSquare ⊆ O ∧ (r, e) ∈ H.graph.legs c top

variable {H : Network X}

/-- An end at a bottom base is at one coupon only. -/
theorem coupon_eq_of_mem_bottom {r : Fin H.graph.ribbons} {c c' : Fin H.graph.coupons}
    (h : (r, true) ∈ H.graph.legs c false) (h' : (r, true) ∈ H.graph.legs c' false) : c = c' := by
  by_contra hne
  exact H.graph.legs_disjoint c false c' false (fun e => hne (congrArg Prod.fst e)) h h'

/-- A ribbon which ends at an edge or a waiting square ends at no boundary coupon. -/
theorem not_endsAt_of_endsAtEdgeOrPending {r : Fin H.graph.ribbons}
    (h : EndsAtEdgeOrPending H r) {κ : CouponKind X → Prop} (hv : ¬ κ .vertex) (he : ¬ κ .edge)
    {i : ℕ} : ¬ ∃ c, κ (H.kind c) ∧ (H.graph.legs c false)[i]? = some (r, true) := by
  rintro ⟨c, hc, hl⟩
  rcases h with ⟨c', hk, hm⟩ | ⟨c', hk, hm⟩ <;>
    rw [coupon_eq_of_mem_bottom (List.mem_of_getElem? hl) hm] at hc
  · exact he (hk ▸ hc)
  · exact hv (hk.1 ▸ hc)

/-- A leg of a waiting square ends at an edge or at a waiting square. -/
theorem IsNearlyFRS.endsAtEdgeOrPending_of_pending [IsEmpty X.Bulk] (hN : IsNearlyFRS H)
    {c : Fin H.graph.coupons} (hc : IsPendingCoupon H c) {r : Fin H.graph.ribbons} {e top : Bool}
    (h : (r, e) ∈ H.graph.legs c top) : EndsAtEdgeOrPending H r := by
  obtain ⟨hk, bot, up, ⟨hb, ht⟩, -⟩ := id hc
  cases top with
  | false =>
    obtain ⟨r', hr', he⟩ := List.mem_map.1 (hb ▸ h)
    obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 he
    exact Or.inr ⟨c, hc, h⟩
  | true =>
    obtain ⟨r', hr', he⟩ := List.mem_map.1 (ht ▸ h)
    obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 he
    obtain ⟨i, hi, hie⟩ := List.getElem_of_mem h
    rcases hN.target c i r' (List.getElem?_eq_some_iff.2 ⟨hi, hie⟩) with h' | ⟨-, h'⟩
    · simp only [HasTarget, hk] at h'
      exact Or.inl h'
    · exact Or.inr h'

/-- A copy of a waiting square waits. -/
theorem isPendingCoupon_of_isCopy {H' : Network X} {c' : Fin H'.graph.coupons}
    {c : Fin H.graph.coupons} (h : IsCopy H' c' H c) (hc : IsPendingCoupon H c) :
    IsPendingCoupon H' c' := by
  obtain ⟨hk, bot, top, hl, hcase⟩ := hc
  obtain ⟨bot', top', hl', e1, e2⟩ := h.legsAre hl
  refine ⟨h.kind.trans hk, bot', top', hl', ?_⟩
  rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨e1.trans h1, e2.trans h2, h.coupon.trans h3⟩
  · exact Or.inr ⟨e1.trans h1, e2.trans h2, h.coupon.trans h3⟩

/-- A coupon whose copy waits waits. -/
theorem isPendingCoupon_of_isCopy' {H' : Network X} {c' : Fin H'.graph.coupons}
    {c : Fin H.graph.coupons} (h : IsCopy H' c' H c) (hc : IsPendingCoupon H' c')
    (hs : H.HasShape c ∨ IsPendingCoupon H c) : IsPendingCoupon H c :=
  hs.resolve_left fun hs => not_hasShape_of_isPendingCoupon hc (h.hasShape hs)

namespace IsSubstitutedNear

variable [IsEmpty X.Bulk] {d : X.carrier → ℝ} {O : Set X.carrier} {N H' : Network X}
  (h : IsSubstitutedNear d O N H H') (hH : IsNearlyFRS H)
include h hH

/-- The ends at a kind of boundary coupon are those of the sources outside. -/
theorem endsAt_source (κ : CouponKind X → Prop) (hv : ¬ κ .vertex) (he : ¬ κ .edge) (i : ℕ)
    (r : Fin H'.graph.ribbons) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ((H'.strand r τ).1 ∈ O →
      ¬ ∃ c, κ (H'.kind c) ∧ (H'.graph.legs c false)[i]? = some (r, true)) ∧
    ((H'.strand r τ).1 ∉ O → ∀ r', ∀ s ∈ Icc (0 : ℝ) 1, H'.strand r τ = H.strand r' s →
      ((∃ c, κ (H'.kind c) ∧ (H'.graph.legs c false)[i]? = some (r, true)) ↔
        ∃ c, κ (H.kind c) ∧ (H.graph.legs c false)[i]? = some (r', true))) := by
  obtain ⟨U, hsN, hsH⟩ := h.spliceable
  have hNone : ∀ ρ, ¬ ∃ c, κ (N.kind c) ∧ (N.graph.legs c false)[i]? = some (ρ, true) := by
    rintro ρ ⟨c, hc, -⟩
    rcases (h.fragment c).2 with e | e
    exacts [hv (e ▸ hc), he (e ▸ hc)]
  have key := h.splice.endsAt_iff_source hsN hsH h.isOpen κ i (fun ρ u _ r' t ht hfr e => by
    obtain ⟨c, e', top, hc, hl⟩ := h.cross r' t ht (e ▸ hfr)
    exact iff_of_false (hNone ρ) (not_endsAt_of_endsAtEdgeOrPending
      (hH.endsAtEdgeOrPending_of_pending (h.waiting c hc) hl) hv he)) r hτ
  refine ⟨fun hin hend => ?_, key.2⟩
  obtain ⟨ρ, s, hs, -, hsame⟩ := h.splice.exists_source_in r hτ hin
  exact hNone ρ ((key.1 hin ρ s hs hsame.1).1 hend)

/-- Boundary legs are those of the sources outside. -/
theorem isBoundaryLeg_source (b : X.Bdry) (r : Fin H'.graph.ribbons) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ((H'.strand r τ).1 ∈ O → ¬ H'.IsBoundaryLeg b r) ∧
    ((H'.strand r τ).1 ∉ O → ∀ r', ∀ s ∈ Icc (0 : ℝ) 1, H'.strand r τ = H.strand r' s →
      (H'.IsBoundaryLeg b r ↔ H.IsBoundaryLeg b r')) :=
  h.endsAt_source hH (· = .boundaryField b) nofun nofun 1 r hτ

/-- Module ribbons are those of the sources outside. -/
theorem endsAsModule_source (r : Fin H'.graph.ribbons) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ((H'.strand r τ).1 ∈ O → ¬ H'.EndsAsModule r) ∧
    ((H'.strand r τ).1 ∉ O → ∀ r', ∀ s ∈ Icc (0 : ℝ) 1, H'.strand r τ = H.strand r' s →
      (H'.EndsAsModule r ↔ H.EndsAsModule r')) :=
  h.endsAt_source hH (fun K => (∃ x, K = .boundaryVertex x) ∨ ∃ b, K = .boundaryField b)
    (by rintro (⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩)) (by rintro (⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩)) 0 r hτ

omit [IsEmpty X.Bulk] hH in
/-- A coupon which does not wait lies outside and has a copy. -/
theorem exists_copy_of_not_pending {c : Fin H.graph.coupons} (hc : ¬ IsPendingCoupon H c) :
    Disjoint (H.plaque c '' unitSquare) (closure O) ∧ ∃ c', IsCopy H' c' H c := by
  obtain ⟨U, -, hsH⟩ := h.spliceable
  rcases hsH.coupon c with hs | hd
  · exact absurd (h.waiting c hs) hc
  · exact ⟨hd, h.splice.coupon_out c hd⟩

omit [IsEmpty X.Bulk] hH in
/-- A coupon of the splice is of a fragment or is the copy of a coupon outside. -/
theorem coupon_cases (c' : Fin H'.graph.coupons) :
    (H'.HasShape c' ∧ (H'.kind c' = .vertex ∨ H'.kind c' = .edge)) ∨
      ∃ c, IsCopy H' c' H c ∧ Disjoint (H.plaque c '' unitSquare) (closure O) := by
  rcases h.splice.coupon c' with ⟨-, c₀, hc₀⟩ | ⟨hd, c₀, hc₀⟩
  · obtain ⟨hs, hk⟩ := h.fragment c₀
    exact Or.inl ⟨hc₀.hasShape hs, hc₀.kind ▸ hk⟩
  · exact Or.inr ⟨c₀, hc₀, hc₀.plaque ▸ hd⟩

omit [IsEmpty X.Bulk] in
/-- Every insertion keeps one field. -/
theorem field (b : X.Bdry) : ∃! c, H'.kind c = .boundaryField b := by
  obtain ⟨c₀, hk, huniq⟩ := hH.field b
  obtain ⟨-, c', hc'⟩ := h.exists_copy_of_not_pending (c := c₀) fun hp => by
    simpa [hk] using hp.1
  refine ⟨c', hc'.kind.trans hk, fun c'' hc'' => ?_⟩
  rcases h.coupon_cases c'' with ⟨-, e | e⟩ | ⟨c₁, h₁, -⟩
  · simp [hc''] at e
  · simp [hc''] at e
  · obtain rfl := huniq c₁ (h₁.kind.symm.trans hc'')
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨by simp, by simp⟩
    exact (H'.plaque_injective c'' c' _ h0 _ h0 (by rw [h₁.plaque, hc'.plaque])).1

/-- Outgoing ribbons keep their targets. -/
theorem target (c' : Fin H'.graph.coupons) (i : ℕ) (r : Fin H'.graph.ribbons)
    (hleg : (H'.graph.legs c' true)[i]? = some (r, false)) :
    H'.HasTarget c' i r ∨ IsEdgeBound (H'.kind c') i ∧ EndsPending H' r := by
  obtain ⟨U, hsN, hsH⟩ := h.spliceable
  have hpair : ∀ {K : CouponKind X} {j : ℕ}, ¬ IsEdgeBound K j →
      (∃ y, K = .boundaryVertex y) ∧ j = 1 ∨ ∃ b, K = .boundaryField b := fun {K j} hK => by
    by_contra hno
    push Not at hno
    exact hK ⟨fun b hb => hno.2 b hb, fun hy => hno.1 hy⟩
  have hmod : ∀ {M : Network X} (c : Fin M.graph.coupons) (x : Fin M.graph.ribbons),
      ¬ IsEdgeBound (M.kind c) i → (M.HasTarget c i x ↔ M.EndsAsModule x) := fun {M} c x hb => by
    rcases hpair hb with ⟨⟨y, hy⟩, rfl⟩ | ⟨b, hy⟩ <;> simp [HasTarget, hy]
  have hedge : ∀ {M : Network X} (c : Fin M.graph.coupons) (x : Fin M.graph.ribbons),
      IsEdgeBound (M.kind c) i → (M.HasTarget c i x ↔ M.EndsAtEdge x) := fun {M} c x hb => by
    obtain ⟨hb, hv⟩ := hb
    rcases hk : M.kind c with _ | _ | p | p | y | b
    · simp [HasTarget, hk]
    · simp [HasTarget, hk]
    · exact isEmptyElim p
    · exact isEmptyElim p
    · have hi := hv ⟨y, hk⟩
      simp [HasTarget, hk, hi]
    · exact absurd hk (hb b)
  -- the start of the ribbon lies on the coupon
  have hstart := point_mem_plaque_of_mem_legs (List.mem_of_getElem? hleg)
  by_cases hb : IsEdgeBound (H'.kind c') i
  · suffices hE : EndsAtEdgeOrPending H' r from
      hE.imp (fun he => (hedge c' r hb).2 he) fun hp => ⟨hb, hp⟩
    obtain ⟨p, hp, hp'⟩ := h.splice.exists_iff_along hsN h.isOpen (fun _ => True)
      (EndsAtEdgeOrPending H) (fun ρ u _ r' t ht hfr e => by
        obtain ⟨c, e', top, hc, hl⟩ := h.cross r' t ht (e ▸ hfr)
        exact iff_of_true trivial (hH.endsAtEdgeOrPending_of_pending (h.waiting c hc) hl)) r
    have hp1 : p := by
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
      rcases h.splice.exists_source_level r false with ⟨hin, ρ, -, hsame⟩ | ⟨hout, r', -, hsame⟩
      · exact (hp 0 h0 hin ρ 0 h0 hsame.1).1 trivial
      · refine (hp' 0 h0 hout r' 0 h0 hsame.1).1 ?_
        obtain ⟨c, hc, -⟩ : ∃ c, IsCopy H' c' H c ∧ True := by
          obtain ⟨q, hq, hqe⟩ := hstart
          obtain ⟨c, hc⟩ := h.splice.exists_copy_out (c := c') hq (by rw [hqe]; exact hout)
          exact ⟨c, hc, trivial⟩
        have hl := (hc.getElem?_eq_iff (b := (r, false)) (b₀ := (r', false)) rfl hsame.1).1 hleg
        have hbc : IsEdgeBound (H.kind c) i := hc.kind ▸ hb
        rcases hH.target c i r' hl with h' | ⟨-, h'⟩
        · exact Or.inl ((hedge c r' hbc).1 h')
        · exact Or.inr h'
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    rcases h.splice.exists_source_level r true with ⟨hin, ρ, -, hsame⟩ | ⟨hout, r', -, hsame⟩
    · obtain ⟨c₀, hk, hl⟩ := h.finish ρ (show (N.strand ρ (level true)).1 ∈ O from hsame.1 ▸ hin)
      have hpt := point_mem_plaque_of_mem_legs hl
      rw [← hsame.1] at hpt
      rcases hsN.coupon c₀ with hs | hd
      · obtain ⟨c, hc⟩ := h.splice.coupon_in c₀ hs
        exact Or.inl ⟨c, hc.kind.trans hk, hc.mem_legs hl rfl hsame.1⟩
      · exact absurd (subset_closure hin) (hd.notMem_of_mem_left hpt)
    · have hcop : ∀ c₀, (r', true) ∈ H.graph.legs c₀ false → ∃ c, IsCopy H' c H c₀ ∧
          (r, true) ∈ H'.graph.legs c false := fun c₀ hl => by
        have hpt := point_mem_plaque_of_mem_legs hl
        rw [← hsame.1] at hpt
        rcases hsH.coupon c₀ with hs | hd
        · exact absurd (hs hpt) hout
        · obtain ⟨c, hc⟩ := h.splice.coupon_out c₀ hd
          exact ⟨c, hc, hc.mem_legs hl rfl hsame.1⟩
      rcases (hp' 1 h1 hout r' 1 h1 hsame.1).2 hp1 with ⟨c₀, hk, hl⟩ | ⟨c₀, hk, hl⟩ <;>
        obtain ⟨c, hc, hl'⟩ := hcop c₀ hl
      · exact Or.inl ⟨c, hc.kind.trans hk, hl'⟩
      · exact Or.inr ⟨c, isPendingCoupon_of_isCopy hc hk, hl'⟩
  · refine Or.inl ((hmod c' r hb).2 ?_)
    rcases h.coupon_cases c' with ⟨-, e⟩ | ⟨c, hc, hd⟩
    · exfalso
      rcases hpair hb with ⟨⟨y, hy⟩, -⟩ | ⟨b, hy⟩ <;> simp [hy] at e
    have hout : (H'.strand r 0).1 ∉ O := fun hin => by
      refine hd.notMem_of_mem_left ?_ (subset_closure hin)
      rw [← hc.plaque]
      exact hstart
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    obtain ⟨hin, -⟩ | ⟨-, r', -, hsame⟩ := h.splice.exists_source_level r false
    · exact absurd hin hout
    have hl := (hc.getElem?_eq_iff (b := (r, false)) (b₀ := (r', false)) rfl hsame.1).1 hleg
    have hbc : ¬ IsEdgeBound (H.kind c) i := hc.kind ▸ hb
    rcases hH.target c i r' hl with h' | ⟨h', -⟩
    · exact ((h.endsAsModule_source hH r h0).2 hout r' 0 h0 hsame.1).2 ((hmod c r' hbc).1 h')
    · exact absurd h' hbc

/-- The free ends are the starts of the ribbons of the fields. -/
theorem free (r : Fin H'.graph.ribbons) (e : Bool) :
    H'.graph.IsFree (r, e) ↔ e = false ∧ ∃ b, H'.IsBoundaryLeg b r := by
  obtain ⟨U, hsN, hsH⟩ := h.spliceable
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  constructor
  · intro hf
    rcases h.splice.isFree_source hsN hsH hf with ⟨hin, ρ, hρ, hst⟩ | ⟨hout, r', hr', hst⟩
    · exfalso
      have hin' : (N.strand ρ (level e)).1 ∈ O := hst ▸ hin
      cases e with
      | false => exact h.start ρ hρ hin'
      | true =>
        obtain ⟨c, -, hl⟩ := h.finish ρ hin'
        exact hρ.2 c false hl
    · obtain ⟨rfl, b, hb⟩ := (hH.free r' e).1 hr'
      exact ⟨rfl, b, ((h.isBoundaryLeg_source hH b r h0).2 hout r' 0 h0 hst).2 hb⟩
  · rintro ⟨rfl, b, hb⟩
    refine ⟨H'.annular_eq r, fun c' top hl => ?_⟩
    have hpt := point_mem_plaque_of_mem_legs hl
    obtain ⟨hin, -⟩ | ⟨hout, r', -, hsame⟩ := h.splice.exists_source_level r false
    · exact (h.isBoundaryLeg_source hH b r h0).1 hin hb
    obtain ⟨q, hq, hqe⟩ := hpt
    obtain ⟨c, hc⟩ := h.splice.exists_copy_out (c := c') hq (by rw [hqe]; exact hout)
    obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hl
    have hl' := (hc.getElem?_eq_iff (b := (r, false)) (b₀ := (r', false)) rfl hsame.1).1
      (List.getElem?_eq_some_iff.2 ⟨hi, hie⟩)
    exact ((hH.free r' false).2 ⟨rfl, b, ((h.isBoundaryLeg_source hH b r h0).2 hout r' 0 h0
      hsame.1).1 hb⟩).2 c top (List.mem_of_getElem? hl')

omit [IsEmpty X.Bulk] in
/-- The splice lies in the slice. -/
theorem slice_splice (r : Fin H'.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (H'.strand r s).2 = 0 ∧ H'.framing r s = (0, 1) := by
  by_cases hin : (H'.strand r s).1 ∈ O
  · obtain ⟨ρ, t, ht, -, e, ef, -⟩ := h.splice.exists_source_in r hs hin
    exact ⟨e ▸ h.slice ρ t ht, ef.trans (h.vertical ρ t ht)⟩
  · obtain ⟨r', t, ht, -, e, ef, -⟩ := h.splice.exists_source_out r hs hin
    exact ⟨e ▸ hH.slice r' t ht, ef.trans (hH.vertical r' t ht)⟩

/-- The ribbons of the fields start at their insertions. -/
theorem leg_start (b : X.Bdry) (r : Fin H'.graph.ribbons) (hb : H'.IsBoundaryLeg b r) :
    H'.strand r 0 = (X.bdryPt b, 0) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨hin, -⟩ | ⟨hout, r', -, hsame⟩ := h.splice.exists_source_level r false
  · exact absurd hb ((h.isBoundaryLeg_source hH b r h0).1 hin)
  · exact hsame.1.trans (hH.leg_start b r'
      (((h.isBoundaryLeg_source hH b r h0).2 hout r' 0 h0 hsame.1).1 hb))

/-- After their starts the ribbons are inside the sheet. -/
theorem inside_splice (r : Fin H'.graph.ribbons) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    (H'.strand r s).1 ∈ (𝓡∂ 2).interior X.carrier := by
  have hsI : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
  by_cases hin : (H'.strand r s).1 ∈ O
  · exact h.inner (subset_closure hin)
  obtain ⟨r', t, ht, -, hsame⟩ := h.splice.exists_source_out r hsI hin
  rcases ht.1.eq_or_lt with rfl | ht0
  · by_cases hf : H.graph.IsFree (r', false)
    · obtain ⟨-, b, hb⟩ := (hH.free r' false).1 hf
      have hb' := ((h.isBoundaryLeg_source hH b r hsI).2 hin r' 0 ht hsame.1).2 hb
      have := H'.injOn_strand r hsI (left_mem_Icc.2 zero_le_one)
        ((hsame.1.trans (hH.leg_start b r' hb)).trans (h.leg_start hH b r hb').symm)
      exact absurd this hs.1.ne'
    · obtain ⟨c, q, hq, he⟩ := H.exists_plaque_eq_of_not_isFree hf
      rw [hsame.1, show H.strand r' 0 = H.strand r' (level false) from rfl, he]
      exact H.plaque_interior c q hq
  · rw [hsame.1]
    exact hH.inside r' t ⟨ht0, ht.2⟩

omit [IsEmpty X.Bulk] hH in
/-- A collar does not meet the region. -/
theorem notMem_of_depth_le {x : X.carrier} (hx : d x ≤ 1) : x ∉ closure O :=
  fun hm => (h.deep x hm).not_ge hx

/-- The boundary lines are the same in the collar. -/
theorem isOnBoundaryLine {x : X.carrier} (hx : d x ≤ 1) (hl : H.IsOnBoundaryLine x) :
    H'.IsOnBoundaryLine x := by
  have hxO : x ∉ O := fun hm => h.notMem_of_depth_le hx (subset_closure hm)
  rcases hl with ⟨r', hm, s, hs, rfl⟩ | ⟨c, hk, q, hq, rfl⟩
  · obtain ⟨r, τ, hτ, -, hsame⟩ := h.splice.ribbon_out r' s hs hxO
    have he : (H'.strand r τ).1 = (H.strand r' s).1 := congrArg Prod.fst hsame.1
    exact Or.inl ⟨r, ((h.endsAsModule_source hH r hτ).2 (he ▸ hxO) r' s hs hsame.1).2 hm,
      τ, hτ, he⟩
  · obtain ⟨-, c', hc'⟩ := h.exists_copy_of_not_pending (c := c) fun hp => by
      rcases hk with ⟨y, hy⟩ | ⟨b, hy⟩ <;> simpa [hy] using hp.1
    exact Or.inr ⟨c', hc'.kind ▸ hk, q, hq, by rw [hc'.plaque]⟩

/-- The ribbon of a field is the same in the collar. -/
theorem exists_boundaryLeg_mem {x : X.carrier} (hx : d x ≤ 1) {b : X.Bdry}
    {r' : Fin H.graph.ribbons} (hb : H.IsBoundaryLeg b r')
    (hm : x ∈ (fun s => (H.strand r' s).1) '' Icc 0 1) :
    ∃ r, H'.IsBoundaryLeg b r ∧ x ∈ (fun s => (H'.strand r s).1) '' Icc 0 1 := by
  have hxO : x ∉ O := fun h' => h.notMem_of_depth_le hx (subset_closure h')
  obtain ⟨s, hs, rfl⟩ := hm
  obtain ⟨r, τ, hτ, -, hsame⟩ := h.splice.ribbon_out r' s hs hxO
  have he : (H'.strand r τ).1 = (H.strand r' s).1 := congrArg Prod.fst hsame.1
  exact ⟨r, ((h.isBoundaryLeg_source hH b r hτ).2 (he ▸ hxO) r' s hs hsame.1).2 hb, τ, hτ, he⟩

omit hH in
/-- The shadow of the splice. -/
theorem shadow_eq : H'.shadow = N.shadow ∩ O ∪ H.shadow \ O := by
  obtain ⟨U, hsN, hsH⟩ := h.spliceable
  have hall : ∀ M : Network X, M.shadow = M.trace := fun M =>
    congrArg (_ ∪ ·) (iUnion_congr fun r => Set.ext fun x =>
      ⟨fun hx => (mem_iUnion.1 hx).elim fun _ hx => hx,
      fun hx => mem_iUnion.2 ⟨fun p => isEmptyElim p, hx⟩⟩)
  rw [hall, hall, hall, h.splice.trace_eq hsN.coupon hsH.coupon]

/-- The collar keeps the shifted boundary. -/
theorem isShiftedBoundary {π : X.carrier → X.carrier} (hsh : H.IsShiftedBoundary d π) :
    H'.IsShiftedBoundary d π := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hsh
  refine ⟨fun x hx => h.isOnBoundaryLine hH hx.le (h1 x hx), fun r hr s hs => ?_,
    fun c' hk => ?_, fun b x hx => ?_, fun x hx => ?_⟩
  · have hout : (H'.strand r s).1 ∉ O := fun hin => (h.endsAsModule_source hH r hs).1 hin hr
    obtain ⟨r', t, ht, -, hsame⟩ := h.splice.exists_source_out r hs hout
    rw [hsame.1]
    exact h2 r' (((h.endsAsModule_source hH r hs).2 hout r' t ht hsame.1).1 hr) t ht
  · rcases h.coupon_cases c' with ⟨-, e⟩ | ⟨c, hc, -⟩
    · rcases hk with ⟨y, hy⟩ | ⟨b, hy⟩ <;> simp [hy] at e
    obtain ⟨x₀, hx₀, hcr, hy⟩ := h3 c (hc.kind ▸ hk)
    exact ⟨x₀, hx₀, hc.plaque ▸ hcr, fun y hky => hc.plaque ▸ hy y (hc.kind ▸ hky)⟩
  · rcases h4 b x hx with ⟨r', hb, hm⟩ | ⟨c, hk, q, hq, rfl⟩
    · exact Or.inl (h.exists_boundaryLeg_mem hH hx.1 hb hm)
    · obtain ⟨-, c', hc'⟩ := h.exists_copy_of_not_pending (c := c) fun hp => by
        simpa [hk] using hp.1
      exact Or.inr ⟨c', hc'.kind.trans hk, q, hq, by rw [hc'.plaque]⟩
  · have hxO : x ∉ O := fun hm => h.notMem_of_depth_le hx.2 (subset_closure hm)
    rcases h5 x ⟨((h.shadow_eq ▸ hx.1).resolve_left fun hm => hxO hm.2).1, hx.2⟩ with
      hl | ⟨b, r', hb, hm⟩
    · exact Or.inl (h.isOnBoundaryLine hH hx.2 hl)
    · exact Or.inr ⟨b, h.exists_boundaryLeg_mem hH hx.2 hb hm⟩

omit [IsEmpty X.Bulk] in
/-- Waiting squares of the splice are copies of waiting squares outside. -/
theorem exists_pending_source {c' : Fin H'.graph.coupons} (hc' : IsPendingCoupon H' c') :
    ∃ c, IsPendingCoupon H c ∧ IsCopy H' c' H c ∧
      Disjoint (H.plaque c '' unitSquare) (closure O) := by
  rcases h.coupon_cases c' with ⟨hs, -⟩ | ⟨c, hc, hd⟩
  · exact absurd hs (not_hasShape_of_isPendingCoupon hc')
  · exact ⟨c, isPendingCoupon_of_isCopy' hc hc' (hH.shape c), hc, hd⟩

/-- **A substitution keeps a network nearly prescribed**, when the faces of the splice are
discs. -/
theorem isNearlyFRS {π : X.carrier → X.carrier} (hcol : IsCollar d π)
    (hsh : H.IsShiftedBoundary d π)
    (hdeep : ∀ c, IsPendingCoupon H c → ∀ q ∈ unitSquare, 1 < d (H.plaque c q))
    (hfaces : HasDiscFaces d H'.shadow) : IsNearlyFRS H' where
  shape c' := by
    rcases h.coupon_cases c' with ⟨hs, -⟩ | ⟨c, hc, -⟩
    · exact Or.inl hs
    · exact (hH.shape c).imp hc.hasShape (isPendingCoupon_of_isCopy hc)
  field := h.field hH
  target := h.target hH
  free := h.free hH
  slice r s hs := (h.slice_splice hH r hs).1
  inside r _ hs := h.inside_splice hH r hs
  vertical r s hs := (h.slice_splice hH r hs).2
  leg_start := h.leg_start hH
  decomposition := ⟨d, π, hcol, h.isShiftedBoundary hH hsh, hfaces, fun c' hc' q hq => by
    obtain ⟨c, hp, hc, -⟩ := h.exists_pending_source hH hc'
    rw [hc.plaque]
    exact hdeep c hp q hq⟩

omit [IsEmpty X.Bulk] in
/-- **A substitution has fewer waiting squares.** -/
theorem ncard_lt :
    {c | IsPendingCoupon H' c}.ncard < {c | IsPendingCoupon H c}.ncard := by
  classical
  obtain ⟨c₀, hc₀⟩ := h.exists_waiting
  choose g hg using fun c' : {c // IsPendingCoupon H' c} => h.exists_pending_source hH c'.2
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨by simp, by simp⟩
  have hinj : Function.Injective g := fun a b e => Subtype.ext
    (H'.plaque_injective a.1 b.1 _ h0 _ h0 (by rw [(hg a).2.1.plaque, (hg b).2.1.plaque, e])).1
  calc {c | IsPendingCoupon H' c}.ncard = (range g).ncard := (Nat.card_range_of_injective hinj).symm
    _ < {c | IsPendingCoupon H c}.ncard := by
      refine Set.ncard_lt_ncard ⟨range_subset_iff.2 fun a => (hg a).1, fun hall => ?_⟩
      obtain ⟨a, rfl⟩ := hall (h.waiting c₀ hc₀)
      exact (hg a).2.2.notMem_of_mem_left (mem_image_of_mem _ h0)
        (subset_closure (hc₀ (mem_image_of_mem _ h0)))

omit hH in
/-- **A filling carries the splice** when one carries `H`. -/
theorem exists_isCarried {D : Double X} {π : X.carrier → X.carrier} (hcol : IsCollar d π)
    (hn : IsNearlyFRS H') {M : DecoratedCobordism DecoratedSurface.empty D.surface}
    (hM : IsCarried D H M) : ∃ M', IsCarried D H' M' := by
  obtain ⟨U, -, hsH⟩ := h.spliceable
  have hbd : ∀ b, X.bdryPt b ∉ closure O := fun b => h.notMem_of_depth_le (by
    rw [(hcol.1.eq_zero_iff _).2 (X.bdryPt_boundary b)]
    exact zero_le_one)
  refine exists_isCarried_of_agreeOn hM isClosed_closure
    ((h.splice.agreeOn_out hsH.coupon).mono (compl_subset_compl.2 subset_closure))
    (fun r s hs => (hn.mem_region D r hs).1) (fun r s hs => (hn.mem_region D r hs).2)
    (fun b hb => ?_) (fun m hm => ?_)
    fun r s _ _ => HasSmoothFramingAt.of_vertical Filter.univ_mem fun t ht => hn.vertical r t ht.2
  · obtain ⟨r, e⟩ := b
    obtain ⟨rfl, b, hb⟩ := (hn.free r e).1 hb
    rw [show H'.strand (r, false).1 (level (r, false).2) = H'.strand r 0 from rfl,
      hn.leg_start b r hb]
    exact ⟨hbd b, by
      rw [zero_pow two_ne_zero, (D.isBoundaryDefining.eq_zero_iff _).2 (X.bdryPt_boundary b)]⟩
  · rcases D.marks_over m hm with ⟨b, -⟩ | ⟨b, hb⟩
    · exact isEmptyElim b
    · rw [← hb]
      exact hbd b

end IsSubstitutedNear

end FieldTheoryResults.RTDefect

end
