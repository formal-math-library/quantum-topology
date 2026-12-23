/-
Copies of coupons in spliced networks keep their shapes and their named legs.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Along
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Model

/-!
# Copies of coupons

## Main results

* `DefectTQFT.FRS.Network.IsCopy.legsAre`: copies have legs of the same colours.
* `DefectTQFT.FRS.Network.IsSplice.endsAt_iff`: a spliced ribbon ends at a kind of coupon and
  place where its source does.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {O U : Set X.carrier} {N N' H : Network X}

/-- Lists related leg by leg have the forms of each other. -/
theorem exists_map_of_forall₂ {α β γ : Type*} {f : α → γ} {g : β → γ} {e : Bool}
    {R : α × Bool → β × Bool → Prop} :
    ∀ {L : List (α × Bool)} {l : List β}, List.Forall₂ R L (l.map fun b => (b, e)) →
      (∀ a b, R a b → a.2 = b.2 ∧ f a.1 = g b.1) →
      ∃ l' : List α, L = l'.map (fun a => (a, e)) ∧ l'.map f = l.map g
  | [], [], _, _ => ⟨[], rfl, rfl⟩
  | a :: L, b :: l, h, hR => by
    rw [List.map_cons, List.forall₂_cons] at h
    obtain ⟨l', rfl, hl⟩ := exists_map_of_forall₂ h.2 hR
    obtain ⟨h2, h1⟩ := hR _ _ h.1
    refine ⟨a.1 :: l', ?_, by simp [hl, h1]⟩
    obtain ⟨a₁, a₂⟩ := a
    simp only at h2
    simp [h2]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

/-- **Copies have legs of the same colours** in the same order. -/
theorem IsCopy.legsAre {c : Fin H.graph.coupons} {c₀ : Fin N.graph.coupons}
    (h : IsCopy H c N c₀) {bot top : List (Fin N.graph.ribbons)} (hl : N.LegsAre c₀ bot top) :
    ∃ bot' top', H.LegsAre c bot' top' ∧
      bot'.map H.colouring.ribbon = bot.map N.colouring.ribbon ∧
      top'.map H.colouring.ribbon = top.map N.colouring.ribbon := by
  have hR : ∀ (a : Fin H.graph.ribbons × Bool) (b : Fin N.graph.ribbons × Bool),
      (a.2 = b.2 ∧ H.colouring.ribbon a.1 = N.colouring.ribbon b.1 ∧
        SameAt (H.strand a.1) (H.framing a.1) (RibbonGraphB.level a.2) (N.strand b.1)
          (N.framing b.1) (RibbonGraphB.level b.2)) →
        a.2 = b.2 ∧ H.colouring.ribbon a.1 = N.colouring.ribbon b.1 := fun a b h => ⟨h.1, h.2.1⟩
  obtain ⟨bot', e1, h1⟩ := exists_map_of_forall₂ (hl.1 ▸ h.legs false) hR
  obtain ⟨top', e2, h2⟩ := exists_map_of_forall₂ (hl.2 ▸ h.legs true) hR
  exact ⟨bot', top', ⟨e1, e2⟩, h1, h2⟩

theorem IsCopy.hasShape {c : Fin H.graph.coupons} {c₀ : Fin N.graph.coupons}
    (h : IsCopy H c N c₀) (hs : N.HasShape c₀) : H.HasShape c := by
  obtain ⟨bot, top, hl, h1, h2, h3⟩ := hs
  obtain ⟨bot', top', hl', e1, e2⟩ := h.legsAre hl
  exact ⟨bot', top', hl', h.kind ▸ e1.trans h1, h.kind ▸ e2.trans h2,
    h.kind ▸ h.coupon.trans h3⟩

theorem IsCopy.isFanOrEdge {c : Fin H.graph.coupons} {c₀ : Fin N.graph.coupons}
    (h : IsCopy H c N c₀) (hs : N.IsFanOrEdge c₀) : H.IsFanOrEdge c := by
  rcases hs with ⟨n, top, hn, hl, hm⟩ | ⟨a, b, hl, hm⟩
  · obtain ⟨bot', top', hl', e1, e2⟩ := h.legsAre hl
    obtain rfl : bot' = [] := List.map_eq_nil_iff.1 e1
    refine Or.inl ⟨n, top', ?_, hl', h.coupon.trans hm⟩
    simpa [hn] using congrArg List.length e2
  · obtain ⟨bot', top', hl', e1, e2⟩ := h.legsAre hl
    obtain rfl : top' = [] := List.map_eq_nil_iff.1 e2
    obtain ⟨a', b', rfl⟩ := List.length_eq_two.1 (by simpa using congrArg List.length e1)
    exact Or.inr ⟨a', b', hl', h.coupon.trans hm⟩

theorem IsCopy.isBoundaryFieldCoupon {c : Fin H.graph.coupons} {c₀ : Fin N.graph.coupons}
    (h : IsCopy H c N c₀) (hs : N.IsBoundaryFieldCoupon c₀) : H.IsBoundaryFieldCoupon c :=
  ⟨hs.choose, h.kind.trans hs.choose_spec.1, h.hasShape hs.choose_spec.2⟩

theorem IsCopy.isBoundaryFan {c : Fin H.graph.coupons} {c₀ : Fin N.graph.coupons}
    (h : IsCopy H c N c₀) (hs : N.IsBoundaryFan c₀) : H.IsBoundaryFan c := by
  obtain ⟨y, hk, m, m', top, hl, hm, hm', htop, hmor⟩ := hs
  obtain ⟨bot', top', hl', e1, e2⟩ := h.legsAre hl
  obtain ⟨m₁, rfl⟩ := List.length_eq_one_iff.1 (by simpa using congrArg List.length e1)
  rw [List.map_append, List.map_singleton] at e2
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.1 e2
  obtain ⟨m₂, rfl⟩ := List.length_eq_one_iff.1 (by simpa using congrArg List.length h₂)
  refine ⟨y, h.kind.trans hk, m₁, m₂, l₁, hl', ?_, ?_, fun r hr => ?_, ?_⟩
  · simpa [hm] using e1
  · simpa [hm'] using h₂
  · have hmem : H.colouring.ribbon r ∈ top.map N.colouring.ribbon :=
      h₁ ▸ List.mem_map_of_mem hr
    obtain ⟨r₀, hr₀, e⟩ := List.mem_map.1 hmem
    rw [← e, htop r₀ hr₀]
  · have hlen : l₁.length = top.length := by simpa using congrArg List.length h₁
    rw [h.coupon.trans hmor, hlen]

/-- An end is the leg of a copy at a place exactly when its source is that of the coupon. -/
theorem IsCopy.getElem?_eq_iff {c : Fin H.graph.coupons} {c₀ : Fin N.graph.coupons}
    (h : IsCopy H c N c₀) {top : Bool} {i : ℕ} {b : Fin H.graph.ribbons × Bool}
    {b₀ : Fin N.graph.ribbons × Bool} (he : b.2 = b₀.2)
    (hp : H.strand b.1 (RibbonGraphB.level b.2) = N.strand b₀.1 (RibbonGraphB.level b₀.2)) :
    (H.graph.legs c top)[i]? = some b ↔ (N.graph.legs c₀ top)[i]? = some b₀ := by
  have hl := (h.legs top).length_eq
  have key : ∀ (hi : i < (H.graph.legs c top).length) (hi' : i < (N.graph.legs c₀ top).length),
      (H.graph.legs c top)[i] = b ↔ (N.graph.legs c₀ top)[i] = b₀ := fun hi hi' => by
    obtain ⟨e1, -, hsame⟩ := (h.legs top).get hi hi'
    simp only [List.get_eq_getElem] at e1 hsame
    constructor
    · intro e
      refine Prod.ext (N.strand_injective ((N.graph.legs c₀ top)[i]).1 b₀.1
        (RibbonGraphB.level ((N.graph.legs c₀ top)[i]).2) (level_mem_Icc _)
        (RibbonGraphB.level b₀.2) (level_mem_Icc _) ?_).1
        ((e1.symm.trans (congrArg Prod.snd e)).trans he)
      rw [← hsame.1, e, hp]
    · intro e
      refine Prod.ext (H.strand_injective ((H.graph.legs c top)[i]).1 b.1
        (RibbonGraphB.level ((H.graph.legs c top)[i]).2) (level_mem_Icc _)
        (RibbonGraphB.level b.2) (level_mem_Icc _) ?_).1
        ((e1.trans (congrArg Prod.snd e)).trans he.symm)
      rw [hsame.1, e, hp]
  simp only [List.getElem?_eq_some_iff]
  exact ⟨fun ⟨hi, e⟩ => ⟨hl ▸ hi, (key hi (hl ▸ hi)).1 e⟩,
    fun ⟨hi, e⟩ => ⟨hl.symm ▸ hi, (key (hl.symm ▸ hi) hi).2 e⟩⟩

/-- **Ribbons end at coupons where their sources do.** -/
theorem IsSplice.endsAt_iff (hH : IsSplice O N N' H) (hN : N.IsSpliceable O U)
    (hN' : N'.IsSpliceable O U) (κ : CouponKind X → Prop) (i : ℕ)
    (r : Fin H.graph.ribbons) :
    ((H.strand r 1).1 ∈ O → ∀ ρ, H.strand r 1 = N.strand ρ 1 →
      ((∃ c, κ (H.kind c) ∧ (H.graph.legs c false)[i]? = some (r, true)) ↔
        ∃ c, κ (N.kind c) ∧ (N.graph.legs c false)[i]? = some (ρ, true))) ∧
    ((H.strand r 1).1 ∉ O → ∀ r', H.strand r 1 = N'.strand r' 1 →
      ((∃ c, κ (H.kind c) ∧ (H.graph.legs c false)[i]? = some (r, true)) ↔
        ∃ c, κ (N'.kind c) ∧ (N'.graph.legs c false)[i]? = some (r', true))) := by
  have hpt : ∀ {M : Network X} {c : Fin M.graph.coupons} {x : Fin M.graph.ribbons},
      (M.graph.legs c false)[i]? = some (x, true) →
        (M.strand x 1).1 ∈ M.plaque c '' RibbonGraphB.unitSquare := fun {M c x} hc =>
    point_mem_plaque_of_mem_legs (b := (x, true)) (List.mem_of_getElem? hc)
  refine ⟨fun hin ρ e => ⟨?_, ?_⟩, fun hout r' e => ⟨?_, ?_⟩⟩
  · rintro ⟨c, hk, hc⟩
    obtain ⟨q, hq, hqe⟩ := hpt hc
    obtain ⟨c₀, h⟩ := hH.exists_copy_in (c := c) hq (by rw [hqe]; exact hin)
    exact ⟨c₀, h.kind ▸ hk, (h.getElem?_eq_iff (b := (r, true)) (b₀ := (ρ, true)) rfl e).1 hc⟩
  · rintro ⟨c₀, hk, hc⟩
    have hp := hpt hc
    rw [← e] at hp
    rcases hN.coupon c₀ with hs | hd
    · obtain ⟨c, h⟩ := hH.coupon_in c₀ hs
      exact ⟨c, h.kind.symm ▸ hk, (h.getElem?_eq_iff (b := (r, true)) (b₀ := (ρ, true)) rfl e).2 hc⟩
    · exact absurd (subset_closure hin) (hd.notMem_of_mem_left hp)
  · rintro ⟨c, hk, hc⟩
    obtain ⟨q, hq, hqe⟩ := hpt hc
    obtain ⟨c₀, h⟩ := hH.exists_copy_out (c := c) hq (by rw [hqe]; exact hout)
    exact ⟨c₀, h.kind ▸ hk, (h.getElem?_eq_iff (b := (r, true)) (b₀ := (r', true)) rfl e).1 hc⟩
  · rintro ⟨c₀, hk, hc⟩
    have hp := hpt hc
    rw [← e] at hp
    rcases hN'.coupon c₀ with hs | hd
    · exact absurd (hs hp) hout
    · obtain ⟨c, h⟩ := hH.coupon_out c₀ hd
      exact ⟨c, h.kind.symm ▸ hk,
        (h.getElem?_eq_iff (b := (r, true)) (b₀ := (r', true)) rfl e).2 hc⟩

/-- **An inherited end.** Where the two networks give crossing ribbons alike a kind of coupon to
end at, every source of a spliced ribbon ends there exactly when it does. -/
theorem IsSplice.endsAt_iff_source (hH : IsSplice O N N' H) (hN : N.IsSpliceable O U)
    (hN' : N'.IsSpliceable O U) (hO : IsOpen O) (κ : CouponKind X → Prop) (i : ℕ)
    (hQ : ∀ ρ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ r', ∀ t ∈ Icc (0 : ℝ) 1,
      (N.strand ρ u).1 ∈ frontier O → N.strand ρ u = N'.strand r' t →
        ((∃ c, κ (N.kind c) ∧ (N.graph.legs c false)[i]? = some (ρ, true)) ↔
          ∃ c, κ (N'.kind c) ∧ (N'.graph.legs c false)[i]? = some (r', true)))
    (r : Fin H.graph.ribbons) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ((H.strand r τ).1 ∈ O → ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, H.strand r τ = N.strand ρ s →
      ((∃ c, κ (H.kind c) ∧ (H.graph.legs c false)[i]? = some (r, true)) ↔
        ∃ c, κ (N.kind c) ∧ (N.graph.legs c false)[i]? = some (ρ, true))) ∧
    ((H.strand r τ).1 ∉ O → ∀ r', ∀ s ∈ Icc (0 : ℝ) 1, H.strand r τ = N'.strand r' s →
      ((∃ c, κ (H.kind c) ∧ (H.graph.legs c false)[i]? = some (r, true)) ↔
        ∃ c, κ (N'.kind c) ∧ (N'.graph.legs c false)[i]? = some (r', true))) := by
  obtain ⟨p, hp, hp'⟩ := hH.exists_iff_along hN hO _ _ hQ r
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hend : (∃ c, κ (H.kind c) ∧ (H.graph.legs c false)[i]? = some (r, true)) ↔ p := by
    rcases hH.exists_source_level r true with ⟨hin, ρ, -, hsame⟩ | ⟨hout, r', -, hsame⟩
    · exact ((hH.endsAt_iff hN hN' κ i r).1 hin ρ hsame.1).trans (hp 1 h1 hin ρ 1 h1 hsame.1)
    · exact ((hH.endsAt_iff hN hN' κ i r).2 hout r' hsame.1).trans (hp' 1 h1 hout r' 1 h1 hsame.1)
  exact ⟨fun hin ρ s hs e => hend.trans (hp τ hτ hin ρ s hs e).symm,
    fun hout r' s hs e => hend.trans (hp' τ hτ hout r' s hs e).symm⟩

end DefectTQFT.FRS.Network

end
