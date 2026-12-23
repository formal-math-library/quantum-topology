/-
Networks spliced from two networks along a frontier.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Basic
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Source

/-!
# Spliced networks

A splice of two networks along the frontier of `O` consists of the coupons and ribbon points of
the first inside `O` and of those of the second outside.

## Main definitions

* `DefectTQFT.FRS.Network.IsCopy`: copies of coupons with their legs.
* `DefectTQFT.FRS.Network.IsSplice`: spliced networks.

## Main results

* `DefectTQFT.FRS.Network.IsSplice.agreeOn_in`, `DefectTQFT.FRS.Network.IsSplice.agreeOn_out`:
  it agrees with the first network over `O` and with the second elsewhere.
* `DefectTQFT.FRS.Network.IsSplice.trace_eq`: its points.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- The coupon `c` of `H` is a copy of the coupon `c₀` of `N`: it has its square, kind and
morphism, and legs of the same colours attached in the same way. -/
structure IsCopy (H : Network X) (c : Fin H.graph.coupons) (N : Network X)
    (c₀ : Fin N.graph.coupons) : Prop where
  plaque : H.plaque c = N.plaque c₀
  kind : H.kind c = N.kind c₀
  coupon : Arrow.mk (H.colouring.coupon c) = Arrow.mk (N.colouring.coupon c₀)
  legs : ∀ top, List.Forall₂ (fun b b₀ => b.2 = b₀.2 ∧
    H.colouring.ribbon b.1 = N.colouring.ribbon b₀.1 ∧
    SameAt (H.strand b.1) (H.framing b.1) (RibbonGraphB.level b.2) (N.strand b₀.1)
      (N.framing b₀.1) (RibbonGraphB.level b₀.2))
    (H.graph.legs c top) (N.graph.legs c₀ top)

/-- The network `H` has the coupons and ribbon points of `N` inside `O` and those of `N'`
outside. -/
structure IsSplice (O : Set X.carrier) (N N' H : Network X) : Prop where
  coupon : ∀ c, (H.plaque c '' RibbonGraphB.unitSquare ⊆ O ∧ ∃ c₀, IsCopy H c N c₀) ∨
    (Disjoint (H.plaque c '' RibbonGraphB.unitSquare) (closure O) ∧ ∃ c₀, IsCopy H c N' c₀)
  coupon_in : ∀ c₀, N.plaque c₀ '' RibbonGraphB.unitSquare ⊆ O → ∃ c, IsCopy H c N c₀
  coupon_out : ∀ c₀, Disjoint (N'.plaque c₀ '' RibbonGraphB.unitSquare) (closure O) →
    ∃ c, IsCopy H c N' c₀
  ribbon : ∀ r, (∃ ρ, N.outsideTimes O ρ = ∅ ∧ H.strand r = N.strand ρ ∧
      H.framing r = N.framing ρ ∧ H.colouring.ribbon r = N.colouring.ribbon ρ) ∨
    ∃ r' a b σ, H.colouring.ribbon r = N'.colouring.ribbon r' ∧
      IsSplicedStrand N N' O r' (H.strand r) (H.framing r) a b σ
  ribbon_in : ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand ρ s).1 ∈ O →
    ∃ r, ∃ τ ∈ Icc (0 : ℝ) 1, H.colouring.ribbon r = N.colouring.ribbon ρ ∧
      SameAt (H.strand r) (H.framing r) τ (N.strand ρ) (N.framing ρ) s
  ribbon_out : ∀ r', ∀ s ∈ Icc (0 : ℝ) 1, (N'.strand r' s).1 ∉ O →
    ∃ r, ∃ τ ∈ Icc (0 : ℝ) 1, H.colouring.ribbon r = N'.colouring.ribbon r' ∧
      SameAt (H.strand r) (H.framing r) τ (N'.strand r') (N'.framing r') s

variable {h : X.carrier → ℝ} {O : Set X.carrier} {N N' H : Network X}

/-- The element of a strand figure at a time, read at a time of one point, direction and
framing. -/
theorem mem_strandFigure_of_sameAt {M₁ M₂ : Network X} {r : Fin M₁.graph.ribbons}
    {r₂ : Fin M₂.graph.ribbons} {τ s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hsame : SameAt (M₁.strand r) (M₁.framing r) τ (M₂.strand r₂) (M₂.framing r₂) s)
    (hcol : M₁.colouring.ribbon r = M₂.colouring.ribbon r₂)
    (ht : (M₁.strand r τ).2 ^ 2 < h (M₁.strand r τ).1) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (⟨M₁.strand r τ, a • curveVelocity (M₁.strand r) τ,
      b • M₁.framing r τ + c • curveVelocity (M₁.strand r) τ, M₁.colouring.ribbon r⟩ :
        Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
          TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ∈ M₂.strandFigure h := by
  obtain ⟨ep, ef, x, hx, ev⟩ := hsame
  refine ⟨r₂, s, hs, by rw [← ep]; exact ht, a * x, mul_pos ha hx, b, hb, c * x, ?_⟩
  rw [hcol, ef, ev, smul_smul, smul_smul]
  rw [ep]

theorem IsSplice.exists_source_in (hH : IsSplice O N N' H) (r : Fin H.graph.ribbons) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hin : (H.strand r τ).1 ∈ O) :
    ∃ ρ, ∃ s ∈ Icc (0 : ℝ) 1, H.colouring.ribbon r = N.colouring.ribbon ρ ∧
      SameAt (H.strand r) (H.framing r) τ (N.strand ρ) (N.framing ρ) s := by
  rcases hH.ribbon r with ⟨ρ, -, e1, e2, ecol⟩ | ⟨r', a, b, σ, ecol, hs⟩
  · exact ⟨ρ, τ, hτ, ecol, by rw [e1, e2]; exact (N.isFramedCurve ρ).sameAt_refl τ⟩
  · obtain ⟨ρ, s, hs', -, hcol, hsame, -⟩ := hs.exists_inside hτ hin
    exact ⟨ρ, s, hs', ecol.trans hcol.symm, hsame⟩

theorem IsSplice.exists_source_out (hH : IsSplice O N N' H) (r : Fin H.graph.ribbons) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hout : (H.strand r τ).1 ∉ O) :
    ∃ r', ∃ s ∈ Icc (0 : ℝ) 1, H.colouring.ribbon r = N'.colouring.ribbon r' ∧
      SameAt (H.strand r) (H.framing r) τ (N'.strand r') (N'.framing r') s := by
  rcases hH.ribbon r with ⟨ρ, hT, e1, -, -⟩ | ⟨r', a, b, σ, ecol, hs⟩
  · refine absurd (show τ ∈ N.outsideTimes O ρ from ⟨hτ, e1 ▸ hout⟩) ?_
    rw [hT]
    exact id
  · have hm := (hs.outside τ hτ).1 hout
    exact ⟨r', σ τ, (hs.mem_outsideTimes hm).1, ecol, hs.same τ hm⟩

/-- A point of a coupon inside lies on a coupon of the first network. -/
theorem IsSplice.exists_copy_in (hH : IsSplice O N N' H) {c : Fin H.graph.coupons} {q : ℝ × ℝ}
    (hq : q ∈ RibbonGraphB.unitSquare) (hin : H.plaque c q ∈ O) : ∃ c₀, IsCopy H c N c₀ := by
  rcases hH.coupon c with ⟨-, h⟩ | ⟨hd, -⟩
  · exact h
  · exact absurd (subset_closure hin) (hd.notMem_of_mem_left (mem_image_of_mem _ hq))

/-- A point of a coupon outside lies on a coupon of the second network. -/
theorem IsSplice.exists_copy_out (hH : IsSplice O N N' H) {c : Fin H.graph.coupons} {q : ℝ × ℝ}
    (hq : q ∈ RibbonGraphB.unitSquare) (hout : H.plaque c q ∉ O) : ∃ c₀, IsCopy H c N' c₀ := by
  rcases hH.coupon c with ⟨hs, -⟩ | ⟨-, h⟩
  · exact absurd (hs (mem_image_of_mem _ hq)) hout
  · exact h

/-- **A splice agrees with the first network over `O`.** -/
theorem IsSplice.agreeOn_in (hH : IsSplice O N N' H) (hN : ∀ c,
    N.plaque c '' RibbonGraphB.unitSquare ⊆ O ∨
      Disjoint (N.plaque c '' RibbonGraphB.unitSquare) (closure O)) :
    AgreeOn h H N O := by
  refine ⟨Set.ext fun z => ⟨?_, ?_⟩, Set.ext fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨r, τ, hτ, ht, a, ha, b, hb, c, rfl⟩, hin⟩
    obtain ⟨ρ, s, hs, hcol, hsame⟩ := hH.exists_source_in r hτ hin
    exact ⟨mem_strandFigure_of_sameAt hs hsame hcol ht ha hb, hin⟩
  · rintro ⟨⟨ρ, s, hs, ht, a, ha, b, hb, c, rfl⟩, hin⟩
    obtain ⟨r, τ, hτ, hcol, hsame⟩ := hH.ribbon_in ρ s hs hin
    exact ⟨mem_strandFigure_of_sameAt hτ hsame.symm hcol.symm ht ha hb, hin⟩
  · rintro ⟨⟨c, hc, hsame⟩, q, hq⟩
    obtain ⟨σ, hσ, -⟩ := id hsame
    obtain ⟨c₀, hcopy⟩ := hH.exists_copy_in (c := c) (σ q).2 (by rw [hσ] at hq; exact hq)
    exact ⟨⟨c₀, hc.trans hcopy.coupon, hcopy.plaque ▸ hsame⟩, q, hq⟩
  · rintro ⟨⟨c₀, hc, hsame⟩, q, hq⟩
    obtain ⟨σ, hσ, -⟩ := id hsame
    rw [hσ] at hq
    rcases hN c₀ with hsub | hd
    · obtain ⟨c, hcopy⟩ := hH.coupon_in c₀ hsub
      refine ⟨⟨c, hc.trans hcopy.coupon.symm, hcopy.plaque.symm ▸ hsame⟩, q, ?_⟩
      rw [hσ]
      exact hq
    · exact absurd (subset_closure hq) (hd.notMem_of_mem_left (mem_image_of_mem _ (σ q).2))

/-- **A splice agrees with the second network outside `O`.** -/
theorem IsSplice.agreeOn_out (hH : IsSplice O N N' H) (hN' : ∀ c,
    N'.plaque c '' RibbonGraphB.unitSquare ⊆ O ∨
      Disjoint (N'.plaque c '' RibbonGraphB.unitSquare) (closure O)) :
    AgreeOn h H N' Oᶜ := by
  refine ⟨Set.ext fun z => ⟨?_, ?_⟩, Set.ext fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨r, τ, hτ, ht, a, ha, b, hb, c, rfl⟩, hout⟩
    obtain ⟨r', s, hs, hcol, hsame⟩ := hH.exists_source_out r hτ hout
    exact ⟨mem_strandFigure_of_sameAt hs hsame hcol ht ha hb, hout⟩
  · rintro ⟨⟨r', s, hs, ht, a, ha, b, hb, c, rfl⟩, hout⟩
    obtain ⟨r, τ, hτ, hcol, hsame⟩ := hH.ribbon_out r' s hs hout
    exact ⟨mem_strandFigure_of_sameAt hτ hsame.symm hcol.symm ht ha hb, hout⟩
  · rintro ⟨⟨c, hc, hsame⟩, q, hq⟩
    obtain ⟨σ, hσ, -⟩ := id hsame
    obtain ⟨c₀, hcopy⟩ := hH.exists_copy_out (c := c) (σ q).2 (by rw [hσ] at hq; exact hq)
    exact ⟨⟨c₀, hc.trans hcopy.coupon, hcopy.plaque ▸ hsame⟩, q, hq⟩
  · rintro ⟨⟨c₀, hc, hsame⟩, q, hq⟩
    obtain ⟨σ, hσ, -⟩ := id hsame
    rw [hσ] at hq
    rcases hN' c₀ with hsub | hd
    · exact absurd (hsub (mem_image_of_mem _ (σ q).2)) hq
    · obtain ⟨c, hcopy⟩ := hH.coupon_out c₀ hd
      refine ⟨⟨c, hc.trans hcopy.coupon.symm, hcopy.plaque.symm ▸ hsame⟩, q, ?_⟩
      rw [hσ]
      exact hq

/-- **The points of a splice.** -/
theorem IsSplice.trace_eq (hH : IsSplice O N N' H)
    (hN : ∀ c, N.plaque c '' RibbonGraphB.unitSquare ⊆ O ∨
      Disjoint (N.plaque c '' RibbonGraphB.unitSquare) (closure O))
    (hN' : ∀ c, N'.plaque c '' RibbonGraphB.unitSquare ⊆ O ∨
      Disjoint (N'.plaque c '' RibbonGraphB.unitSquare) (closure O)) :
    H.trace = N.trace ∩ O ∪ N'.trace \ O := by
  apply Subset.antisymm
  · intro x hx
    by_cases hO : x ∈ O
    · left
      refine ⟨?_, hO⟩
      rcases hx with hx | hx
      · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx
        obtain ⟨c₀, hc⟩ := hH.exists_copy_in hq hO
        exact Or.inl (mem_iUnion.2 ⟨c₀, q, hq, by rw [hc.plaque]⟩)
      · obtain ⟨r, τ, hτ, rfl⟩ := mem_iUnion.1 hx
        obtain ⟨ρ, s, hs, -, hsame⟩ := hH.exists_source_in r hτ hO
        exact Or.inr (mem_iUnion.2 ⟨ρ, s, hs, congrArg Prod.fst hsame.1.symm⟩)
    · right
      refine ⟨?_, hO⟩
      rcases hx with hx | hx
      · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx
        obtain ⟨c₀, hc⟩ := hH.exists_copy_out hq hO
        exact Or.inl (mem_iUnion.2 ⟨c₀, q, hq, by rw [hc.plaque]⟩)
      · obtain ⟨r, τ, hτ, rfl⟩ := mem_iUnion.1 hx
        obtain ⟨r', s, hs, -, hsame⟩ := hH.exists_source_out r hτ hO
        exact Or.inr (mem_iUnion.2 ⟨r', s, hs, congrArg Prod.fst hsame.1.symm⟩)
  · rintro x (⟨hx, hO⟩ | ⟨hx, hO⟩)
    · rcases hx with hx | hx
      · obtain ⟨c₀, q, hq, rfl⟩ := mem_iUnion.1 hx
        rcases hN c₀ with hsub | hd
        · obtain ⟨c, hc⟩ := hH.coupon_in c₀ hsub
          exact Or.inl (mem_iUnion.2 ⟨c, q, hq, by rw [hc.plaque]⟩)
        · exact absurd (subset_closure hO) (hd.notMem_of_mem_left (mem_image_of_mem _ hq))
      · obtain ⟨ρ, s, hs, rfl⟩ := mem_iUnion.1 hx
        obtain ⟨r, τ, hτ, -, hsame⟩ := hH.ribbon_in ρ s hs hO
        exact Or.inr (mem_iUnion.2 ⟨r, τ, hτ, congrArg Prod.fst hsame.1⟩)
    · rcases hx with hx | hx
      · obtain ⟨c₀, q, hq, rfl⟩ := mem_iUnion.1 hx
        rcases hN' c₀ with hsub | hd
        · exact absurd (hsub (mem_image_of_mem _ hq)) hO
        · obtain ⟨c, hc⟩ := hH.coupon_out c₀ hd
          exact Or.inl (mem_iUnion.2 ⟨c, q, hq, by rw [hc.plaque]⟩)
      · obtain ⟨r', s, hs, rfl⟩ := mem_iUnion.1 hx
        obtain ⟨r, τ, hτ, -, hsame⟩ := hH.ribbon_out r' s hs hO
        exact Or.inr (mem_iUnion.2 ⟨r, τ, hτ, congrArg Prod.fst hsame.1⟩)

end DefectTQFT.FRS.Network

end
