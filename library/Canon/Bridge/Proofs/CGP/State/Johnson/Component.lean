import Canon.Other.Proofs.Lemmas.Skein.RibbonDrawing.Component

/-!
# Choices at the ends of coupons

A choice at every end of a colour that is carried along crossings and extrema is constant on a
connected colour also when coupons have ends of that colour: the strands at a coupon do not meet,
so each end keeps its own choice.

## Main results

* `Canon.Skein.IsDrawing.exists_eq_constChain_of_isPreconnected`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

open SlicedTangle
open scoped Classical

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {δ : κ} {P : SpacePicture κ Coupon} {Z W : Set E3}

/-- An elementary tangle, a coupon included, carries its choices. -/
lemma exists_isSplit_of_isCarried {g : Generator κ Coupon} {a b : ℝ} (hab : a < b)
    (hP : IsElementary P a b g) (hsep : Separates P δ Z W)
    (hslab : ∀ z ∈ P.ribbonSet, z 1 ∈ Icc a b)
    {M N : List Bool} (hM : M.length = g.src.length) (hN : N.length = g.tgt.length)
    (hMN : ColourSplit.IsCarried g M N) :
    ∃ A β τ, IsSplit δ Z P.ribbonSet a b g.src g.tgt M N A β τ := by
  cases g with
  | crossing x x' o =>
    exact exists_isSplit_elementary hab hP hsep hslab (fun _ _ _ e => nomatch e) hM hN hMN
  | cup x =>
    exact exists_isSplit_elementary hab hP hsep hslab (fun _ _ _ e => nomatch e) hM hN hMN
  | cap x =>
    exact exists_isSplit_elementary hab hP hsep hslab (fun _ _ _ e => nomatch e) hM hN hMN
  | @coupon s t box =>
    obtain ⟨c, w, h, γ, -, hh, hca, hcb, -, hγ, -, -, hob, hot⟩ := hP
    have hlt : ∀ i : Fin (s.length + t.length), (Fin.append (fun _ => a) (fun _ => c 1 + h) i : ℝ) <
        Fin.append (fun _ => c 1) (fun _ => b) i := by
      refine Fin.addCases (fun i => ?_) fun j => ?_ <;> simp <;> assumption
    -- each end keeps its own choice: the strands of a coupon do not meet
    let bit : Fin (s.length + t.length) → Bool := Fin.append
      (fun i => M[(i : ℕ)]'(i.isLt.trans_eq hM.symm)) fun j => N[(j : ℕ)]'(j.isLt.trans_eq hN.symm)
    have hmeet : ∀ i j : Fin (s.length + t.length), ∀ y : ℝ,
        y ∈ Icc (Fin.append (fun _ => a) (fun _ => c 1 + h) i : ℝ)
          (Fin.append (fun _ => c 1) (fun _ => b) i) →
        y ∈ Icc (Fin.append (fun _ => a) (fun _ => c 1 + h) j : ℝ)
          (Fin.append (fun _ => c 1) (fun _ => b) j) →
        γ i y = γ j y → bit i = bit j := by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
        refine Fin.addCases (fun j => ?_) (fun j => ?_) <;> intro y hi hj e <;>
        simp only [Fin.append_left, Fin.append_right] at hi hj
      · rcases lt_trichotomy i j with hij | rfl | hij
        · exact absurd (congrArg (fun z : E3 => z 0) e) (hob i j hij y hi).ne
        · rfl
        · exact absurd (congrArg (fun z : E3 => z 0) e) (hob j i hij y hi).ne'
      · linarith [hi.2, hj.1]
      · linarith [hi.1, hj.2]
      · rcases lt_trichotomy i j with hij | rfl | hij
        · exact absurd (congrArg (fun z : E3 => z 0) e) (hot i j hij y hi).ne
        · rfl
        · exact absurd (congrArg (fun z : E3 => z 0) e) (hot j i hij y hi).ne'
    obtain ⟨A, h₁, h₂, h₃, h₄⟩ := exists_parts hγ hlt hsep bit
      fun i j _ _ y hi hj e => hmeet i j y hi hj e
    have ls : ∀ i : Fin s.length, a ∈ Icc (Fin.append (fun _ => a) (fun _ => c 1 + h)
        (Fin.castAdd t.length i) : ℝ) (Fin.append (fun _ => c 1) (fun _ => b)
        (Fin.castAdd t.length i)) := fun i => by simp [hca.le]
    have lt : ∀ j : Fin t.length, b ∈ Icc (Fin.append (fun _ => a) (fun _ => c 1 + h)
        (Fin.natAdd s.length j) : ℝ) (Fin.append (fun _ => c 1) (fun _ => b)
        (Fin.natAdd s.length j)) := fun j => by simp [hcb.le]
    have lowAll : ∀ i, a ∈ Icc (Fin.append (fun _ : Fin s.length => a) (fun _ : Fin t.length => c 1 + h) i)
        (Fin.append (fun _ : Fin s.length => c 1) (fun _ : Fin t.length => b) i) →
        ∃ k, γ (Fin.castAdd t.length k) a = γ i a := by
      refine Fin.addCases (fun i _ => ⟨i, rfl⟩) fun j hj => ?_
      simp at hj
      linarith [hj.1]
    have highAll : ∀ i, b ∈ Icc (Fin.append (fun _ : Fin s.length => a) (fun _ : Fin t.length => c 1 + h) i)
        (Fin.append (fun _ : Fin s.length => c 1) (fun _ : Fin t.length => b) i) →
        ∃ k, γ (Fin.natAdd s.length k) b = γ i b := by
      refine Fin.addCases (fun j hj => ?_) fun i _ => ⟨i, rfl⟩
      simp at hj
      linarith [hj.2]
    refine ⟨A, _, _, hslab, h₁, h₂, h₃,
      isLineOf_ofFn hγ (Fin.castAdd t.length) a ls lowAll
        (fun k k' hk => hob k k' hk a ⟨le_rfl, hca.le⟩),
      isMarked_ofFn hM fun i q => ?_,
      isLineOf_ofFn hγ (Fin.natAdd s.length) b lt highAll
        (fun k k' hk => hot k k' hk b ⟨hcb.le, le_rfl⟩),
      isMarked_ofFn hN fun i q => ?_⟩
    · refine (h₄ _ a (ls i) q).trans ?_
      simp only [bit]
      erw [Fin.append_left, Fin.append_left]
      rfl
    · refine (h₄ _ b (lt i) q).trans ?_
      simp only [bit]
      erw [Fin.append_right, Fin.append_right]
      rfl

/-- A slice carries its choices. -/
lemma exists_isSplit_slice_of_isStep {x : Slice κ Coupon} {a b : ℝ} (hab : a < b) (hP : IsSlice P x a b)
    (hsep : Separates P δ Z W)
    {S T : List Bool} (hS : S.length = x.src.length) (hST : ColourSplit.IsStep x S T) :
    ∃ A β τ, IsSplit δ Z (P.restrict {z | z 1 ∈ Icc a b}).ribbonSet a b x.src x.tgt S T A β τ := by
  obtain ⟨p, q, -, -, hpq, hwall, hl, hg, hr⟩ := hP
  obtain ⟨L, M, N, R, rfl, rfl, hL, hM, hN, hMN⟩ := hST
  have hR : R.length = x.right.length := by
    simp [Slice.src] at hS
    omega
  have slab : ∀ {U : Set E3}, (∀ z ∈ U, z 1 ∈ Icc a b) →
      ∀ z ∈ (P.restrict U).ribbonSet, z 1 ∈ Icc a b := fun hU z ⟨d, hd, e⟩ => e ▸ hU _ hd.2
  obtain ⟨A₁, β₁, τ₁, g₁⟩ := exists_isSplit_vertical hab hl (hsep.restrict _)
    (slab fun z hz => hz.1) hL
  obtain ⟨A₂, β₂, τ₂, g₂⟩ := exists_isSplit_of_isCarried hab hg (hsep.restrict _)
    (slab fun z hz => hz.1) hM hN hMN
  obtain ⟨A₃, β₃, τ₃, g₃⟩ := exists_isSplit_vertical hab hr (hsep.restrict _)
    (slab fun z hz => hz.1) hR
  have mem : ∀ {U : Set E3} {z : E3}, z ∈ (P.restrict U).ribbonSet → z ∈ P.ribbonSet ∧ z ∈ U :=
    fun ⟨d, hd, e⟩ => ⟨⟨d, hd.1, e⟩, e ▸ hd.2⟩
  have g₂₃ := g₂.beside g₃ fun z hz z' hz' e => by
    have h₁ := (mem hz).2
    have h₂ := (mem hz').2
    simp only [mem_ofPred_eq, e] at h₁ h₂
    exact h₁.2.2.trans h₂.2
  have h := g₁.beside g₂₃ fun z hz z' hz' e => by
    have h₁ := (mem hz).2
    simp only [mem_ofPred_eq, e] at h₁
    rcases hz' with hz' | hz' <;> have h₂ := (mem hz').2 <;> simp only [mem_ofPred_eq] at h₂
    · exact h₁.2.trans h₂.2.1
    · exact h₁.2.trans ((hpq _ h₁.1).trans h₂.2)
  suffices e : (P.restrict {z | z 1 ∈ Icc a b}).ribbonSet =
      (P.restrict {z | z 1 ∈ Icc a b ∧ z 0 < p (z 1)}).ribbonSet ∪
      ((P.restrict {z | z 1 ∈ Icc a b ∧ p (z 1) < z 0 ∧ z 0 < q (z 1)}).ribbonSet ∪
        (P.restrict {z | z 1 ∈ Icc a b ∧ q (z 1) < z 0}).ribbonSet) by
    rw [e]
    exact ⟨_, _, _, h⟩
  ext z
  constructor
  · rintro ⟨d, ⟨hd, hy⟩, rfl⟩
    obtain ⟨hp, hq⟩ := hwall _ (.inl ⟨d, hd, rfl⟩) hy
    rcases lt_or_gt_of_ne hp with hp | hp
    · exact .inl ⟨d, ⟨hd, hy, hp⟩, rfl⟩
    rcases lt_or_gt_of_ne hq with hq | hq
    · exact .inr (.inl ⟨d, ⟨hd, hy, hp, hq⟩, rfl⟩)
    · exact .inr (.inr ⟨d, ⟨hd, hy, hq⟩, rfl⟩)
  · rintro (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩) <;> exact ⟨d, ⟨hd.1, hd.2.1⟩, rfl⟩

/-- Choices carried along a word cut the points of `Z` in its slabs. -/
lemma exists_parts_chain (hsep : Separates P δ Z W) :
    ∀ {w : List (Slice κ Coupon)} {s t : List (TangleEnd κ)} {S : List Bool}
      {Us : List (List Bool)} {a b : ℝ}, a < b → IsWordPicture P w s a b → IsPath s w t →
      S.length = s.length → Us ∈ ColourSplit.chains δ w → ColourSplit.IsChain S w Us →
      ∃ A β T τ, IsSplit δ Z (P.restrict {z | z 1 ∈ Icc a b}).ribbonSet a b s t S T A β τ ∧
        ∀ p ∈ w.zip Us, ∀ m ∈ p.1.tgt.zip p.2, m.1.1 = δ → (A m.2).Nonempty
  | [], s, t, S, Us, a, b, hab, hw, h, hS, hU, _ => by
    obtain rfl : s = t := h
    obtain rfl : Us = [] := Finset.mem_singleton.1 hU
    obtain ⟨A, β, τ, g⟩ := exists_isSplit_vertical hab hw (hsep.restrict _)
      (fun z ⟨d, hd, e⟩ => e ▸ hd.2) hS
    exact ⟨A, β, S, τ, g, by simp⟩
  | x :: w, _, t, S, Us, a, b, hab, ⟨c, hc, hx, hw⟩, ⟨rfl, h⟩, hS, hU, hchain => by
    obtain ⟨⟨U, Us⟩, hp, rfl⟩ := Finset.mem_image.1 hU
    obtain ⟨hU, hUs⟩ := Finset.mem_product.1 hp
    obtain ⟨hstep, hchain⟩ := hchain
    obtain ⟨A₁, β₁, τ₁, g₁⟩ := exists_isSplit_slice_of_isStep hc.1 hx hsep hS hstep
    obtain ⟨A₂, β₂, T, τ₂, g₂, hall⟩ := exists_parts_chain hsep hc.2 hw h
      (ColourSplit.length_of_mem_patterns hU) hUs hchain
    have g := g₁.stack hc.1 hc.2 g₂ fun z hz => by
      constructor <;> rintro ⟨d, hd, rfl⟩ <;> refine ⟨d, ⟨hd.1, ?_⟩, rfl⟩
      exacts [⟨hz.ge, hz.le.trans hc.2.le⟩, ⟨hc.1.le.trans hz.ge, hz.le⟩]
    have e : (P.restrict {z | z 1 ∈ Icc a b}).ribbonSet =
        (P.restrict {z | z 1 ∈ Icc a c}).ribbonSet ∪ (P.restrict {z | z 1 ∈ Icc c b}).ribbonSet := by
      ext z
      constructor
      · rintro ⟨d, ⟨hd, hy⟩, rfl⟩
        rcases le_total (d.framed.proj 1) c with hle | hle
        exacts [.inl ⟨d, ⟨hd, hy.1, hle⟩, rfl⟩, .inr ⟨d, ⟨hd, hle, hy.2⟩, rfl⟩]
      · rintro (⟨d, ⟨hd, hy⟩, rfl⟩ | ⟨d, ⟨hd, hy⟩, rfl⟩)
        exacts [⟨d, ⟨hd, hy.1, hy.2.trans hc.2.le⟩, rfl⟩,
          ⟨d, ⟨hd, hc.1.le.trans hy.1, hy.2⟩, rfl⟩]
    rw [e]
    refine ⟨_, _, T, _, g, ?_⟩
    simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨fun m hm hδ => ?_, fun p hp m hm hδ => (hall p hp m hm hδ).mono subset_union_right⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    obtain ⟨hlen, hf⟩ := List.forall₂_iff_get.1 g₁.marked_top.2
    exact ⟨_, .inl ((hf i hi (hlen ▸ hi) _).2 ⟨hδ, rfl⟩)⟩

/-- **The choices carried along a drawing are constant on a connected colour.** -/
theorem IsDrawing.exists_eq_constChain_of_isPreconnected {d : SlicedTangle κ Coupon [] []} (hd : IsDrawing P d)
    (huniq : ∀ p ∈ P.ribbons, ∀ p' ∈ P.ribbons, p.framed.proj = p'.framed.proj →
      p.colour = δ → p'.colour = δ)
    (hconn : IsPreconnected (colourSet P {δ})) {Us : List (List Bool)}
    (hU : Us ∈ ColourSplit.chains δ d.slices) (hU' : ColourSplit.IsChain [] d.slices Us) :
    ∃ b, Us = ColourSplit.constChain δ b d.slices := by
  obtain ⟨hcube, hword, harcs⟩ := hd
  have hsep : Separates P δ (colourSet P {δ}) (colourSet P {δ}ᶜ) := by
    refine ⟨isClosed_colourSet harcs _, isClosed_colourSet harcs _, ?_,
      fun p hp h => ⟨p, ⟨hp, h⟩, rfl⟩, fun p hp h => ⟨p, ⟨hp, h⟩, rfl⟩⟩
    rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨hp, hc⟩, rfl⟩ ⟨p', ⟨hp', hc'⟩, e⟩
    exact hc' (huniq p hp p' hp' e.symm hc)
  obtain ⟨A, β, T, τ, g, hall⟩ :=
    exists_parts_chain hsep (by norm_num) hword d.isPath rfl hU hU'
  obtain ⟨b, hb⟩ : ∃ b, A (!b) = ∅ := by
    by_contra hne
    push Not at hne
    obtain ⟨z, hz⟩ : (A true).Nonempty := hne false
    obtain ⟨z', hz'⟩ : (A false).Nonempty := hne true
    have hsub : colourSet P {δ} ⊆ A true ∪ A false := by
      rw [g.union]
      rintro _ ⟨p, ⟨hp, hc⟩, rfl⟩
      exact ⟨⟨p, ⟨hp, hc⟩, rfl⟩,
        p, ⟨hp, abs_le.1 (hcube _ (.inl ⟨p, hp, rfl⟩)).2.1⟩, rfl⟩
    obtain ⟨y, -, hy₁, hy₂⟩ := isPreconnected_closed_iff.1 hconn (A true) (A false) (g.closed _)
      (g.closed _) hsub ⟨z, (g.subset _ hz).1, hz⟩ ⟨z', (g.subset _ hz').1, hz'⟩
    exact Set.disjoint_left.1 g.disjoint hy₁ hy₂
  refine ⟨b, ?_⟩
  clear hword hU' g
  suffices h : ∀ w, ∀ Us ∈ ColourSplit.chains δ w,
      (∀ p ∈ w.zip Us, ∀ m ∈ p.1.tgt.zip p.2, m.1.1 = δ → (A m.2).Nonempty) →
      Us = ColourSplit.constChain δ b w from h _ _ hU hall
  intro w
  induction w with
  | nil => exact fun Us hU _ => Finset.mem_singleton.1 hU
  | cons x w ih =>
    intro Us hU hall
    obtain ⟨⟨U, Us⟩, hp, rfl⟩ := Finset.mem_image.1 hU
    obtain ⟨hU, hUs⟩ := Finset.mem_product.1 hp
    simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at hall
    show U :: Us = ColourSplit.constPattern δ b x.tgt :: ColourSplit.constChain δ b w
    rw [← ih Us hUs hall.2, ← eq_constPattern hU fun m hm hδ => ?_]
    rcases hm' : m.2 <;> rcases b <;> first | rfl |
      exact absurd (hall.1 m hm hδ) (by rw [hm']; exact fun h => h.ne_empty hb)

end Canon.Skein

end
