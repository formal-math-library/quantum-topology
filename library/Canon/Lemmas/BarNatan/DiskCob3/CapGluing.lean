/-
A circle that is born beside a strand and merged with it by a saddle.
-/
import Canon.Lemmas.BarNatan.DiskCob3.DiscGluing
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.Jordan.CurveTheorem

/-!
# A cap, a saddle and strips form a disc

A circle is born beside a strand and merged with it by a saddle.  The surface over the strand and
the circle consists of the cap, of the saddle, of the strips below the arcs off the saddle and of
the strip over the whole strand above them.  It is a disc.

## Main results

* `BarNatan.isDiscAlong_cancel`: this surface is a disc.
-/

open Set Metric Topology
open Jordan (IsArc)

noncomputable section

namespace BarNatan

variable {X : Type*} [TopologicalSpace X] {A : Set X} {x y : X}

/-- A vertical segment is an arc. -/
theorem isArc_vertical (x : X) {s t : ℝ} (hst : s < t) :
    IsArc ({x} ×ˢ Icc s t) (x, s) (x, t) := by
  have h := IsArc.of_Icc (X := X × ℝ) hst (γ := fun r => (x, r)) (by fun_prop)
    fun r _ r' _ h => congrArg Prod.snd h
  rwa [← singleton_prod] at h

/-- An arc at one level is an arc. -/
theorem isArc_horizontal (hA : IsArc A x y) (t : ℝ) : IsArc (A ×ˢ {t}) (x, t) (y, t) := by
  have h := hA.image (f := fun z => (z, t)) (by fun_prop) fun z _ w _ h => congrArg Prod.fst h
  rwa [← prod_singleton] at h

variable [T2Space X] {γ e₁ e₂ δ₁ δ₂ D H : Set X} {a b c d u v : X} {F Λ : Set (X × ℝ)}

/-- **A cap, a saddle and strips form a disc.**  The saddle `F` lies over `H`.  The circle is made
of the arc `e₁` on the saddle and of the arc `γ` off it, and bounds the cap `Λ`.  The strand is made
of the arc `e₂` on the saddle and of the arcs `δ₁` and `δ₂` off it. -/
theorem isDiscAlong_cancel (hγ : IsArc γ b c) (he₁ : IsArc e₁ b c) (he₂ : IsArc e₂ a d)
    (hδ₁ : IsArc δ₁ u a) (hδ₂ : IsArc δ₂ d v)
    (hF : IsDiscAlong F ({a, b, c, d} ×ˢ Icc 0 (1 / 2) ∪ (e₁ ∪ e₂) ×ˢ {1 / 2}))
    (hFH : ∀ p ∈ F, p.1 ∈ H ∧ p.2 ≤ 1 / 2) (hFe : ∀ p ∈ F, p.2 = 1 / 2 → p.1 ∈ e₁ ∪ e₂)
    (hΛ : IsDiscAlong Λ ((γ ∪ e₁) ×ˢ {1 / 2})) (hΛD : ∀ p ∈ Λ, p.1 ∈ D ∧ 1 / 2 ≤ p.2)
    (hγD : γ ∪ e₁ ⊆ D) (hD : Disjoint D (δ₁ ∪ e₂ ∪ δ₂)) (heH : e₁ ∪ e₂ ⊆ H)
    (hγH : γ ∩ H ⊆ {b, c}) (hδ₁H : δ₁ ∩ H ⊆ {a}) (hδ₂H : δ₂ ∩ H ⊆ {d}) (hδ : Disjoint δ₁ δ₂) :
    IsDiscAlong (F ∪ (Λ ∪ γ ×ˢ Icc 0 (1 / 2)) ∪ δ₁ ×ˢ Icc 0 (1 / 2) ∪ δ₂ ×ˢ Icc 0 (1 / 2) ∪
      (δ₁ ∪ e₂ ∪ δ₂) ×ˢ Icc (1 / 2) 1) ((δ₁ ∪ e₂ ∪ δ₂) ×ˢ {1}) := by
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hr : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := right_mem_Icc.2 h0.le
  have hDA : ∀ z ∈ D, z ∉ δ₁ ∪ e₂ ∪ δ₂ := fun z hz => disjoint_left.1 hD hz
  have hb : b ∈ D := hγD (.inr he₁.left_mem)
  have hc : c ∈ D := hγD (.inr he₁.right_mem)
  have ha : a ∈ δ₁ ∪ e₂ ∪ δ₂ := .inl (.inr he₂.left_mem)
  have hd : d ∈ δ₁ ∪ e₂ ∪ δ₂ := .inl (.inr he₂.right_mem)
  -- the cap and the strip below the arc of the circle off the saddle
  have k₁ : IsDiscAlong (Λ ∪ γ ×ˢ Icc 0 (1 / 2)) (e₁ ×ˢ {1 / 2} ∪ {b, c} ×ˢ Icc 0 (1 / 2)) := by
    refine (hΛ.union (isDiscAlong_strip hγ h0) (isArc_horizontal hγ (1 / 2)) ?_ ?_ ?_).mono ?_
    · exact prod_mono_left subset_union_left
    · exact fun p hp => .inl ⟨hp.1, .inr hp.2⟩
    · exact fun p hp => ⟨hp.2.1, le_antisymm hp.2.2.2 (hΛD p hp.1).2⟩
    · rintro ⟨z, t⟩ (⟨hz, ht⟩ | ⟨hz, ht⟩)
      · refine ⟨.inl ⟨.inr hz, ht⟩, fun h => h.2 ?_⟩
        obtain rfl : t = 1 / 2 := ht
        exact (hγH ⟨h.1.1, heH (.inl hz)⟩).imp (fun h => Prod.ext h rfl) fun h => Prod.ext h rfl
      · refine ⟨.inr (.inr ⟨hz, ht⟩), fun h => h.2 ?_⟩
        obtain rfl : t = 1 / 2 := h.1.2
        exact hz.imp (fun h => Prod.ext h rfl) fun h => Prod.ext h rfl
  -- the saddle
  have k₂ : IsDiscAlong (F ∪ (Λ ∪ γ ×ˢ Icc 0 (1 / 2)))
      ({a, d} ×ˢ Icc 0 (1 / 2) ∪ e₂ ×ˢ {1 / 2}) := by
    have hU : IsArc ({b} ×ˢ Icc 0 (1 / 2) ∪ e₁ ×ˢ {1 / 2} ∪ {c} ×ˢ Icc 0 (1 / 2)) (b, (0 : ℝ))
        (c, 0) := by
      refine ((isArc_vertical b h0).union (isArc_horizontal he₁ _) ?_).union
        (isArc_vertical c h0).symm ?_
      · refine Subset.antisymm (fun p hp => Prod.ext hp.1.1 hp.2.2) ?_
        rintro _ rfl
        exact ⟨⟨rfl, hr⟩, he₁.left_mem, rfl⟩
      · refine Subset.antisymm (fun p hp => Prod.ext hp.2.1 ?_) ?_
        · refine hp.1.elim (fun h => (he₁.ne ?_).elim) And.right
          exact (h.1 : p.1 = b).symm.trans hp.2.1
        · rintro _ rfl
          exact ⟨.inr ⟨he₁.right_mem, rfl⟩, rfl, hr⟩
    refine (hF.union k₁ hU ?_ ?_ ?_).mono ?_
    · rintro p ((hp | hp) | hp)
      · exact .inl ⟨.inr (.inl hp.1), hp.2⟩
      · exact .inr ⟨.inl hp.1, hp.2⟩
      · exact .inl ⟨.inr (.inr (.inl hp.1)), hp.2⟩
    · rintro p ((hp | hp) | hp)
      · exact .inr ⟨.inl hp.1, hp.2⟩
      · exact .inl hp
      · exact .inr ⟨.inr hp.1, hp.2⟩
    · rintro p ⟨hp, hp' | hp'⟩
      · have ht : p.2 = 1 / 2 := le_antisymm (hFH p hp).2 (hΛD p hp').2
        refine .inl (.inr ⟨(hFe p hp ht).resolve_right fun h => ?_, ht⟩)
        exact hDA _ (hΛD p hp').1 (.inl (.inr h))
      · exact (hγH ⟨hp'.1, (hFH p hp).1⟩).elim (fun h => .inl (.inl ⟨h, hp'.2⟩))
          fun h => .inr ⟨h, hp'.2⟩
    · have key : ∀ p : X × ℝ, p.1 ∈ δ₁ ∪ e₂ ∪ δ₂ →
          p ∉ {b} ×ˢ Icc 0 (1 / 2) ∪ e₁ ×ˢ {1 / 2} ∪ {c} ×ˢ Icc 0 (1 / 2) := by
        rintro p hp ((h | h) | h)
        · exact hDA _ hb ((h.1 : p.1 = b) ▸ hp)
        · exact hDA _ (hγD (.inr h.1)) hp
        · exact hDA _ hc ((h.1 : p.1 = c) ▸ hp)
      rintro p (hp | hp)
      · refine ⟨.inl (.inl ⟨?_, hp.2⟩), fun h => key p ?_ h.1⟩
        · exact hp.1.imp id fun h => .inr (.inr h)
        · exact hp.1.elim (fun h => h ▸ ha) fun h => (h : p.1 = d) ▸ hd
      · exact ⟨.inl (.inr ⟨.inr hp.1, hp.2⟩), fun h => key p (.inl (.inr hp.1)) h.1⟩
  -- the strips below the arcs of the strand off the saddle
  have k₃ : IsDiscAlong (F ∪ (Λ ∪ γ ×ˢ Icc 0 (1 / 2)) ∪ δ₁ ×ˢ Icc 0 (1 / 2))
      ({d} ×ˢ Icc 0 (1 / 2) ∪ (δ₁ ∪ e₂) ×ˢ {1 / 2}) := by
    refine (k₂.union (isDiscAlong_strip hδ₁ h0) (isArc_vertical a h0) ?_ ?_ ?_).mono ?_
    · exact fun p hp => .inl ⟨.inl hp.1, hp.2⟩
    · exact fun p hp => .inr ⟨.inr hp.1, hp.2⟩
    · rintro p ⟨hp | hp | hp, hp'⟩
      · exact ⟨hδ₁H ⟨hp'.1, (hFH p hp).1⟩, hp'.2⟩
      · exact (hDA _ (hΛD p hp).1 (.inl (.inl hp'.1))).elim
      · exact (hDA _ (hγD (.inl hp.1)) (.inl (.inl hp'.1))).elim
    · rintro p (hp | hp)
      · refine ⟨.inl (.inl ⟨.inr hp.1, hp.2⟩), fun h => he₂.ne ?_⟩
        exact (h.1.1 : p.1 = a).symm.trans hp.1
      · refine ⟨?_, fun h => h.2 (.inr (Prod.ext h.1.1 hp.2))⟩
        exact hp.1.elim (fun h => .inr (.inl ⟨h, .inr hp.2⟩)) fun h => .inl (.inr ⟨h, hp.2⟩)
  have k₄ : IsDiscAlong (F ∪ (Λ ∪ γ ×ˢ Icc 0 (1 / 2)) ∪ δ₁ ×ˢ Icc 0 (1 / 2) ∪ δ₂ ×ˢ Icc 0 (1 / 2))
      ((δ₁ ∪ e₂ ∪ δ₂) ×ˢ {1 / 2}) := by
    refine (k₃.union (isDiscAlong_strip hδ₂ h0) (isArc_vertical d h0) ?_ ?_ ?_).mono ?_
    · exact subset_union_left
    · exact fun p hp => .inr ⟨.inl hp.1, hp.2⟩
    · rintro p ⟨(hp | hp | hp) | hp, hp'⟩
      · exact ⟨hδ₂H ⟨hp'.1, (hFH p hp).1⟩, hp'.2⟩
      · exact (hDA _ (hΛD p hp).1 (.inr hp'.1)).elim
      · exact (hDA _ (hγD (.inl hp.1)) (.inr hp'.1)).elim
      · exact (disjoint_left.1 hδ hp.1 hp'.1).elim
    · refine fun p hp => ⟨?_, fun h => h.2 (.inr (Prod.ext h.1.1 hp.2))⟩
      exact hp.1.elim (fun h => .inl (.inr ⟨h, hp.2⟩)) fun h => .inr (.inl ⟨h, .inr hp.2⟩)
  -- the strip above the strand
  have hA : IsArc (δ₁ ∪ e₂ ∪ δ₂) u v := by
    refine (hδ₁.union he₂ ?_).union hδ₂ ?_
    · refine Subset.antisymm (fun z hz => hδ₁H ⟨hz.1, heH (.inr hz.2)⟩) ?_
      exact singleton_subset_iff.2 ⟨hδ₁.right_mem, he₂.left_mem⟩
    · refine Subset.antisymm (fun z hz => hz.1.elim (fun h => ?_) fun h => ?_) ?_
      · exact (disjoint_left.1 hδ h hz.2).elim
      · exact hδ₂H ⟨hz.2, heH (.inr h)⟩
      · exact singleton_subset_iff.2 ⟨.inr he₂.right_mem, hδ₂.left_mem⟩
  refine (k₄.union (isDiscAlong_strip hA h1) (isArc_horizontal hA (1 / 2)) subset_rfl ?_ ?_).mono ?_
  · exact fun p hp => .inl ⟨hp.1, .inl hp.2⟩
  · rintro p ⟨((hp | hp | hp) | hp) | hp, hp'⟩
    · exact ⟨hp'.1, le_antisymm (hFH p hp).2 hp'.2.1⟩
    · exact (hDA _ (hΛD p hp).1 hp'.1).elim
    · exact (hDA _ (hγD (.inl hp.1)) hp'.1).elim
    · exact ⟨hp'.1, le_antisymm hp.2.2 hp'.2.1⟩
    · exact ⟨hp'.1, le_antisymm hp.2.2 hp'.2.1⟩
  · exact fun p hp => ⟨.inr (.inl ⟨hp.1, .inr hp.2⟩), fun h => h1.ne (h.1.2.symm.trans hp.2)⟩

end BarNatan
