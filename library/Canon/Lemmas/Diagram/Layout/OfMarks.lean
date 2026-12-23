/-
Frames whose arcs run between given marks on the circles.
-/
import Canon.Lemmas.Diagram.Layout.Frame
import Canon.Lemmas.Diagram.PlaneCrossings

/-!
# Frames from marks

Finitely many marks on the parameter circles, at least one on each circle, cut the circles into
arcs.  With the crossings among the marks they make a frame without forest.

## Main definitions and results

* `Diagram.Layout.IsGap`, `Diagram.Layout.exists_isGap`: the length from one mark to the next.
* `Diagram.Layout.Frame.ofMarks`: the frame of the marks.
-/

open Set

noncomputable section

namespace Diagram.Layout

variable {n : ℕ} {M Γ : Type}

/-- From the mark `a` the circle runs over the length `δ` before it meets a mark. -/
structure IsGap (place : M → CirclePoint n) (a : M) (δ : ℝ) : Prop where
  /-- The length is positive. -/
  pos : 0 < δ
  /-- The circle runs at most once around. -/
  le : δ ≤ 2 * Real.pi
  /-- At the end there is a mark. -/
  exists_mark : ∃ b, SamePoint (place b) ((place a).1, (place a).2 + δ)
  /-- There is no mark in between. -/
  free : ∀ θ ∈ Ioo 0 δ, ∀ b, ¬ SamePoint (place b) ((place a).1, (place a).2 + θ)

/-- Every mark has a next one. -/
theorem exists_isGap [Finite M] (place : M → CirclePoint n) (a : M) : ∃ δ, IsGap place a δ := by
  let f : {b // (place b).1 = (place a).1} → ℝ := fun b =>
    toIocMod Real.two_pi_pos 0 ((place b).2 - (place a).2)
  have : Nonempty {b // (place b).1 = (place a).1} := ⟨⟨a, rfl⟩⟩
  obtain ⟨b, hb⟩ := Finite.exists_min f
  have hmem := toIocMod_mem_Ioc Real.two_pi_pos 0 ((place b).2 - (place a).2)
  refine ⟨f b, hmem.1, by simpa using hmem.2, ⟨b, b.2, ?_⟩, fun θ hθ c hc => ?_⟩
  · refine ⟨toIocDiv Real.two_pi_pos 0 ((place b).2 - (place a).2), ?_⟩
    have h := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos 0 ((place b).2 - (place a).2)
    rw [zsmul_eq_mul] at h
    simp only [f]
    linarith
  · obtain ⟨hc1, m, hm⟩ := hc
    have h : f ⟨c, hc1⟩ = θ := by
      refine (toIocMod_eq_iff Real.two_pi_pos).2
        ⟨⟨hθ.1, by linarith [hθ.2, (zero_add (2 * Real.pi)) ▸ hmem.2]⟩, m, ?_⟩
      rw [zsmul_eq_mul]
      simp only at hm ⊢
      linarith
    exact absurd (hb ⟨c, hc1⟩) (not_le.2 (h ▸ hθ.2))

namespace Frame

/-- The frame of finitely many marks on the circles: its arcs run from each mark to the next one,
its crossings are pairs of marks, and it has no forest. -/
def ofMarks [Finite M] [Finite Γ] {place : M → CirclePoint n} {gap : M → ℝ}
    (hgap : ∀ a, IsGap place a (gap a)) (hinj : ∀ a b, SamePoint (place a) (place b) → a = b)
    (hne : ∀ i, ∃ a, (place a).1 = i) {over under : Γ → M}
    (hou : Function.Injective (Sum.elim over under)) (positive : Γ → Bool) : Frame n where
  Arc := M
  arcFintype := Fintype.ofFinite _
  comp a := (place a).1
  start a := (place a).2
  stop a := (place a).2 + gap a
  start_lt_stop a := by linarith [(hgap a).pos]
  stop_le a := by linarith [(hgap a).le]
  cover := by
    rintro ⟨i, t⟩
    let f : {b // (place b).1 = i} → ℝ := fun b => toIcoMod Real.two_pi_pos 0 (t - (place b).2)
    have : Nonempty {b // (place b).1 = i} := let ⟨a, ha⟩ := hne i; ⟨⟨a, ha⟩⟩
    obtain ⟨⟨a, ha⟩, hmin⟩ := Finite.exists_min f
    have hr := toIcoMod_mem_Ico Real.two_pi_pos 0 (t - (place a).2)
    have hq := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 (t - (place a).2)
    rw [zsmul_eq_mul] at hq
    set r := toIcoMod Real.two_pi_pos 0 (t - (place a).2) with hrdef
    set q := toIcoDiv Real.two_pi_pos 0 (t - (place a).2)
    have hlt : r < gap a := by
      by_contra hle
      rw [not_lt] at hle
      obtain ⟨b, hb, m, hm⟩ := (hgap a).exists_mark
      have hmod : f ⟨b, hb.trans ha⟩ = r - gap a := by
        refine (toIcoMod_eq_iff Real.two_pi_pos).2
          ⟨⟨by linarith, by linarith [hr.2, (hgap a).pos]⟩, q - m, ?_⟩
        simp only [zsmul_eq_mul] at hm ⊢
        push_cast
        linarith
      have := hmin ⟨b, hb.trans ha⟩
      rw [hmod] at this
      have h0 : f ⟨a, ha⟩ = r := rfl
      linarith [(hgap a).pos]
    refine ⟨a, ⟨-q, ha.symm, ?_, ?_⟩, fun b hb => ?_⟩
    · push_cast
      linarith [hr.1]
    · push_cast
      linarith
    obtain ⟨m, hb1, h1, h2⟩ := hb
    simp only at hb1 h1 h2
    rcases lt_trichotomy (t + m * (2 * Real.pi) - (place b).2) r with h | h | h
    · refine absurd ?_ ((hgap a).free (r - (t + m * (2 * Real.pi) - (place b).2))
        ⟨by linarith, by linarith⟩ b)
      exact ⟨hb1.symm.trans ha.symm, q + m, by push_cast; linarith⟩
    · exact hinj b a ⟨hb1.symm.trans ha.symm, q + m, by push_cast; linarith⟩
    · refine absurd ?_ ((hgap b).free (t + m * (2 * Real.pi) - (place b).2 - r)
        ⟨by linarith, by linarith [hr.1]⟩ a)
      exact ⟨ha.trans hb1, -(q + m), by push_cast; linarith⟩
  Crossing := Γ
  crossingFintype := Fintype.ofFinite _
  over c := place (over c)
  under c := place (under c)
  over_ne_under c h := by
    have := @hou (Sum.inl c) (Sum.inr c) (hinj _ _ h)
    cases this
  over_eq_start c := ⟨over c, SamePoint.refl _⟩
  under_eq_start c := ⟨under c, SamePoint.refl _⟩
  branch_inj c c' := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact Sum.inl_injective (@hou (Sum.inl c) (Sum.inl c') (hinj _ _ h))
    · exact Sum.inr_injective (@hou (Sum.inr c) (Sum.inr c') (hinj _ _ h))
    · have := @hou (Sum.inl c) (Sum.inr c') (hinj _ _ h)
      cases this
  positive := positive
  tree := ∅

end Frame

end Diagram.Layout
