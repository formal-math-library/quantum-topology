/-
Frames whose nodes are some of the crossings of a diagram.
-/
import Canon.Lemmas.Diagram.Layout.OfMarking

/-!
# The frame of finitely many points

Finitely many points of the parameter circles, some pairs of which are crossings, make a frame:
an arc runs from each of the points to the next one.

## Main definitions and results

* `Checks.CodeMoves.stationFrame`: the frame of finitely many points.
* `Checks.CodeMoves.inArc_stationFrame`, `samePoint_endPoint_stationFrame`: the points inside an
  arc, and its end.
-/

open Set Filter Diagram Diagram.Layout
open scoped ContDiff Topology

noncomputable section

namespace Checks.CodeMoves

variable {k : ℕ} {S C : Type}

/-- From each of finitely many points of the circles one runs to a first next one. -/
theorem exists_next [Finite S] (pt : S → CirclePoint k) (s : S) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 2 * Real.pi ∧ (∃ t, SamePoint (pt t) ((pt s).1, (pt s).2 + δ)) ∧
      ∀ θ ∈ Ioo 0 δ, ∀ t, ¬ SamePoint (pt t) ((pt s).1, (pt s).2 + θ) := by
  classical
  have := Fintype.ofFinite S
  obtain ⟨t, ht, hmin⟩ := (Finset.univ.filter fun t => (pt t).1 = (pt s).1).exists_min_image
    (fun t => toIocMod Real.two_pi_pos 0 ((pt t).2 - (pt s).2)) ⟨s, by simp⟩
  have hmem := toIocMod_mem_Ioc Real.two_pi_pos 0 ((pt t).2 - (pt s).2)
  have hq := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos 0 ((pt t).2 - (pt s).2)
  rw [zsmul_eq_mul] at hq
  refine ⟨_, hmem.1, by linarith [hmem.2], ⟨t, (Finset.mem_filter.1 ht).2,
    toIocDiv Real.two_pi_pos 0 ((pt t).2 - (pt s).2), by linarith⟩, fun θ hθ u hu => ?_⟩
  obtain ⟨hc, n, hn⟩ := hu
  have h1 := hmin u (Finset.mem_filter.2 ⟨Finset.mem_univ u, hc⟩)
  have h2 : toIocMod Real.two_pi_pos 0 ((pt u).2 - (pt s).2) = θ := by
    rw [toIocMod_eq_iff]
    exact ⟨⟨hθ.1, by linarith [hθ.2, hmem.2]⟩, n, by rw [zsmul_eq_mul]; dsimp only at hn; linarith⟩
  rw [h2] at h1
  exact h1.not_gt hθ.2

/-- **The frame of finitely many points of the circles**, some pairs of which are crossings.  An
arc runs from each point to the next, and once around each circle without points. -/
def stationFrame [Finite S] [Finite C] (pt : S → CirclePoint k)
    (hpt : ∀ s t, SamePoint (pt s) (pt t) → s = t) (ov un : C → S) (hov : Function.Injective ov)
    (hun : Function.Injective un) (hne : ∀ c c', ov c ≠ un c') (pos : C → Bool) : Frame k where
  Arc := S ⊕ {i : Fin k // ∀ s, (pt s).1 ≠ i}
  arcFintype := Fintype.ofFinite _
  comp := Sum.elim (fun s => (pt s).1) Subtype.val
  start := Sum.elim (fun s => (pt s).2) fun _ => 0
  stop := Sum.elim (fun s => (pt s).2 + (exists_next pt s).choose) fun _ => 2 * Real.pi
  start_lt_stop := by
    rintro (s | i)
    · simpa using (exists_next pt s).choose_spec.1
    · simpa using Real.pi_pos
  stop_le := by
    rintro (s | i)
    · simpa using (exists_next pt s).choose_spec.2.1
    · simp
  cover := by
    classical
    have := Fintype.ofFinite S
    rintro ⟨i, t⟩
    by_cases hi : ∀ s, (pt s).1 ≠ i
    · refine ⟨Sum.inr ⟨i, hi⟩, ⟨-toIcoDiv Real.two_pi_pos 0 t, rfl, ?_⟩, ?_⟩
      · have h1 := toIcoMod_mem_Ico Real.two_pi_pos 0 t
        have h2 := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 t
        simp only [zsmul_eq_mul, Sum.elim_inr] at h2 ⊢
        push_cast
        constructor <;> linarith [h1.1, h1.2]
      · rintro (s | j) ⟨n, hc, -⟩
        · exact absurd hc.symm (hi s)
        · exact congrArg Sum.inr (Subtype.ext hc.symm)
    push Not at hi
    obtain ⟨s₀, hs₀⟩ := hi
    obtain ⟨s, hs, hmin⟩ := (Finset.univ.filter fun s : S => (pt s).1 = i).exists_min_image
      (fun s => toIcoMod Real.two_pi_pos 0 (t - (pt s).2)) ⟨s₀, by simp [hs₀]⟩
    have hsi : (pt s).1 = i := (Finset.mem_filter.1 hs).2
    have hq := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 (t - (pt s).2)
    have hr := toIcoMod_mem_Ico Real.two_pi_pos 0 (t - (pt s).2)
    rw [zsmul_eq_mul] at hq
    have key : ∀ (u : S) (n : ℤ), i = (pt u).1 → (pt u).2 ≤ t + n * (2 * Real.pi) →
        t + n * (2 * Real.pi) < (pt u).2 + (exists_next pt u).choose → u = s := by
      intro u n hc h1 h2
      obtain ⟨-, hle, -, hfree⟩ := (exists_next pt u).choose_spec
      have h3 := hmin u (Finset.mem_filter.2 ⟨Finset.mem_univ u, hc.symm⟩)
      have h4 : toIcoMod Real.two_pi_pos 0 (t - (pt u).2) = t + n * (2 * Real.pi) - (pt u).2 := by
        rw [toIcoMod_eq_iff]
        exact ⟨⟨by linarith, by linarith⟩, -n, by rw [zsmul_eq_mul]; push_cast; ring⟩
      rw [h4] at h3
      have h5 : SamePoint (pt s) ((pt u).1, (pt u).2 + (t + n * (2 * Real.pi) - (pt u).2 -
          toIcoMod Real.two_pi_pos 0 (t - (pt s).2))) :=
        ⟨hsi.trans hc, -(n + toIcoDiv Real.two_pi_pos 0 (t - (pt s).2)), by push_cast; linarith⟩
      rcases h3.eq_or_lt with h3 | h3
      · refine (hpt s u (h5.trans ⟨rfl, 0, ?_⟩)).symm
        dsimp only
        push_cast
        linarith
      · exact absurd h5 (hfree _ ⟨by linarith, by linarith [hr.1]⟩ s)
    obtain ⟨-, -, ⟨u, hu⟩, -⟩ := (exists_next pt s).choose_spec
    have hlt : toIcoMod Real.two_pi_pos 0 (t - (pt s).2) < (exists_next pt s).choose := by
      by_contra hle
      rw [not_lt] at hle
      obtain ⟨hc, n, hn⟩ := hu
      have h3 := hmin u (Finset.mem_filter.2 ⟨Finset.mem_univ u, hc.trans hsi⟩)
      have h4 : toIcoMod Real.two_pi_pos 0 (t - (pt u).2) =
          toIcoMod Real.two_pi_pos 0 (t - (pt s).2) - (exists_next pt s).choose := by
        rw [toIcoMod_eq_iff]
        refine ⟨⟨by linarith, by linarith [hr.2, (exists_next pt s).choose_spec.1]⟩,
          toIcoDiv Real.two_pi_pos 0 (t - (pt s).2) - n, ?_⟩
        rw [zsmul_eq_mul]
        push_cast
        dsimp only at hn
        linarith
      rw [h4] at h3
      linarith [(exists_next pt s).choose_spec.1]
    refine ⟨Sum.inl s, ⟨-toIcoDiv Real.two_pi_pos 0 (t - (pt s).2), hsi.symm, ?_⟩, ?_⟩
    · simp only [Sum.elim_inl]
      push_cast
      constructor <;> linarith [hr.1]
    · rintro (u | j) ⟨n, hc, h1, h2⟩
      · exact congrArg Sum.inl (key u n hc h1 h2)
      · exact absurd (hs₀.trans hc) (j.2 s₀)
  Crossing := C
  crossingFintype := Fintype.ofFinite _
  over c := pt (ov c)
  under c := pt (un c)
  over_ne_under c h := hne c c (hpt _ _ h)
  over_eq_start c := ⟨Sum.inl (ov c), SamePoint.refl _⟩
  under_eq_start c := ⟨Sum.inl (un c), SamePoint.refl _⟩
  branch_inj c c' := ⟨fun h => hov (hpt _ _ h), fun h => hun (hpt _ _ h),
    fun h => hne _ _ (hpt _ _ h)⟩
  positive := pos
  tree := ∅

section Arcs

variable [Finite S] [Finite C] {pt : S → CirclePoint k}
  {hpt : ∀ s t, SamePoint (pt s) (pt t) → s = t} {ov un : C → S} {hov : Function.Injective ov}
  {hun : Function.Injective un} {hne : ∀ c c', ov c ≠ un c'} {pos : C → Bool}

/-- A point that follows one of the given points, with none of them between, is inside its arc. -/
theorem inArc_stationFrame {s : S} {i : Fin k} {a t : ℝ} (ha : SamePoint (pt s) (i, a))
    (hat : a < t) (hfree : ∀ u ∈ Ioc a t, ∀ s', ¬ SamePoint (pt s') (i, u)) :
    (stationFrame pt hpt ov un hov hun hne pos).InArc (Sum.inl s) (i, t) := by
  obtain ⟨hδ, -, ⟨s', hs'⟩, -⟩ := (exists_next pt s).choose_spec
  obtain ⟨hc, n, hn⟩ := ha
  have hlt : t - a < (exists_next pt s).choose := by
    by_contra hle
    rw [not_lt] at hle
    refine hfree (a + (exists_next pt s).choose) ⟨by linarith, by linarith⟩ s' (hs'.trans ?_)
    exact ⟨hc, n, by dsimp only at hn ⊢; linarith⟩
  refine ⟨hc.symm, n, ?_, ?_⟩ <;> simp only [stationFrame, Sum.elim_inl] <;>
    dsimp only at hn <;> linarith

/-- The arc from one of the given points ends at the next one. -/
theorem samePoint_endPoint_stationFrame {s s' : S} {i : Fin k} {a b : ℝ}
    (ha : SamePoint (pt s) (i, a)) (hab : a < b) (hb : SamePoint (pt s') (i, b))
    (hfree : ∀ u ∈ Ioo a b, ∀ s'', ¬ SamePoint (pt s'') (i, u)) :
    SamePoint (pt s') ((stationFrame pt hpt ov un hov hun hne pos).endPoint (Sum.inl s) true) := by
  obtain ⟨hδ, -, ⟨t, ht⟩, hno⟩ := (exists_next pt s).choose_spec
  obtain ⟨hc, n, hn⟩ := ha
  have heq : (exists_next pt s).choose = b - a := by
    rcases lt_trichotomy (exists_next pt s).choose (b - a) with h | h | h
    · refine absurd (ht.trans ?_) (hfree (a + (exists_next pt s).choose)
        ⟨by linarith, by linarith⟩ t)
      exact ⟨hc, n, by dsimp only at hn ⊢; linarith⟩
    · exact h
    · refine absurd (hb.trans ?_) (hno (b - a) ⟨by linarith, h⟩ s')
      exact ⟨hc.symm, -n, by push_cast; dsimp only at hn ⊢; linarith⟩
  refine hb.trans ⟨hc.symm, -n, ?_⟩
  simp only [Frame.endPoint, stationFrame, Sum.elim_inl, heq, if_true]
  push_cast
  dsimp only at hn
  linarith

end Arcs

end Checks.CodeMoves
