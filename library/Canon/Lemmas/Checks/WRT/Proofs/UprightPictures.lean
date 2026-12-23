/-
Rectangles with upright ends as flat pictures of drawings.
-/
import Canon.Lemmas.Checks.WRT.Proofs.CutCurves
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.Drawings
import Canon.Lemmas.Skein.Relative.OffCocores
import Canon.Lemmas.Skein.RelFibred.CoreMatching

/-!
# Pictures with upright ends

Disjoint rectangles in the strip of the levels from `-24` to `24`, which join the strands of two
cables and whose ends are upright up to the levels `-2` and `9`, are a flat picture: cut at these
levels their middle lines are a drawing of the matching of the strands.

## Main definitions

* `Checks.ColouredGraphs.IsUprightPicture`

## Main results

* `Checks.ColouredGraphs.IsUprightPicture.isFlatPicture`
-/

noncomputable section

open Function Set GilmerMasbaum FurtherTheorems.GraphLikeBasis
open Canon (PlanarMatching)
open Canon.Skein (IsArcSystem curveFrom exists_isArcSystem_of_curves)
open Skein (IsRelLinkParam arcSet bandRect bandSet endFlip endFlip_mem endGerm)
open scoped Manifold ContDiff

namespace Checks.ColouredGraphs

variable {n m : ℕ} {D : PlanarMatching n n} {a : Fin m → ℝ × ℝ → ℝ × ℝ}
  {E : Fin n ⊕ Fin n ≃ Fin m × Bool} {δ : ℝ} {ℓ u : ℝ → ℝ}

/-- The point across the strand `z` at the parameter `t`, in the depth `s`, where the levels are
`ℓ s` below and `u s` above. -/
def endPlace (ℓ u : ℝ → ℝ) (z : Fin n ⊕ Fin n) (s t : ℝ) : ℝ × ℝ :=
  z.elim (fun i => (strandPlace n i t, ℓ s)) fun i => (strandPlace n i (-t), u s)

/-- The rectangles `a` with the ends `E` join the strands as the matching `D` does, and they are
upright up to the depth `δ` with the levels `ℓ` and `u`. -/
structure IsUprightPicture (D : PlanarMatching n n) (a : Fin m → ℝ × ℝ → ℝ × ℝ)
    (E : Fin n ⊕ Fin n ≃ Fin m × Bool) (δ : ℝ) (ℓ u : ℝ → ℝ) : Prop where
  /-- The rectangles are a relative framed link of the strip. -/
  param : IsRelLinkParam 𝓘(ℝ, ℝ × ℝ) pictureRegion (pictureEnd n n) (fun i : Fin 0 => i.elim0) a
  /-- The ends of a rectangle are at partners. -/
  partner : ∀ z, E (D.partner z) = ((E z).1, !(E z).2)
  /-- The depth is positive. -/
  pos : 0 < δ
  /-- The depth is less than half of the length. -/
  lt_half : δ < 1 / 2
  /-- The levels go up below. -/
  lower : ContinuousOn ℓ (Icc 0 δ) ∧ StrictMonoOn ℓ (Icc 0 δ)
  /-- The levels go down above. -/
  upper : ContinuousOn u (Icc 0 δ) ∧ StrictAntiOn u (Icc 0 δ)
  /-- The speed is one near the edges. -/
  edges : ∃ ε > 0, ∀ s ∈ Icc 0 ε, ℓ s = -24 + s ∧ u s = 24 - s
  /-- The ends are upright. -/
  ends : ∀ z, ∀ s ∈ Icc 0 δ, ∀ t ∈ Icc (-1 : ℝ) 1,
    endGerm (a (E z).1) (E z).2 (s, t) = endPlace ℓ u z s t
  /-- The rectangles lie over the interval. -/
  over_interval : ∀ j, ∀ p ∈ bandRect, |(a j p).1 - 3| < 3 / 2
  /-- The middle parts of the rectangles are at the levels of a drawing. -/
  middle : ∀ j, ∀ p ∈ Icc δ (1 - δ) ×ˢ Icc (-1 : ℝ) 1, (a j p).2 ∈ Ioo (-2 : ℝ) 9

/-- The middle lines of the rectangles `a`, cut at the levels `-2` and `9`. -/
def cutLines (a : Fin m → ℝ × ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  (⋃ j, (fun s => a j (s, 0)) '' Ioo 0 1) ∩ {p | p.2 ∈ Icc (-2 : ℝ) 9}

namespace IsUprightPicture

variable (h : IsUprightPicture D a E δ ℓ u)
include h

/-- A point of a rectangle is in the middle or near one of the ends. -/
theorem mem_or_exists (j : Fin m) {q : ℝ × ℝ} (hq : q ∈ bandRect) :
    q.1 ∈ Icc δ (1 - δ) ∨ ∃ z : Fin n ⊕ Fin n, ∃ s ∈ Ico 0 δ, ∃ t ∈ Icc (-1 : ℝ) 1,
      (q.2 = 0 → t = 0) ∧ (0 < s → q.1 ∈ Ioo (0 : ℝ) 1) ∧ a j q = endPlace ℓ u z s t := by
  have hδ := h.lt_half
  have key : ∀ e, ∀ s ∈ Ico 0 δ, ∀ t ∈ Icc (-1 : ℝ) 1, (q.2 = 0 → t = 0) →
      (0 < s → q.1 ∈ Ioo (0 : ℝ) 1) → a j q = endGerm (a j) e (s, t) →
      ∃ z : Fin n ⊕ Fin n, ∃ s ∈ Ico 0 δ, ∃ t ∈ Icc (-1 : ℝ) 1, (q.2 = 0 → t = 0) ∧
        (0 < s → q.1 ∈ Ioo (0 : ℝ) 1) ∧ a j q = endPlace ℓ u z s t :=
      fun e s hs t ht h0 h1 hjq => by
    have hz : E (E.symm (j, e)) = (j, e) := E.apply_symm_apply _
    refine ⟨E.symm (j, e), s, hs, t, ht, h0, h1, ?_⟩
    rw [← h.ends _ s ⟨hs.1, hs.2.le⟩ t ht, hz]
    exact hjq
  obtain ⟨⟨h0, h1⟩, h2⟩ := hq
  rcases lt_or_ge q.1 δ with h3 | h3
  · refine Or.inr (key false q.1 ⟨h0, h3⟩ (-q.2) ⟨by linarith [h2.2], by linarith [h2.1]⟩
      (fun h => by rw [h, neg_zero]) (fun h => ⟨h, by linarith⟩) ?_)
    rw [Skein.endGerm_false, neg_neg]
  rcases lt_or_ge (1 - δ) q.1 with h4 | h4
  · refine Or.inr (key true (1 - q.1) ⟨by linarith, by linarith⟩ q.2 h2 id
      (fun h => ⟨by linarith, by linarith⟩) ?_)
    rw [Skein.endGerm_true, sub_sub_cancel]
  · exact Or.inl ⟨h3, h4⟩

/-- The points near the ends are in the rectangles. -/
theorem exists_eq_endPlace (z : Fin n ⊕ Fin n) {s t : ℝ} (hs : s ∈ Icc 0 δ)
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    ∃ j, ∃ q ∈ bandRect, (t = 0 → q.2 = 0) ∧ (s = δ → q.1 ∈ Icc δ (1 - δ)) ∧
      (0 < s → q.1 ∈ Ioo (0 : ℝ) 1) ∧ a j q = endPlace ℓ u z s t := by
  have hδ := h.lt_half
  rw [← h.ends z s hs t ht, Skein.endGerm_apply]
  refine ⟨_, _, endFlip_mem ⟨⟨hs.1, by linarith [hs.2]⟩, ht⟩, ?_, ?_, ?_, rfl⟩ <;>
    rcases (E z).2 with _ | _ <;> simp only [endFlip, if_true, Bool.false_eq_true, if_false] <;>
    intro h0
  · rw [h0, neg_zero]
  · exact h0
  · constructor <;> linarith
  · constructor <;> linarith
  · constructor <;> linarith [hs.2]
  · constructor <;> linarith [hs.2]

theorem levels : ℓ 0 = -24 ∧ u 0 = 24 := by
  obtain ⟨ε, hε, he⟩ := h.edges
  have := he 0 ⟨le_rfl, hε.le⟩
  rwa [add_zero, sub_zero] at this

/-- The levels of the middle begin at the depth `δ`. -/
theorem level_mem (i : Fin n) : ℓ δ ∈ Ioo (-2 : ℝ) 9 ∧ u δ ∈ Ioo (-2 : ℝ) 9 := by
  have key : ∀ z : Fin n ⊕ Fin n, (endPlace ℓ u z δ 0).2 ∈ Ioo (-2 : ℝ) 9 := fun z => by
    obtain ⟨j, q, hq, -, h1, -, h2⟩ := h.exists_eq_endPlace z (s := δ) (t := 0) ⟨h.pos.le, le_rfl⟩
      (by norm_num)
    rw [← h2]
    exact h.middle j q ⟨h1 rfl, hq.2⟩
  exact ⟨key (.inl i), key (.inr i)⟩

/-- The levels below are taken at a depth. -/
theorem exists_lower (i : Fin n) {v : ℝ} (hv : v ∈ Icc (-24 : ℝ) (-2)) : ∃ s ∈ Ico 0 δ, ℓ s = v := by
  obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc h.pos.le h.lower.1
    (show v ∈ Icc (ℓ 0) (ℓ δ) from ⟨h.levels.1 ▸ hv.1, hv.2.trans (h.level_mem i).1.1.le⟩)
  refine ⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 ?_⟩, rfl⟩
  rintro rfl
  exact hv.2.not_gt (h.level_mem i).1.1

/-- The levels above are taken at a depth. -/
theorem exists_upper (i : Fin n) {v : ℝ} (hv : v ∈ Icc (9 : ℝ) 24) : ∃ s ∈ Ico 0 δ, u s = v := by
  obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc' h.pos.le h.upper.1
    (show v ∈ Icc (u δ) (u 0) from ⟨(h.level_mem i).2.2.le.trans hv.1, h.levels.2 ▸ hv.2⟩)
  refine ⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 ?_⟩, rfl⟩
  rintro rfl
  exact hv.1.not_gt (h.level_mem i).2.2

/-- The middle lines, cut at the levels `-2` and `9`, are a drawing of the matching. -/
theorem isDrawing : IsDrawing D 0 (cutLines a) := by
  have hδ := h.pos
  obtain ⟨s₀, hs₀, e₀⟩ : ∃ s ∈ Ioo 0 δ, Fin n → ℓ s = -2 := by
    by_cases hn : IsEmpty (Fin n)
    · exact ⟨δ / 2, ⟨by linarith, by linarith⟩, fun i => hn.elim i⟩
    · obtain ⟨i⟩ := not_isEmpty_iff.1 hn
      obtain ⟨s, hs, e⟩ := h.exists_lower i (v := -2) (by norm_num)
      refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, hs.2⟩, fun _ => e⟩
      rintro rfl
      linarith [h.levels.1]
  obtain ⟨s₁, hs₁, e₁⟩ : ∃ s ∈ Ioo 0 δ, Fin n → u s = 9 := by
    by_cases hn : IsEmpty (Fin n)
    · exact ⟨δ / 2, ⟨by linarith, by linarith⟩, fun i => hn.elim i⟩
    · obtain ⟨i⟩ := not_isEmpty_iff.1 hn
      obtain ⟨s, hs, e⟩ := h.exists_upper i (v := 9) (by norm_num)
      refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, hs.2⟩, fun _ => e⟩
      rintro rfl
      linarith [h.levels.2]
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hr : ∀ s ∈ Ioo (0 : ℝ) 1, ((s, 0) : ℝ × ℝ) ∈ bandRect := fun s hs =>
    ⟨Ioo_subset_Icc_self hs, h0⟩
  have hc : ∀ z, ∀ s ∈ Icc 0 δ, curveFrom (fun s => a (E z).1 (s, 0)) (E z).2 s =
      endPlace ℓ u z s 0 := fun z s hs => by
    rw [← h.ends z s hs 0 h0]
    rcases (E z).2 with _ | _ <;> simp [curveFrom, endGerm]
  have hsub : Ioc 0 δ ⊆ Icc 0 δ := Ioc_subset_Icc_self
  suffices hA : ∃ γ, IsArcSystem (fun r => strandPlace n r 0) (fun r => strandPlace n r 0) (-2) 9 3
      (3 / 2) D γ ∧ ⋃ z, γ z '' Icc 0 1 = cutLines a by
    obtain ⟨γ, hγ, e⟩ := hA
    rw [← e]
    exact ⟨hasWeb_arcs hγ (by norm_num) fun v => abs_ne_of_mem_levels (by norm_num) (by norm_num),
      hγ.isPlanarTangle (by norm_num), fun z hz => by
        obtain ⟨q, t, -, rfl⟩ := mem_iUnion.1 hz
        exact hγ.abs_fst_lt q t⟩
  refine exists_isArcSystem_of_curves (by norm_num) h.partner
    (fun j s hs => contMDiffAt_iff_contDiffAt.1 (h.param.contMDiffAt_arcCore j hs))
    (fun j s hs hd => ?_) (fun j j' s hs s' hs' hss => ?_)
    (fun j s hs => h.over_interval j _ (hr s hs)) h.lt_half hs₀ hs₁ (fun i s hs => ?_)
    (fun i s hs => ?_) (fun i => ⟨fun s hs t ht hst => ?_, ?_⟩)
    (fun i => ⟨fun s hs t ht hst => ?_, ?_⟩) fun j s hs => h.middle j _ ⟨hs, h0⟩
  · have h1 := h.param.injective_mfderiv_arcCore j hs
    rw [mfderiv_eq_fderiv] at h1
    have h2 : fderiv ℝ (fun s => a j (s, 0)) s 1 = 0 := by rw [fderiv_apply_one_eq_deriv, hd]
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (h1 (h2.trans (map_zero _).symm))
  · obtain ⟨h1, h2⟩ := h.param.2.2.2.2.1 j j' _ (hr s hs) _ (hr s' hs') hss
    exact ⟨h1, congrArg Prod.fst h2⟩
  · rw [hc _ s (hsub hs)]
    rfl
  · rw [hc _ s (hsub hs)]
    simp [endPlace]
  · simp only [hc _ s (hsub hs), hc _ t (hsub ht)]
    exact h.lower.2 (hsub hs) (hsub ht) hst
  · rw [hc _ _ (Ioo_subset_Icc_self hs₀)]
    exact e₀ i
  · simp only [hc _ s (hsub hs), hc _ t (hsub ht)]
    exact h.upper.2 (hsub hs) (hsub ht) hst
  · rw [hc _ _ (Ioo_subset_Icc_self hs₁)]
    exact e₁ i

/-- **Pictures with upright ends are flat pictures.** -/
theorem isFlatPicture :
    IsFlatPicture n n (stripLines n n (cutLines a)) (fun i : Fin 0 => i.elim0) a := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hδ := h.lt_half
  have hpos := h.pos
  have hl : ∀ s ∈ Ico 0 δ, -24 ≤ ℓ s ∧ ℓ s ≤ ℓ δ ∧ u s ≤ 24 ∧ u δ ≤ u s := fun s hs =>
    ⟨h.levels.1.symm.trans_le (h.lower.2.monotoneOn ⟨le_rfl, hpos.le⟩ ⟨hs.1, hs.2.le⟩ hs.1),
      h.lower.2.monotoneOn ⟨hs.1, hs.2.le⟩ ⟨hpos.le, le_rfl⟩ hs.2.le,
      (h.upper.2.antitoneOn ⟨le_rfl, hpos.le⟩ ⟨hs.1, hs.2.le⟩ hs.1).trans_eq h.levels.2,
      h.upper.2.antitoneOn ⟨hs.1, hs.2.le⟩ ⟨hpos.le, le_rfl⟩ hs.2.le⟩
  refine ⟨h.param, ?_, ?_, ?_, ?_, fun j e => ?_⟩
  · ext p
    constructor
    · rintro (⟨i, -⟩ | ⟨j, s, hs, rfl⟩)
      · exact i.elim0
      rcases h.mem_or_exists j (q := (s, 0)) ⟨hs, h0⟩ with h1 | ⟨z, s', hs', t, -, ht, hs0, e⟩
      · exact Or.inl (Or.inl ⟨mem_iUnion.2 ⟨j, s, ⟨by linarith [h1.1], by linarith [h1.2]⟩, rfl⟩,
          Ioo_subset_Icc_self (h.middle j _ ⟨h1, h0⟩)⟩)
      obtain rfl := ht rfl
      have hcut : 0 < s' → (a j (s, 0)).2 ∈ Icc (-2 : ℝ) 9 →
          a j (s, 0) ∈ stripLines n n (cutLines a) := fun h1 h2 =>
        Or.inl (Or.inl ⟨mem_iUnion.2 ⟨j, s, hs0 h1, rfl⟩, h2⟩)
      have hne : (endPlace ℓ u z s' 0).2 ∈ Icc (-2 : ℝ) 9 → 0 < s' := fun h1 => by
        refine lt_of_le_of_ne hs'.1 ?_
        rintro rfl
        rcases z with i | i
        · exact absurd (h.levels.1 ▸ h1.1 : (-2 : ℝ) ≤ -24) (by norm_num)
        · exact absurd (h.levels.2 ▸ h1.2 : (24 : ℝ) ≤ 9) (by norm_num)
      by_cases hm : (endPlace ℓ u z s' 0).2 ∈ Icc (-2 : ℝ) 9
      · exact hcut (hne hm) (e ▸ hm)
      rw [e]
      rcases z with i | i
      · have h1 : ℓ s' < -2 := by
          by_contra! hc
          exact hm ⟨hc, (hl s' hs').2.1.trans (h.level_mem i).1.2.le⟩
        exact Or.inl (Or.inr ⟨⟨(hl s' hs').1, h1.le⟩, i, rfl⟩)
      · have h1 : 9 < u s' := by
          by_contra! hc
          exact hm ⟨(h.level_mem i).2.1.le.trans (hl s' hs').2.2.2, hc⟩
        exact Or.inr ⟨⟨h1.le, (hl s' hs').2.2.1⟩, i, by simp [endPlace]⟩
    · have key : ∀ z, ∀ s ∈ Ico 0 δ, endPlace ℓ u z s 0 = p →
          p ∈ {z | ∃ (i : Fin 0) (s : ℝ), (i.elim0 : ℝ × ℝ → ℝ × ℝ) (s, 0) = z} ∪
            {z | ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, a j (s, 0) = z} := fun z s hs hp => by
        obtain ⟨j, q, hq, hq0, -, -, e⟩ := h.exists_eq_endPlace z (s := s) (t := 0)
          ⟨hs.1, hs.2.le⟩ h0
        refine Or.inr ⟨j, q.1, hq.1, ?_⟩
        rw [← hp, ← e, ← hq0 rfl]
      rintro ((⟨hp, -⟩ | ⟨hp, i, hi⟩) | ⟨hp, i, hi⟩)
      · obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.1 hp
        exact Or.inr ⟨j, s, Ioo_subset_Icc_self hs, rfl⟩
      · obtain ⟨s, hs, e⟩ := h.exists_lower i hp
        exact key (.inl i) s hs (Prod.ext hi.symm e)
      · obtain ⟨s, hs, e⟩ := h.exists_upper i hp
        exact key (.inr i) s hs (Prod.ext (by simp [endPlace, hi]) e)
  · rintro _ (⟨i, -⟩ | ⟨j, s, t, hs, hs', ht, rfl⟩)
    · exact i.elim0
    · exact h.over_interval j _ ⟨⟨hs, hs'⟩, abs_le.1 ht⟩
  · ext p
    constructor
    · rintro ⟨⟨i, -⟩ | ⟨j, s, t, hs, hs', ht, rfl⟩, hp : _ ≤ (-23 : ℝ)⟩
      · exact i.elim0
      rcases h.mem_or_exists j (q := (s, t)) ⟨⟨hs, hs'⟩, abs_le.1 ht⟩ with
        h1 | ⟨z, s', hs', t', ht', -, -, e⟩
      · linarith [(h.middle j (s, t) ⟨h1, abs_le.1 ht⟩).1]
      rw [e] at hp ⊢
      rcases z with i | i
      · exact ⟨⟨(hl s' hs').1, hp⟩, i, t', ht', rfl⟩
      · have hp' : u s' ≤ -23 := hp
        linarith [(hl s' hs').2.2.2, (h.level_mem i).2.1]
    · rintro ⟨hp, i, t, ht, hi⟩
      obtain ⟨s, hs, e⟩ := h.exists_lower i (v := p.2) ⟨hp.1, by linarith [hp.2]⟩
      obtain ⟨j, q, hq, -, -, -, e'⟩ := h.exists_eq_endPlace (.inl i) (s := s) (t := t)
        ⟨hs.1, hs.2.le⟩ ht
      exact ⟨Or.inr ⟨j, q.1, q.2, hq.1.1, hq.1.2, abs_le.2 hq.2, e'.trans (Prod.ext hi.symm e)⟩,
        hp.2⟩
  · ext p
    constructor
    · rintro ⟨⟨i, -⟩ | ⟨j, s, t, hs, hs', ht, rfl⟩, hp : (23 : ℝ) ≤ _⟩
      · exact i.elim0
      rcases h.mem_or_exists j (q := (s, t)) ⟨⟨hs, hs'⟩, abs_le.1 ht⟩ with
        h1 | ⟨z, s', hs', t', ht', -, -, e⟩
      · linarith [(h.middle j (s, t) ⟨h1, abs_le.1 ht⟩).2]
      rw [e] at hp ⊢
      rcases z with i | i
      · have hp' : 23 ≤ ℓ s' := hp
        linarith [(hl s' hs').2.1, (h.level_mem i).1.2]
      · exact ⟨⟨hp, (hl s' hs').2.2.1⟩, i, -t', ⟨by linarith [ht'.2], by linarith [ht'.1]⟩, rfl⟩
    · rintro ⟨hp, i, t, ht, hi⟩
      obtain ⟨s, hs, e⟩ := h.exists_upper i (v := p.2) ⟨by linarith [hp.1], hp.2⟩
      obtain ⟨j, q, hq, -, -, -, e'⟩ := h.exists_eq_endPlace (.inr i) (s := s) (t := -t)
        ⟨hs.1, hs.2.le⟩ ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact ⟨Or.inr ⟨j, q.1, q.2, hq.1.1, hq.1.2, abs_le.2 hq.2,
        e'.trans (Prod.ext (by simp [endPlace, hi]) e)⟩, hp.1⟩
  · obtain ⟨ε, hε, hed⟩ := h.edges
    have hz : E (E.symm (j, e)) = (j, e) := E.apply_symm_apply _
    have key : ∀ s ∈ Icc 0 δ, ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (a j) e (s, t) = endPlace ℓ u (E.symm (j, e)) s t := fun s hs t ht => by
      rw [← h.ends _ s hs t ht, hz]
    have hs : ∀ s ∈ Icc 0 (min ε δ), s ∈ Icc 0 ε ∧ s ∈ Icc 0 δ := fun s hs =>
      ⟨⟨hs.1, hs.2.trans (min_le_left _ _)⟩, hs.1, hs.2.trans (min_le_right _ _)⟩
    rcases hzz : E.symm (j, e) with i | i
    · refine ⟨1, min ε δ, abs_one, lt_min hε hpos, fun s h1 t ht => ?_⟩
      rw [key s (hs s h1).2 t ht, key 0 ⟨le_rfl, hpos.le⟩ t ht, hzz]
      simp [endPlace, hed s (hs s h1).1, h.levels]
    · refine ⟨-1, min ε δ, by norm_num, lt_min hε hpos, fun s h1 t ht => ?_⟩
      rw [key s (hs s h1).2 t ht, key 0 ⟨le_rfl, hpos.le⟩ t ht, hzz]
      simp [endPlace, hed s (hs s h1).1, h.levels, sub_eq_add_neg]

end IsUprightPicture

end Checks.ColouredGraphs
