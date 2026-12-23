/-
Faces of a set that is replaced inside a box.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.SquareFaces
import Canon.Lemmas.Port.Manifold.Surface.NullhomotopicCurve
import Canon.Lemmas.Port.Topology.Plane.Separation
import Canon.Lemmas.FieldTheoryResults.RTDefect.AnnulusFace
import Canon.Lemmas.FieldTheoryResults.RTDefect.Seam.PlaneGlue

/-!
# Faces of a set replaced inside a box

A closed set with plane faces crosses an embedded box along vertical lines through its two bases
only.  Another set agrees with it outside and is connected in the box.  Then the faces of the
second are planes, too.

Route: the first set with the closed box has plane faces; in a larger box each piece off the
second set is a bounded face of a connected plane set, so a plane, and its points off the smaller
box are connected by Janiszewski's first theorem; `planeFaces_of_window` joins the pieces.

## Main definitions

* `FieldTheoryResults.RTDefect.BoxCrossing`: a plane set crosses a box so.

## Main results

* `FieldTheoryResults.RTDefect.nonempty_homeomorph_replacedFace`: the faces after the replacement.
-/

open Set Metric Topology Function
open scoped Complex

namespace FieldTheoryResults.RTDefect

theorem isPreconnected_reProdIm {s t : Set ℝ} (hs : s.OrdConnected) (ht : t.OrdConnected) :
    IsPreconnected (s ×ℂ t) :=
  ((hs.convex.linear_preimage Complex.reLm).inter
    (ht.convex.linear_preimage Complex.imLm)).isPreconnected

/-- The set `T` crosses the margin of width `δ` of the box over `[a, b]` and `[c, d]` in the
vertical lines through `lo` below and through `hi` above only, and is connected inside. -/
structure BoxCrossing (T : Set ℂ) (a b c d δ : ℝ) (lo hi : Finset ℝ) : Prop where
  width : a < b
  height : c < d
  pos : 0 < δ
  closed : IsClosed T
  side : ∀ z : ℂ, z.re ≤ a + δ ∨ b - δ ≤ z.re → z ∉ T
  low : ∀ z : ℂ, z.im ∈ Icc (c - δ) (c + δ) → (z ∈ T ↔ z.re ∈ lo)
  high : ∀ z : ℂ, z.im ∈ Icc (d - δ) (d + δ) → (z ∈ T ↔ z.re ∈ hi)
  nonempty : (lo ∪ hi).Nonempty
  inner : IsConnected (T ∩ Icc a b ×ℂ Icc c d)

namespace BoxCrossing

variable {T : Set ℂ} {a b c d δ : ℝ} {lo hi : Finset ℝ}

/-- The enlarged open box. -/
def window (a b c d δ : ℝ) : Set ℂ := Ioo (a - δ) (b + δ) ×ℂ Ioo (c - δ) (d + δ)

/-- The rim around the enlarged box. -/
def frame (a b c d δ : ℝ) : Set ℂ :=
  (Icc (a - 2 * δ) (b + 2 * δ) ×ℂ Icc (c - 2 * δ) (d + 2 * δ)) \ window a b c d δ

theorem isOpen_window : IsOpen (window a b c d δ) :=
  isOpen_Ioo.reProdIm isOpen_Ioo

theorem isPreconnected_window : IsPreconnected (window a b c d δ) :=
  isPreconnected_reProdIm ordConnected_Ioo ordConnected_Ioo

variable (h : BoxCrossing T a b c d δ lo hi)
include h

theorem box_subset_window : Icc a b ×ℂ Icc c d ⊆ window a b c d δ :=
  fun z ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨by linarith [h.pos], by linarith [h.pos]⟩,
    by linarith [h.pos], by linarith [h.pos]⟩

theorem lo_mem {p : ℝ} (hp : p ∈ lo) : p ∈ Ioo (a + δ) (b - δ) := by
  have hT : ({ re := p, im := c } : ℂ) ∈ T :=
    (h.low ⟨p, c⟩ ⟨by simp [h.pos.le], by simp [h.pos.le]⟩).2 hp
  by_contra hc
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hc
  exact h.side ⟨p, c⟩ hc hT

theorem hi_mem {p : ℝ} (hp : p ∈ hi) : p ∈ Ioo (a + δ) (b - δ) := by
  have hT : ({ re := p, im := d } : ℂ) ∈ T :=
    (h.high ⟨p, d⟩ ⟨by simp [h.pos.le], by simp [h.pos.le]⟩).2 hp
  by_contra hc
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hc
  exact h.side ⟨p, d⟩ hc hT

/-- A line through a base outside the box: it lies in `T` and in the closed larger box, is
connected and meets `T` in the box and the rim; off it and the box the larger box is connected. -/
theorem exists_stub : ∃ σ : Set ℂ, IsCompact σ ∧ IsPreconnected σ ∧
    σ ⊆ T ∩ Icc (a - δ) (b + δ) ×ℂ Icc (c - δ) (d + δ) ∧
    (σ ∩ (T ∩ Icc a b ×ℂ Icc c d)).Nonempty ∧ (σ ∩ frame a b c d δ).Nonempty ∧
    IsPreconnected (window a b c d δ \ (Icc a b ×ℂ Icc c d ∪ σ)) := by
  have hδ := h.pos
  have hab := h.width
  have hcd := h.height
  -- a chain of five boxes
  have chain : ∀ {B₁ B₂ B₃ B₄ B₅ : Set ℂ}, IsPreconnected B₁ → IsPreconnected B₂ →
      IsPreconnected B₃ → IsPreconnected B₄ → IsPreconnected B₅ → (B₁ ∩ B₂).Nonempty →
      (B₂ ∩ B₃).Nonempty → (B₃ ∩ B₄).Nonempty → (B₄ ∩ B₅).Nonempty →
      IsPreconnected (B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅) := by
    intro B₁ B₂ B₃ B₄ B₅ h₁ h₂ h₃ h₄ h₅ n₁ n₂ n₃ n₄
    exact (((h₁.union' n₁ h₂).union' (n₂.mono (inter_subset_inter_left _ subset_union_right))
      h₃).union' (n₃.mono (inter_subset_inter_left _ subset_union_right)) h₄).union'
      (n₄.mono (inter_subset_inter_left _ subset_union_right)) h₅
  obtain ⟨p, hp⟩ := h.nonempty
  rcases Finset.mem_union.1 hp with hp | hp
  · obtain ⟨hpa, hpb⟩ := h.lo_mem hp
    refine ⟨{p} ×ℂ Icc (c - δ) c, isCompact_singleton.reProdIm isCompact_Icc,
      isPreconnected_reProdIm ordConnected_singleton ordConnected_Icc, ?_,
      ⟨⟨p, c⟩, ⟨rfl, by simp [hδ.le], le_rfl⟩,
        (h.low ⟨p, c⟩ ⟨by simp [hδ.le], by simp [hδ.le]⟩).2 hp,
        ⟨by show a ≤ p; linarith, by show p ≤ b; linarith⟩, le_rfl, hcd.le⟩,
      ⟨⟨p, c - δ⟩, ⟨rfl, le_rfl, by simp [hδ.le]⟩,
        ⟨⟨by show a - 2 * δ ≤ p; linarith, by show p ≤ b + 2 * δ; linarith⟩,
          by show c - 2 * δ ≤ c - δ; linarith, by show c - δ ≤ d + 2 * δ; linarith⟩,
        fun hw => (hw.2.1 : c - δ < c - δ).false⟩, ?_⟩
    · rintro z ⟨hz : z.re = p, h1, h2⟩
      exact ⟨(h.low z ⟨h1, by linarith⟩).2 (hz ▸ hp),
        ⟨by linarith, by linarith⟩, h1, by linarith⟩
    · have e : window a b c d δ \ (Icc a b ×ℂ Icc c d ∪ {p} ×ℂ Icc (c - δ) c) =
          Ioo (a - δ) p ×ℂ Ioo (c - δ) c ∪ Ioo (a - δ) a ×ℂ Ioo (c - δ) (d + δ) ∪
            Ioo (a - δ) (b + δ) ×ℂ Ioo d (d + δ) ∪ Ioo b (b + δ) ×ℂ Ioo (c - δ) (d + δ) ∪
            Ioo p (b + δ) ×ℂ Ioo (c - δ) c := by
        ext z
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, hn⟩
          rcases lt_or_ge z.im c with hz | hz
          · rcases lt_trichotomy z.re p with h5 | h5 | h5
            · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨h1, h5⟩, h3, hz⟩)))
            · exact absurd (Or.inr ⟨h5, h3.le, hz.le⟩) hn
            · exact Or.inr ⟨⟨h5, h2⟩, h3, hz⟩
          rcases lt_or_ge d z.im with hz' | hz'
          · exact Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, hz', h4⟩))
          rcases lt_or_ge z.re a with h5 | h5
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h1, h5⟩, h3, h4⟩)))
          rcases lt_or_ge b z.re with h6 | h6
          · exact Or.inl (Or.inr ⟨⟨h6, h2⟩, h3, h4⟩)
          · exact absurd (Or.inl ⟨⟨h5, h6⟩, hz, hz'⟩) hn
        · intro hz
          refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
          all_goals
            rcases hz with ((((⟨⟨u₁, u₂⟩, u₃, u₄⟩ | ⟨⟨u₁, u₂⟩, u₃, u₄⟩) | ⟨⟨u₁, u₂⟩, u₃, u₄⟩) |
              ⟨⟨u₁, u₂⟩, u₃, u₄⟩) | ⟨⟨u₁, u₂⟩, u₃, u₄⟩)
          all_goals first
            | linarith
            | (rintro (⟨⟨v₁, v₂⟩, v₃, v₄⟩ | ⟨v₁ : z.re = p, v₃, v₄⟩) <;> linarith)
      rw [e]
      refine chain ?_ ?_ ?_ ?_ ?_ ⟨⟨a - δ / 2, c - δ / 2⟩, ?_⟩ ⟨⟨a - δ / 2, d + δ / 2⟩, ?_⟩
        ⟨⟨b + δ / 2, d + δ / 2⟩, ?_⟩ ⟨⟨b + δ / 2, c - δ / 2⟩, ?_⟩
      all_goals first
        | exact isPreconnected_reProdIm ordConnected_Ioo ordConnected_Ioo
        | (simp only [mem_inter_iff, Complex.mem_reProdIm, mem_Ioo]
           refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
  · obtain ⟨hpa, hpb⟩ := h.hi_mem hp
    refine ⟨{p} ×ℂ Icc d (d + δ), isCompact_singleton.reProdIm isCompact_Icc,
      isPreconnected_reProdIm ordConnected_singleton ordConnected_Icc, ?_,
      ⟨⟨p, d⟩, ⟨rfl, le_rfl, by simp [hδ.le]⟩,
        (h.high ⟨p, d⟩ ⟨by simp [hδ.le], by simp [hδ.le]⟩).2 hp,
        ⟨by show a ≤ p; linarith, by show p ≤ b; linarith⟩, hcd.le, le_rfl⟩,
      ⟨⟨p, d + δ⟩, ⟨rfl, by simp [hδ.le], le_rfl⟩,
        ⟨⟨by show a - 2 * δ ≤ p; linarith, by show p ≤ b + 2 * δ; linarith⟩,
          by show c - 2 * δ ≤ d + δ; linarith, by show d + δ ≤ d + 2 * δ; linarith⟩,
        fun hw => (hw.2.2 : d + δ < d + δ).false⟩, ?_⟩
    · rintro z ⟨hz : z.re = p, h1, h2⟩
      exact ⟨(h.high z ⟨by linarith, h2⟩).2 (hz ▸ hp),
        ⟨by linarith, by linarith⟩, by linarith, h2⟩
    · have e : window a b c d δ \ (Icc a b ×ℂ Icc c d ∪ {p} ×ℂ Icc d (d + δ)) =
          Ioo (a - δ) p ×ℂ Ioo d (d + δ) ∪ Ioo (a - δ) a ×ℂ Ioo (c - δ) (d + δ) ∪
            Ioo (a - δ) (b + δ) ×ℂ Ioo (c - δ) c ∪ Ioo b (b + δ) ×ℂ Ioo (c - δ) (d + δ) ∪
            Ioo p (b + δ) ×ℂ Ioo d (d + δ) := by
        ext z
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, hn⟩
          rcases lt_or_ge d z.im with hz | hz
          · rcases lt_trichotomy z.re p with h5 | h5 | h5
            · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨h1, h5⟩, hz, h4⟩)))
            · exact absurd (Or.inr ⟨h5, hz.le, h4.le⟩) hn
            · exact Or.inr ⟨⟨h5, h2⟩, hz, h4⟩
          rcases lt_or_ge z.im c with hz' | hz'
          · exact Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3, hz'⟩))
          rcases lt_or_ge z.re a with h5 | h5
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h1, h5⟩, h3, h4⟩)))
          rcases lt_or_ge b z.re with h6 | h6
          · exact Or.inl (Or.inr ⟨⟨h6, h2⟩, h3, h4⟩)
          · exact absurd (Or.inl ⟨⟨h5, h6⟩, hz', hz⟩) hn
        · intro hz
          refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
          all_goals
            rcases hz with ((((⟨⟨u₁, u₂⟩, u₃, u₄⟩ | ⟨⟨u₁, u₂⟩, u₃, u₄⟩) | ⟨⟨u₁, u₂⟩, u₃, u₄⟩) |
              ⟨⟨u₁, u₂⟩, u₃, u₄⟩) | ⟨⟨u₁, u₂⟩, u₃, u₄⟩)
          all_goals first
            | linarith
            | (rintro (⟨⟨v₁, v₂⟩, v₃, v₄⟩ | ⟨v₁ : z.re = p, v₃, v₄⟩) <;> linarith)
      rw [e]
      refine chain ?_ ?_ ?_ ?_ ?_ ⟨⟨a - δ / 2, d + δ / 2⟩, ?_⟩ ⟨⟨a - δ / 2, c - δ / 2⟩, ?_⟩
        ⟨⟨b + δ / 2, c - δ / 2⟩, ?_⟩ ⟨⟨b + δ / 2, d + δ / 2⟩, ?_⟩
      all_goals first
        | exact isPreconnected_reProdIm ordConnected_Ioo ordConnected_Ioo
        | (simp only [mem_inter_iff, Complex.mem_reProdIm, mem_Ioo]
           refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)

/-- The rim is connected. -/
theorem isPreconnected_frame : IsPreconnected (frame a b c d δ) := by
  have hδ := h.pos
  have hab := h.width
  have hcd := h.height
  have e : frame a b c d δ =
      Icc (a - 2 * δ) (a - δ) ×ℂ Icc (c - 2 * δ) (d + 2 * δ) ∪
      Icc (a - 2 * δ) (b + 2 * δ) ×ℂ Icc (c - 2 * δ) (c - δ) ∪
      Icc (b + δ) (b + 2 * δ) ×ℂ Icc (c - 2 * δ) (d + 2 * δ) ∪
      Icc (a - 2 * δ) (b + 2 * δ) ×ℂ Icc (d + δ) (d + 2 * δ) := by
    ext z
    simp only [frame, window, mem_sdiff, mem_union, Complex.mem_reProdIm, mem_Icc, mem_Ioo]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, hn⟩
      by_contra hc
      simp only [not_or, not_and, not_le] at hc
      obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
      refine hn ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · by_contra hh
        linarith [c1 ⟨h1, by linarith⟩ h3]
      · by_contra hh
        linarith [c3 ⟨by linarith, h2⟩ h3]
      · by_contra hh
        linarith [c2 ⟨h1, h2⟩ h3]
      · by_contra hh
        linarith [c4 ⟨h1, h2⟩ (by linarith)]
    · rintro (((⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩) | ⟨⟨h1, h2⟩, h3, h4⟩) |
        ⟨⟨h1, h2⟩, h3, h4⟩)
      all_goals exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
        fun ⟨⟨g1, g2⟩, g3, g4⟩ => by linarith⟩
  rw [e]
  have hp : ∀ {s t : Set ℝ}, s.OrdConnected → t.OrdConnected → IsPreconnected (s ×ℂ t) :=
    fun hs ht => isPreconnected_reProdIm hs ht
  refine (((hp ordConnected_Icc ordConnected_Icc).union' ?_
      (hp ordConnected_Icc ordConnected_Icc)).union' ?_
        (hp ordConnected_Icc ordConnected_Icc)).union' ?_ (hp ordConnected_Icc ordConnected_Icc)
  · refine ⟨⟨a - 2 * δ, c - 2 * δ⟩, ?_, ?_⟩ <;>
      exact ⟨⟨by dsimp only; linarith, by dsimp only; linarith⟩, by dsimp only; linarith,
        by dsimp only; linarith⟩
  · refine ⟨⟨b + 2 * δ, c - 2 * δ⟩, Or.inr ?_, ?_⟩ <;>
      exact ⟨⟨by dsimp only; linarith, by dsimp only; linarith⟩, by dsimp only; linarith,
        by dsimp only; linarith⟩
  · refine ⟨⟨b + 2 * δ, d + 2 * δ⟩, Or.inr ?_, ?_⟩ <;>
      exact ⟨⟨by dsimp only; linarith, by dsimp only; linarith⟩, by dsimp only; linarith,
        by dsimp only; linarith⟩

/-- A preconnected set which avoids the rim and meets the window lies in the window. -/
theorem subset_window {D : Set ℂ} (hD : IsPreconnected D) (hd : Disjoint D (frame a b c d δ))
    (hw : (D ∩ window a b c d δ).Nonempty) : D ⊆ window a b c d δ := by
  refine hD.subset_left_of_subset_union isOpen_window
    ((isCompact_Icc (a := a - 2 * δ) (b := b + 2 * δ)).reProdIm
      (isCompact_Icc (a := c - 2 * δ) (b := d + 2 * δ))).isClosed.isOpen_compl
    (disjoint_left.2 ?_) (fun z hz => ?_) hw
  · rintro z ⟨⟨h1, h2⟩, h3, h4⟩ hz
    exact hz ⟨⟨by linarith [h.pos], by linarith [h.pos]⟩, by linarith [h.pos],
      by linarith [h.pos]⟩
  · by_cases hzw : z ∈ window a b c d δ
    exacts [Or.inl hzw, Or.inr fun hb => disjoint_left.1 hd hz ⟨hb, hzw⟩]

/-- The barrier: the rim with the set in the closed larger box. -/
theorem barrier : IsCompact (frame a b c d δ ∪ T ∩ Icc (a - δ) (b + δ) ×ℂ Icc (c - δ) (d + δ)) ∧
    IsPreconnected (frame a b c d δ ∪ T ∩ Icc (a - δ) (b + δ) ×ℂ Icc (c - δ) (d + δ)) := by
  have hδ := h.pos
  refine ⟨((isCompact_Icc.reProdIm isCompact_Icc).diff isOpen_window).union
    ((isCompact_Icc.reProdIm isCompact_Icc).inter_left h.closed), ?_⟩
  obtain ⟨σ, -, hσp, hσT, hσK, hσF, -⟩ := h.exists_stub
  obtain ⟨k, hkσ, hkK⟩ := hσK
  refine isPreconnected_of_forall k fun z hz => ?_
  rcases hz with hz | ⟨hzT, ⟨h1, h2⟩, h3, h4⟩
  · refine ⟨frame a b c d δ ∪ σ, union_subset subset_union_left fun w hw => Or.inr (hσT hw),
      Or.inr hkσ, Or.inl hz, h.isPreconnected_frame.union' ?_ hσp⟩
    rwa [inter_comm]
  by_cases hbox : z ∈ Icc a b ×ℂ Icc c d
  · exact ⟨_, fun w hw => Or.inr ⟨hw.1, ⟨by linarith [hw.2.1.1], by linarith [hw.2.1.2]⟩,
      by linarith [hw.2.2.1], by linarith [hw.2.2.2]⟩, hkK, ⟨hzT, hbox⟩, h.inner.isPreconnected⟩
  have hre : a + δ < z.re ∧ z.re < b - δ := by
    by_contra hc
    rw [not_and_or, not_lt, not_lt] at hc
    exact h.side z hc hzT
  have hout : z.im < c ∨ d < z.im := by
    by_contra hc
    rw [not_or, not_lt, not_lt] at hc
    exact hbox ⟨⟨by linarith, by linarith⟩, hc.1, hc.2⟩
  obtain ⟨q, hq, hqb, hzq⟩ : ∃ q : Set ℂ, q ⊆ T ∩ Icc (a - δ) (b + δ) ×ℂ Icc (c - δ) (d + δ) ∧
      (∃ w ∈ q, w ∈ T ∩ Icc a b ×ℂ Icc c d) ∧ z ∈ q ∧ IsPreconnected q := by
    rcases hout with hz' | hz'
    · have hp := (h.low z ⟨h3, by linarith⟩).1 hzT
      have hin : ∀ w ∈ ({z.re} : Set ℝ) ×ℂ Icc (c - δ) c, w ∈ T := fun w hw =>
        (h.low w ⟨hw.2.1, by linarith [hw.2.2]⟩).2 ((hw.1 : w.re = z.re) ▸ hp)
      refine ⟨{z.re} ×ℂ Icc (c - δ) c, fun w hw => ⟨hin w hw,
        ⟨by linarith [(mem_singleton_iff.1 hw.1 : w.re = z.re)],
          by linarith [(mem_singleton_iff.1 hw.1 : w.re = z.re)]⟩,
        hw.2.1, by linarith [hw.2.2, h.height]⟩, ⟨⟨z.re, c⟩, ⟨rfl, by show c - δ ≤ c; linarith,
          le_rfl⟩, hin _ ⟨rfl, by show c - δ ≤ c; linarith, le_rfl⟩,
          ⟨by show a ≤ z.re; linarith, by show z.re ≤ b; linarith⟩, le_rfl, h.height.le⟩,
        ⟨rfl, h3, hz'.le⟩, isPreconnected_reProdIm ordConnected_singleton ordConnected_Icc⟩
    · have hp := (h.high z ⟨by linarith, h4⟩).1 hzT
      have hin : ∀ w ∈ ({z.re} : Set ℝ) ×ℂ Icc d (d + δ), w ∈ T := fun w hw =>
        (h.high w ⟨by linarith [hw.2.1], hw.2.2⟩).2 ((hw.1 : w.re = z.re) ▸ hp)
      refine ⟨{z.re} ×ℂ Icc d (d + δ), fun w hw => ⟨hin w hw,
        ⟨by linarith [(mem_singleton_iff.1 hw.1 : w.re = z.re)],
          by linarith [(mem_singleton_iff.1 hw.1 : w.re = z.re)]⟩,
        by linarith [hw.2.1, h.height], hw.2.2⟩, ⟨⟨z.re, d⟩, ⟨rfl, le_rfl,
          by show d ≤ d + δ; linarith⟩, hin _ ⟨rfl, le_rfl, by show d ≤ d + δ; linarith⟩,
          ⟨by show a ≤ z.re; linarith, by show z.re ≤ b; linarith⟩, h.height.le, le_rfl⟩,
        ⟨rfl, hz'.le, h4⟩, isPreconnected_reProdIm ordConnected_singleton ordConnected_Icc⟩
  obtain ⟨w, hwq, hwK⟩ := hqb
  refine ⟨q ∪ T ∩ Icc a b ×ℂ Icc c d, union_subset (fun v hv => Or.inr (hq hv)) fun v hv =>
    Or.inr ⟨hv.1, ⟨by linarith [hv.2.1.1], by linarith [hv.2.1.2]⟩, by linarith [hv.2.2.1],
      by linarith [hv.2.2.2]⟩, Or.inr hkK, Or.inl hzq.1, hzq.2.union' ⟨w, hwq, hwK⟩
        h.inner.isPreconnected⟩

/-- The pieces of the window off the set: they are planes, their points off the box are
connected. -/
theorem piece {z : ℂ} (hz : z ∈ window a b c d δ \ T) :
    Nonempty (connectedComponentIn (window a b c d δ \ T) z ≃ₜ ℝ × ℝ) ∧
      IsPreconnected (connectedComponentIn (window a b c d δ \ T) z \ Icc a b ×ℂ Icc c d) := by
  obtain ⟨hBc, hBp⟩ := h.barrier
  set B := frame a b c d δ ∪ T ∩ Icc (a - δ) (b + δ) ×ℂ Icc (c - δ) (d + δ)
  set Q := connectedComponentIn (window a b c d δ \ T) z
  have hcwin : window a b c d δ ⊆ Icc (a - δ) (b + δ) ×ℂ Icc (c - δ) (d + δ) :=
    fun w hw => ⟨⟨hw.1.1.le, hw.1.2.le⟩, hw.2.1.le, hw.2.2.le⟩
  have hsubB : window a b c d δ \ T ⊆ Bᶜ := fun w hw hwB =>
    hwB.elim (fun hf => hf.2 hw.1) fun hT => hw.2 hT.1
  have hin : ∀ {D : Set ℂ}, IsPreconnected D → D ⊆ Bᶜ → (D ∩ window a b c d δ).Nonempty →
      D ⊆ window a b c d δ \ T := fun hD hsub hw u hu => by
    have huw := h.subset_window hD (disjoint_left.2 fun v hv hf => hsub hv (Or.inl hf)) hw hu
    exact ⟨huw, fun hT => hsub hu (Or.inr ⟨hT, hcwin huw⟩)⟩
  have hzB : z ∈ Bᶜ := hsubB hz
  have hQB : Q = connectedComponentIn Bᶜ z :=
    (connectedComponentIn_mono z hsubB).antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hzB)
        (hin isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
          ⟨z, mem_connectedComponentIn hzB, hz.1⟩))
  obtain ⟨σ, hσc, hσp, hσT, ⟨k, hkσ, hkK⟩, hσF, hR⟩ := h.exists_stub
  refine ⟨?_, isPreconnected_of_forall_pair fun u hu v hv => ?_⟩
  · have hb : Bornology.IsBounded (connectedComponentIn Bᶜ z) :=
      ((isBounded_Ioo _ _).reProdIm (isBounded_Ioo _ _)).subset
        (hQB.symm.subset.trans ((connectedComponentIn_subset _ _).trans sdiff_subset))
    rw [hQB]
    exact nonempty_homeomorph_boundedFace hBc.isClosed hBp ⟨k, Or.inr (hσT hkσ)⟩
      (by simpa using hzB) hb
  -- Janiszewski: neither the rim with the box and a line nor the barrier separates them
  set A := frame a b c d δ ∪ (Icc a b ×ℂ Icc c d ∪ σ)
  have hAc : IsCompact A := ((isCompact_Icc.reProdIm isCompact_Icc).diff isOpen_window).union
    ((isCompact_Icc.reProdIm isCompact_Icc).union hσc)
  have hAB : A ∩ B = frame a b c d δ ∪ σ ∪ T ∩ Icc a b ×ℂ Icc c d := by
    ext w
    constructor
    · rintro ⟨hwA | hwA | hwA, hwB⟩
      · exact Or.inl (Or.inl hwA)
      · rcases hwB with hwB | hwB
        exacts [Or.inl (Or.inl hwB), Or.inr ⟨hwB.1, hwA⟩]
      · exact Or.inl (Or.inr hwA)
    · rintro ((hw | hw) | hw)
      exacts [⟨Or.inl hw, Or.inl hw⟩, ⟨Or.inr (Or.inr hw), Or.inr (hσT hw)⟩,
        ⟨Or.inr (Or.inl hw.2), Or.inr ⟨hw.1, hcwin (h.box_subset_window hw.2)⟩⟩]
  have hI : IsPreconnected (A ∩ B) := by
    rw [hAB]
    exact (h.isPreconnected_frame.union' (inter_comm σ _ ▸ hσF) hσp).union'
      ⟨k, Or.inr hkσ, hkK⟩ h.inner.isPreconnected
  have hwin : ∀ {w}, w ∈ Q \ Icc a b ×ℂ Icc c d →
      w ∈ window a b c d δ \ (Icc a b ×ℂ Icc c d ∪ σ) := fun {w} hw => by
    obtain ⟨hw1, hw2⟩ := connectedComponentIn_subset _ _ hw.1
    exact ⟨hw1, fun h' => h'.elim hw.2 fun hσ => hw2 (hσT hσ).1⟩
  have hA : u ∈ connectedComponentIn Aᶜ v :=
    hR.subset_connectedComponentIn (F := Aᶜ) (hwin hv)
      (fun w hw (hwA : w ∈ A) => hwA.elim (fun hf => hf.2 hw.1) hw.2) (hwin hu)
  have hB : u ∈ connectedComponentIn Bᶜ v := by
    rw [connectedComponentIn_eq (F := Bᶜ) (x := z) (y := v) (hQB ▸ hv.1) |>.symm, ← hQB]
    exact hu.1
  set D := connectedComponentIn (A ∪ B)ᶜ v
  have huD : u ∈ D := Port.mem_connectedComponentIn_compl_union hAc hBc hI hA hB
  have hvD : v ∈ D := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨u, huD⟩)
  refine ⟨D, fun w hw => ⟨?_, fun hbox => connectedComponentIn_subset _ _ hw
    (Or.inl (Or.inr (Or.inl hbox)))⟩, huD, hvD, isPreconnected_connectedComponentIn⟩
  have hD : D ⊆ window a b c d δ \ T := hin isPreconnected_connectedComponentIn
    ((connectedComponentIn_subset _ _).trans (compl_subset_compl.2 subset_union_right))
    ⟨v, hvD, (connectedComponentIn_subset _ _ hv.1).1⟩
  rw [show Q = connectedComponentIn (window a b c d δ \ T) v from connectedComponentIn_eq hv.1]
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hvD hD hw

/-- Finitely many pieces reach beyond the box. -/
theorem finite_pieces : {Q : Set ℂ | ∃ z ∈ window a b c d δ \ T, z ∉ Icc a b ×ℂ Icc c d ∧
    connectedComponentIn (window a b c d δ \ T) z = Q}.Finite := by
  classical
  set band : Finset ℝ → Set ℝ → Finset ℝ → Set ℂ := fun m J s =>
    {x | x ∈ Ioo (a - δ) (b + δ) ∧ x ∉ m ∧ m.filter (· < x) = s} ×ℂ J
  set 𝒢 : Set (Set ℂ) := ({Ioo (a - δ) a ×ℂ Ioo (c - δ) (d + δ),
    Ioo b (b + δ) ×ℂ Ioo (c - δ) (d + δ)} : Set (Set ℂ)) ∪
    band lo (Ioo (c - δ) c) '' ↑lo.powerset ∪ band hi (Ioo d (d + δ)) '' ↑hi.powerset
  have hfin : 𝒢.Finite := ((finite_singleton _).insert _ |>.union
    (lo.powerset.finite_toSet.image _)).union (hi.powerset.finite_toSet.image _)
  have hband : ∀ (m : Finset ℝ) (J : Set ℝ) (s : Finset ℝ), J.OrdConnected →
      IsPreconnected (band m J s) := fun m J s hJ => by
    refine isPreconnected_reProdIm ⟨?_⟩ hJ
    rintro x ⟨hx, hxm, hxs⟩ y ⟨hy, hym, hys⟩ w ⟨hxw, hwy⟩
    refine ⟨⟨hx.1.trans_le hxw, hwy.trans_lt hy.2⟩, fun hwm => ?_, ?_⟩
    · have hlt : w < y := hwy.lt_of_ne fun e => hym (e ▸ hwm)
      have hmem : w ∈ m.filter (· < x) := hxs.symm ▸ hys ▸ Finset.mem_filter.2 ⟨hwm, hlt⟩
      exact not_lt.2 hxw (Finset.mem_filter.1 hmem).2
    · refine Finset.Subset.antisymm (fun r hr => ?_) fun r hr => ?_
      · obtain ⟨hrm, hrw⟩ := Finset.mem_filter.1 hr
        exact hys ▸ Finset.mem_filter.2 ⟨hrm, hrw.trans_le hwy⟩
      · obtain ⟨hrm, hrx⟩ := Finset.mem_filter.1 (hxs.symm ▸ hr)
        exact Finset.mem_filter.2 ⟨hrm, hrx.trans_le hxw⟩
  refine (hfin.image fun G => ⋃ z ∈ G, connectedComponentIn (window a b c d δ \ T) z).subset ?_
  rintro _ ⟨z, ⟨hzw, hzT⟩, hzb, rfl⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := id hzw
  suffices hG : ∃ G ∈ 𝒢, z ∈ G ∧ IsPreconnected G ∧ G ⊆ window a b c d δ \ T by
    obtain ⟨G, hG, hzG, hGp, hGs⟩ := hG
    refine ⟨G, hG, ?_⟩
    show (⋃ w ∈ G, connectedComponentIn (window a b c d δ \ T) w) = _
    refine Subset.antisymm (iUnion₂_subset fun w hw => ?_)
      (subset_biUnion_of_mem (u := fun w => connectedComponentIn (window a b c d δ \ T) w) hzG)
    exact (connectedComponentIn_eq (hGp.subset_connectedComponentIn hzG hGs hw)).symm.subset
  have hδ := h.pos
  have hcd := h.height
  have hab := h.width
  rcases lt_or_ge z.re a with hz | hza
  · refine ⟨_, Or.inl (Or.inl (Or.inl rfl)), ⟨⟨h1, hz⟩, h3, h4⟩,
      isPreconnected_reProdIm ordConnected_Ioo ordConnected_Ioo, fun w hw => ⟨⟨⟨hw.1.1,
        by linarith [hw.1.2]⟩, hw.2⟩, h.side w (Or.inl (by linarith [hw.1.2]))⟩⟩
  rcases lt_or_ge b z.re with hz | hzb'
  · refine ⟨_, Or.inl (Or.inl (Or.inr rfl)), ⟨⟨hz, h2⟩, h3, h4⟩,
      isPreconnected_reProdIm ordConnected_Ioo ordConnected_Ioo, fun w hw => ⟨⟨⟨by linarith
        [hw.1.1], hw.1.2⟩, hw.2⟩, h.side w (Or.inr (by linarith [hw.1.1]))⟩⟩
  rcases lt_or_ge z.im c with hz | hzc
  · refine ⟨band lo (Ioo (c - δ) c) (lo.filter (· < z.re)), Or.inl (Or.inr ⟨_,
      Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _)), rfl⟩),
      ⟨⟨⟨h1, h2⟩, fun hm => hzT ((h.low z ⟨h3.le, by linarith⟩).2 hm), rfl⟩, h3, hz⟩,
      hband _ _ _ ordConnected_Ioo, fun w hw => ⟨⟨hw.1.1, hw.2.1, by linarith [hw.2.2]⟩,
        fun hT => hw.1.2.1 ((h.low w ⟨hw.2.1.le, by linarith [hw.2.2]⟩).1 hT)⟩⟩
  rcases lt_or_ge d z.im with hz | hzd
  · refine ⟨band hi (Ioo d (d + δ)) (hi.filter (· < z.re)), Or.inr ⟨_,
      Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _)), rfl⟩,
      ⟨⟨⟨h1, h2⟩, fun hm => hzT ((h.high z ⟨by linarith, h4.le⟩).2 hm), rfl⟩, hz, h4⟩,
      hband _ _ _ ordConnected_Ioo, fun w hw => ⟨⟨hw.1.1, by linarith [hw.2.1], hw.2.2⟩,
        fun hT => hw.1.2.1 ((h.high w ⟨by linarith [hw.2.1], hw.2.2.le⟩).1 hT)⟩⟩
  exact absurd ⟨⟨hza, hzb'⟩, hzc, hzd⟩ hzb

end BoxCrossing

open BoxCrossing in
/-- **The faces of a set replaced inside a box.**  `S` and `S'` agree outside the box, cross its
margin along the vertical lines through `lo` below and `hi` above only, and `S'` is connected
inside.  If the faces of `S` are planes, so are those of `S'`. -/
theorem nonempty_homeomorph_replacedFace {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (hY : Port.HasPlaneCharts Y) {g : ℝ × ℝ → Y} (hg : IsOpenEmbedding g) {S S' : Set Y}
    (hS : IsClosed S) (hS' : IsClosed S')
    (hfaces : ∀ x ∉ S, Nonempty (connectedComponentIn Sᶜ x ≃ₜ ℝ × ℝ))
    {a b c d δ : ℝ} (hab : a < b) (hcd : c < d) (hδ : 0 < δ)
    (hout : S \ g '' (Ioo a b ×ˢ Ioo c d) = S' \ g '' (Ioo a b ×ˢ Ioo c d))
    (hside : ∀ q : ℝ × ℝ, q.1 ≤ a + δ ∨ b - δ ≤ q.1 → g q ∉ S ∪ S')
    {lo hi : Finset ℝ}
    (hlo : ∀ q : ℝ × ℝ, q.2 ∈ Icc (c - δ) (c + δ) →
      (g q ∈ S ↔ q.1 ∈ lo) ∧ (g q ∈ S' ↔ q.1 ∈ lo))
    (hhi : ∀ q : ℝ × ℝ, q.2 ∈ Icc (d - δ) (d + δ) →
      (g q ∈ S ↔ q.1 ∈ hi) ∧ (g q ∈ S' ↔ q.1 ∈ hi))
    (hne : (lo ∪ hi).Nonempty)
    (hconn : IsConnected (g ⁻¹' S' ∩ Icc a b ×ˢ Icc c d)) :
    ∀ x ∉ S', Nonempty (connectedComponentIn S'ᶜ x ≃ₜ ℝ × ℝ) := by
  have := hY.locallyPathConnectedSpace
  set e : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph
  set f : ℂ → Y := g ∘ e
  have hf : IsOpenEmbedding f := hg.comp e.isOpenEmbedding
  have himg : ∀ s t : Set ℝ, f '' (s ×ℂ t) = g '' (s ×ˢ t) := fun s t => by
    rw [image_comp]
    exact congrArg (g '' ·) (Set.ext fun q => ⟨fun ⟨z, hz, hq⟩ => hq ▸ hz,
      fun hq => ⟨e.symm q, ⟨hq.1, hq.2⟩, e.apply_symm_apply q⟩⟩)
  have h : BoxCrossing (f ⁻¹' S') a b c d δ lo hi :=
    ⟨hab, hcd, hδ, hS'.preimage hf.continuous, fun z hz hzT => hside (e z) hz (Or.inr hzT),
      fun z hz => (hlo (e z) hz).2, fun z hz => (hhi (e z) hz).2, hne, by
        have := hconn.image e.symm e.symm.continuous.continuousOn
        rwa [e.image_symm] at this⟩
  -- the old set with the closed box
  set S₀ : Set Y := S ∪ g '' (Icc a b ×ˢ Icc c d)
  set σ : ℝ × ℝ → ℝ × ℝ := fun q => (a + q.1 * (b - a), c + q.2 * (d - c))
  have hσimg : ∀ (u v : ℝ) (I : Set ℝ) (F : ℝ → ℝ → Set ℝ), u < v →
      (∀ t, u + t * (v - u) ∈ F u v ↔ t ∈ I) → (fun t => u + t * (v - u)) '' I = F u v :=
    fun u v I F huv hiff => Set.ext fun x => ⟨fun ⟨t, ht, e⟩ => e ▸ (hiff t).2 ht,
      fun hx => ⟨(x - u) / (v - u), (hiff _).1 (by
        rwa [div_mul_cancel₀ _ (sub_pos.2 huv).ne', add_sub_cancel]), by
        simp [div_mul_cancel₀ _ (sub_pos.2 huv).ne']⟩⟩
  have hIcc : ∀ {u v : ℝ}, u < v → (fun t => u + t * (v - u)) '' Icc 0 1 = Icc u v :=
    fun {u v} huv => hσimg u v _ Icc huv fun t => by
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
  have hIoo : ∀ {u v : ℝ}, u < v → (fun t => u + t * (v - u)) '' Ioo 0 1 = Ioo u v :=
    fun {u v} huv => hσimg u v _ Ioo huv fun t => by
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
  have hσ : ∀ s t : Set ℝ, σ '' (s ×ˢ t) =
      ((fun x => a + x * (b - a)) '' s) ×ˢ ((fun x => c + x * (d - c)) '' t) := fun s t =>
    (prod_image_image_eq (m₁ := fun x => a + x * (b - a))
      (m₂ := fun x => c + x * (d - c))).symm
  have hclosed : (g ∘ σ) '' RibbonGraphB.unitSquare = g '' (Icc a b ×ˢ Icc c d) := by
    rw [image_comp, RibbonGraphB.unitSquare, hσ, hIcc hab, hIcc hcd]
  have hfaces₀ : ∀ x ∉ S₀, Nonempty (connectedComponentIn S₀ᶜ x ≃ₜ ℝ × ℝ) := by
    have hsphere : ∀ {q : ℝ × ℝ}, q ∈ sphere DefectTQFT.Net.squareCentre (1 / 2) →
        q ∈ RibbonGraphB.unitSquare ∧ q ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := fun {q} hq =>
      ⟨DefectTQFT.Net.closedBall_squareCentre ▸ sphere_subset_closedBall hq, fun hb => by
        rw [← DefectTQFT.Net.ball_squareCentre] at hb
        exact (mem_ball.1 hb).ne (mem_sphere.1 hq)⟩
    have hσi : Injective σ := fun q q' hq => by
      simp only [σ, Prod.mk.injEq, add_right_inj, mul_eq_mul_right_iff] at hq
      exact Prod.ext (hq.1.resolve_right (sub_pos.2 hab).ne')
        (hq.2.resolve_right (sub_pos.2 hcd).ne')
    have hsub : S ∩ (g ∘ σ) '' sphere DefectTQFT.Net.squareCentre (1 / 2) ⊆
        (fun x => g (x, c)) '' lo ∪ (fun x => g (x, d)) '' hi := by
      rintro _ ⟨hyS, q, hq, rfl⟩
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, hn⟩ := hsphere hq
      have hq1 : q.1 ∈ Ioo (0 : ℝ) 1 := by
        by_contra hc
        refine hside (σ q) ?_ (Or.inl hyS)
        rw [mem_Ioo, not_and_or, not_lt, not_lt] at hc
        rcases hc with hc | hc
        · left; show a + q.1 * (b - a) ≤ a + δ; nlinarith
        · right; show b - δ ≤ a + q.1 * (b - a); nlinarith
      have hq2 : q.2 = 0 ∨ q.2 = 1 := by
        by_contra hc
        rw [not_or] at hc
        exact hn ⟨hq1, lt_of_le_of_ne h3 (Ne.symm hc.1), lt_of_le_of_ne h4 hc.2⟩
      rcases hq2 with e0 | e0
      · refine Or.inl ⟨(σ q).1, (hlo (σ q) ?_).1.1 hyS, by simp [σ, e0]⟩
        simp [σ, e0, hδ.le]
      · refine Or.inr ⟨(σ q).1, (hhi (σ q) ?_).1.1 hyS, by simp [σ, e0]⟩
        simp [σ, e0, hδ.le]
    have hedge : ∀ p, p ∈ Ioo (a + δ) (b - δ) → ∀ t : ℝ, t = 0 ∨ t = 1 →
        g (p, c + t * (d - c)) ∈ (g ∘ σ) '' sphere DefectTQFT.Net.squareCentre (1 / 2) := by
      intro p hp t ht
      have hs : (p - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hp.1]) (by linarith), (div_le_one (by linarith)).2
          (by linarith [hp.2])⟩
      refine ⟨((p - a) / (b - a), t), ?_, congrArg g (Prod.ext ?_ rfl)⟩
      · have hq : ((p - a) / (b - a), t) ∈
            closedBall DefectTQFT.Net.squareCentre (1 / 2) := by
          rw [DefectTQFT.Net.closedBall_squareCentre]
          exact ⟨hs, by rcases ht with rfl | rfl <;> norm_num⟩
        rw [← ball_union_sphere] at hq
        refine hq.resolve_left fun hb => ?_
        rw [DefectTQFT.Net.ball_squareCentre] at hb
        rcases ht with rfl | rfl
        exacts [lt_irrefl (0 : ℝ) hb.2.1, lt_irrefl (1 : ℝ) hb.2.2]
      · show a + (p - a) / (b - a) * (b - a) = p
        rw [div_mul_cancel₀ _ (sub_pos.2 hab).ne', add_sub_cancel]
    intro x hx
    have h₀ := DefectTQFT.Net.planeFaces_union_square hfaces (g := g ∘ σ)
      (hg.continuous.comp (by fun_prop)).continuousOn
      (hg.injective.comp hσi).injOn
      (by rw [image_comp, hσ, hIoo hab, hIoo hcd]
          exact hg.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo))
      (((lo.finite_toSet.image _).union (hi.finite_toSet.image _)).subset hsub) (by
        obtain ⟨p, hp⟩ := hne
        rcases Finset.mem_union.1 hp with hp | hp
        · refine ⟨g (p, c), (hlo (p, c) (by simp [hδ.le])).1.2 hp, ?_⟩
          simpa using hedge p (h.lo_mem hp) 0 (Or.inl rfl)
        · refine ⟨g (p, d), (hhi (p, d) (by simp [hδ.le])).1.2 hp, ?_⟩
          simpa using hedge p (h.hi_mem hp) 1 (Or.inr rfl))
    rw [hclosed] at h₀
    exact h₀ x hx
  -- the pieces
  set W := window a b c d δ
  have hbox : g '' (Icc a b ×ˢ Icc c d) ⊆ f '' W := himg _ _ ▸ image_mono h.box_subset_window
  have hopenbox : g '' (Ioo a b ×ˢ Ioo c d) ⊆ g '' (Icc a b ×ˢ Icc c d) :=
    image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hpiece : ∀ {z : ℂ}, z ∈ W \ f ⁻¹' S' →
      f '' connectedComponentIn (W \ f ⁻¹' S') z \ S₀ =
        f '' (connectedComponentIn (W \ f ⁻¹' S') z \ Icc a b ×ℂ Icc c d) := fun {z} hz => by
    rw [image_sdiff hf.injective, himg]
    refine Subset.antisymm (fun y hy => ⟨hy.1, fun h' => hy.2 (Or.inr h')⟩) fun y hy =>
      ⟨hy.1, fun h' => h'.elim (fun hyS => ?_) hy.2⟩
    obtain ⟨w, hw, rfl⟩ := hy.1
    exact (connectedComponentIn_subset _ _ hw).2
      (hout.subset ⟨hyS, fun hb => hy.2 (hopenbox hb)⟩).1
  have hopen : IsOpen (W \ f ⁻¹' S') := isOpen_window.sdiff (hS'.preimage hf.continuous)
  refine planeFaces_of_window (ι := {Q : Set ℂ // ∃ z ∈ W \ f ⁻¹' S',
      connectedComponentIn (W \ f ⁻¹' S') z = Q}) (S := S₀) (W := f '' W)
    (Q := fun i => f '' i.1)
    (hS.union ((isCompact_Icc.prod isCompact_Icc).image hg.continuous).isClosed)
    (fun y hy => ?_) (fun y hy => ?_)
    (isPreconnected_window.image f hf.continuous.continuousOn) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hfaces₀
  · by_cases hyb : y ∈ g '' (Ioo a b ×ˢ Ioo c d)
    exacts [Or.inr (hopenbox hyb), Or.inl (hout.symm.subset ⟨hy, hyb⟩).1]
  · rcases hy.1 with hyS | hyb
    exacts [(hout.subset ⟨hyS, fun hb => hy.2 (hbox (hopenbox hb))⟩).1, absurd (hbox hyb) hy.2]
  · obtain ⟨z, hzT, hzb⟩ := h.inner.nonempty
    exact ⟨f z, mem_image_of_mem f (h.box_subset_window hzb), hzT⟩
  · refine Subset.antisymm ?_ (iUnion_subset (fun i => ?_))
    · rintro _ ⟨⟨z, hz, rfl⟩, hzT⟩
      exact mem_iUnion.2 ⟨⟨_, z, ⟨hz, hzT⟩, rfl⟩,
        mem_image_of_mem f (mem_connectedComponentIn ⟨hz, hzT⟩)⟩
    · obtain ⟨Q, z, hz, hQ⟩ := i
      subst hQ
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨h1, h2⟩ := connectedComponentIn_subset _ _ hw
      exact ⟨mem_image_of_mem f h1, h2⟩
  · rintro ⟨_, z, -, rfl⟩
    exact hf.isOpenMap _ hopen.connectedComponentIn
  · intro i j hne'
    obtain ⟨Q, z, hz, hQ⟩ := i
    obtain ⟨Q', z', hz', hQ'⟩ := j
    subst hQ hQ'
    refine (disjoint_image_iff hf.injective).2 (disjoint_left.2 fun w hw hw' => hne' ?_)
    exact Subtype.ext ((connectedComponentIn_eq hw).trans (connectedComponentIn_eq hw').symm)
  · rintro ⟨_, z, hz, rfl⟩
    obtain ⟨φ⟩ := (h.piece hz).1
    exact ⟨(hf.isEmbedding.homeomorphImage _).symm.trans φ⟩
  · rintro ⟨_, z, hz, rfl⟩
    rw [hpiece hz]
    exact (h.piece hz).2.image f hf.continuous.continuousOn
  · refine Finite.of_injOn (f := Subtype.val) ?_ Subtype.val_injective.injOn h.finite_pieces
    rintro ⟨_, z, hz, rfl⟩ hi
    obtain ⟨y, hy⟩ := hi
    obtain ⟨w, hw, rfl⟩ := (hpiece hz).subset hy
    exact ⟨w, connectedComponentIn_subset _ _ hw.1, hw.2,
      (connectedComponentIn_eq hw.1).symm⟩

end FieldTheoryResults.RTDefect
