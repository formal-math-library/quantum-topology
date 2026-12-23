/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Autonomous.LayeredPairs
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.BendRows

/-!
# The blocks of a band beside a bend

Beside a bend the spectators of every band stand in two runs, left and right of the ends in that
band.  Near the mean both legs of a side stand in the band of the bend between its two runs, near
the ends each in the band of its end, so the band has the rows of a word on eight blocks: a leg
that leaves passes the runs between, behind those it comes from going up and in front of those it
comes from going down.  The word and its layering are decidable and expand to runs of any length.

## Main definitions

* `DefectTQFT.SurgeryHQFT.BendTransfer.BendBlock`, `bendList`: the blocks and their rows.
* `DefectTQFT.SurgeryHQFT.BendTransfer.bendWord`, `bendDepth`: the word and its depths.
* `DefectTQFT.SurgeryHQFT.BendTransfer.IsRuns`: the runs of spectators about given ends.

## Main results

* `braidList_bendPoints`, `isLayered_bendPoints`: the word on the points.
* `IsRuns.pairwise_inner`, `IsRuns.pairwise_outer`: the points in the order across at both ends.
* `pointDepth_front`: the depths say who is in front.
-/

open Autonomous

noncomputable section

namespace DefectTQFT.SurgeryHQFT.BendTransfer

/-- The blocks of a band beside a bend: in every band the spectators left and, for `true`, right
of the ends, and the two legs. -/
inductive BendBlock
  | run (k : Fin 3) (right : Bool)
  | leg (j : Bool)
  deriving DecidableEq

/-- The level of a band, counted from the lowest. -/
def bandLevel (k : Fin 3) : ℤ :=
  (k : ℤ) - 1

theorem bandLevel_lt_iff {k k' : Fin 3} : bandLevel k < bandLevel k' ↔ k < k' := by
  simp only [bandLevel, Fin.lt_def]
  omega

theorem bandLevel_injective : Function.Injective bandLevel := fun k k' h => by
  simpa [bandLevel, Fin.val_inj] using h

/-- The legs in a band, in their order across. -/
def bandLegs (l : Bool → Fin 3) (first : Bool) (k : Fin 3) : List BendBlock :=
  ([first, !first].filter fun j => l j == k).map .leg

/-- The row of blocks when the legs stand in the bands `l`, the leg `first` before the other. -/
def bendList (l : Bool → Fin 3) (first : Bool) : List BendBlock :=
  (List.finRange 3).flatMap fun k => .run k false :: (bandLegs l first k ++ [.run k true])

/-- The depths of the blocks for a bend in the band `h`: a leg is half way between the band it
leaves and the band of its end. -/
def bendDepth (h : Fin 3) (l : Bool → Fin 3) : BendBlock → ℕ
  | .run k _ => 2 * k
  | .leg j => h + l j

/-- **The word of a band beside a bend**: from the row near the mean to the row near the ends. -/
def bendWord (h : Fin 3) (l : Bool → Fin 3) (first : Bool) : List (ℕ × Bool) :=
  sortWord (bendDepth h l) (bendList (fun _ => h) first) (bendList l first)

/-- The place of a block in a row of blocks. -/
def blockPlace (l : Bool → Fin 3) (first : Bool) : BendBlock → ℕ
  | .run k r => 4 * k + bif r then 3 else 0
  | .leg j => 4 * l j + if j = first then 1 else 2

/-- **The word on the blocks** is layered. -/
theorem isLayered_bendWord : ∀ (h : Fin 3) (l : Bool → Fin 3) (first : Bool),
    (∀ j, (l j : ℕ) ≤ h + 1 ∧ (h : ℕ) ≤ l j + 1) → l first ≤ l (!first) →
      braidList (bendWord h l first) (bendList (fun _ => h) first) = bendList l first ∧
        IsLayered (bendDepth h l) (bendWord h l first) (bendList (fun _ => h) first) = true := by
  decide +kernel

/-- A row of blocks runs from left to right. -/
theorem pairwise_bendList : ∀ (l : Bool → Fin 3) (first : Bool), l first ≤ l (!first) →
    (bendList l first).Pairwise fun a b => blockPlace l first a < blockPlace l first b := by
  decide +kernel

/-- Every block is in a row of blocks. -/
theorem mem_bendList (l : Bool → Fin 3) (first : Bool) : ∀ a, a ∈ bendList l first := by
  rintro (⟨k, r⟩ | j)
  · cases r <;> simp [bendList, bandLegs]
  · simp only [bendList, bandLegs, List.mem_flatMap, List.mem_cons, List.mem_append,
      List.mem_map, List.mem_filter]
    exact ⟨l j, List.mem_finRange _, .inr (.inl ⟨j, ⟨by cases j <;> cases first <;> simp, by simp⟩,
      rfl⟩)⟩

variable {ι κ : Type*}

/-- The spectators of a band stand in runs beside the ends in that band. -/
structure IsRuns (E : ι → ℂ) (L : ι → ℤ) (p : κ → ℂ) (kc : κ → ℤ)
    (R : Fin 3 → Bool → List κ) : Prop where
  mem : ∀ c, ∃ k r, c ∈ R k r
  level : ∀ k r, ∀ c ∈ R k r, kc c = bandLevel k
  left_lt : ∀ k, ∀ c ∈ R k false, ∀ i, L i = bandLevel k → across (p c) < across (E i)
  lt_right : ∀ k, ∀ c ∈ R k true, ∀ i, L i = bandLevel k → across (E i) < across (p c)
  sorted : ∀ k, (R k false ++ R k true).Pairwise fun c c' => across (p c) < across (p c')

/-- The points of a block. -/
def blockPoints (R : Fin 3 → Bool → List κ) : BendBlock → List (Bool ⊕ κ)
  | .run k r => (R k r).map .inr
  | .leg j => [.inl j]

/-- The depths of the points. -/
def pointDepth (h : Fin 3) (l : Bool → Fin 3) (kc : κ → ℤ) : Bool ⊕ κ → ℕ :=
  Sum.elim (fun j => h + l j) fun c => 2 * (kc c + 1).toNat

variable {E : ι → ℂ} {L : ι → ℤ} {p : κ → ℂ} {kc : κ → ℤ} {R : Fin 3 → Bool → List κ}
  {h : Fin 3} {l : Bool → Fin 3} {first : Bool}

/-- The word on the points reorders them from the row at the mean to the row at the ends. -/
theorem braidList_bendPoints (hnext : ∀ j, (l j : ℕ) ≤ h + 1 ∧ (h : ℕ) ≤ l j + 1)
    (hfirst : l first ≤ l (!first)) :
    braidList (expandWord (blockPoints R) (bendWord h l first) (bendList (fun _ => h) first))
        (flatMap' (blockPoints R) (bendList (fun _ => h) first)) =
      flatMap' (blockPoints R) (bendList l first) := by
  rw [braidList_expandWord, (isLayered_bendWord h l first hnext hfirst).1]

/-- **The word on the points is layered.** -/
theorem isLayered_bendPoints (hR : IsRuns E L p kc R)
    (hnext : ∀ j, (l j : ℕ) ≤ h + 1 ∧ (h : ℕ) ≤ l j + 1) (hfirst : l first ≤ l (!first)) :
    IsLayered (pointDepth h l kc)
      (expandWord (blockPoints R) (bendWord h l first) (bendList (fun _ => h) first))
      (flatMap' (blockPoints R) (bendList (fun _ => h) first)) = true := by
  refine isLayered_expandWord _ (bendDepth h l) _ _
    (isLayered_bendWord h l first hnext hfirst).2 fun a _ t ht => ?_
  rcases a with ⟨k, r⟩ | j
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ht
    simp [pointDepth, bendDepth, hR.level k r c hc, bandLevel]
  · obtain rfl := List.mem_singleton.1 ht
    rfl

/-- **The depths put a leg that leaves in front of exactly the bands above the middle of its
way.** -/
theorem pointDepth_front (hk : ∀ c, |kc c| ≤ 1) {j : Bool}
    (hnext : (l j : ℕ) ≤ h + 1 ∧ (h : ℕ) ≤ l j + 1) (hj : bandLevel (l j) ≠ bandLevel h) (c : κ) :
    (bandLevel h + bandLevel (l j) < 2 * kc c →
      pointDepth h l kc (.inl j) < pointDepth h l kc (.inr c)) ∧
    (2 * kc c ≤ bandLevel h + bandLevel (l j) →
      pointDepth h l kc (.inr c) < pointDepth h l kc (.inl j)) := by
  have := abs_le.1 (hk c)
  simp only [pointDepth, Sum.elim_inl, Sum.elim_inr, bandLevel] at hj ⊢
  constructor <;> intro <;> omega

/-- Every point is in every row. -/
theorem IsRuns.mem_points (hR : IsRuns E L p kc R) (m : Bool → Fin 3) (first : Bool) :
    ∀ x, x ∈ flatMap' (blockPoints R) (bendList m first) := by
  rintro (j | c)
  · exact List.mem_flatMap.2 ⟨.leg j, mem_bendList m first _, by simp [blockPoints]⟩
  · obtain ⟨k, r, hc⟩ := hR.mem c
    exact List.mem_flatMap.2 ⟨.run k r, mem_bendList m first _, by simp [blockPoints, hc]⟩

variable [Fintype ι] {m H : ℝ} {μ : ι → ℝ} {leg : Bool → ι}

omit [Fintype ι] in
/-- The points of one run are in their order across. -/
theorem IsRuns.pairwise_run (hR : IsRuns E L p kc R) (k : Fin 3) (r : Bool) :
    (R k r).Pairwise fun c c' => across (p c) < across (p c') := by
  cases r
  exacts [(List.pairwise_append.1 (hR.sorted k)).1, (List.pairwise_append.1 (hR.sorted k)).2.1]

/-- Two points of runs of one row are in their order across. -/
theorem IsRuns.across_run_lt (hR : IsRuns E L p kc R)
    (hbend : ∀ c, IsBend m H μ E L (bandLevel h) (p c) (kc c)) {k k' : Fin 3} {r r' : Bool}
    (hlt : blockPlace l first (.run k r) < blockPlace l first (.run k' r')) {c c' : κ}
    (hc : c ∈ R k r) (hc' : c' ∈ R k' r') : across (p c) < across (p c') := by
  rcases lt_trichotomy k k' with hk | rfl | hk
  · exact (hR.level k r c hc ▸ (hbend c).spectator).across_lt_of_level (hbend c).high
      (hR.level k' r' c' hc' ▸ (hbend c').spectator) (bandLevel_lt_iff.2 hk)
  · cases r <;> cases r' <;> simp [blockPlace] at hlt
    exact (List.pairwise_append.1 (hR.sorted k)).2.2 c hc c' hc'
  · simp only [blockPlace, Fin.lt_def] at hlt hk
    cases r <;> cases r' <;> simp at hlt <;> omega

/-- The mean is on the side of its band. -/
theorem IsRuns.across_mean (hR : IsRuns E L p kc R)
    (hbend : ∀ c, IsBend m H μ E L (bandLevel h) (p c) (kc c)) {k : Fin 3} {r : Bool} {c : κ}
    (hc : c ∈ R k r) :
    (k < h ∨ k = h ∧ r = false → across (p c) < across (∑ i, μ i • E i)) ∧
      (h < k ∨ k = h ∧ r = true → across (∑ i, μ i • E i) < across (p c)) := by
  have hb := hbend c
  have hl := hR.level k r c hc
  obtain ⟨i, hi⟩ : ∃ i, L i = bandLevel h := by
    by_contra hno
    push Not at hno
    have := hb.small
    rw [Finset.filter_true_of_mem fun i _ => hno i, hb.total] at this
    linarith [hb.high]
  obtain ⟨hiff, hne, -⟩ := hb.across_lt_iff hi
  constructor
  · rintro (hk | ⟨rfl, rfl⟩)
    · exact hb.lt_across_mean fun _ _ => .inr (hl ▸ bandLevel_lt_iff.2 hk)
    · exact hiff.2 (hR.left_lt _ c hc i hi)
  · rintro (hk | ⟨rfl, rfl⟩)
    · exact hb.across_mean_lt fun _ _ => .inr (hl ▸ bandLevel_lt_iff.2 hk)
    · exact lt_of_le_of_ne (not_lt.1 fun hlt => (hR.lt_right _ c hc i hi).not_gt (hiff.1 hlt))
        hne.symm

/-- **The row near the mean.** -/
theorem IsRuns.pairwise_inner (hR : IsRuns E L p kc R)
    (hbend : ∀ c, IsBend m H μ E L (bandLevel h) (p c) (kc c))
    (hlegs : across (E (leg first)) < across (E (leg (!first)))) :
    (flatMap' (blockPoints R) (bendList (fun _ => h) first)).Pairwise fun x y =>
      innerPlace (∑ i, μ i • E i) (E ∘ leg) p x < innerPlace (∑ i, μ i • E i) (E ∘ leg) p y := by
  refine List.pairwise_flatMap.2 ⟨fun a _ => ?_,
    (pairwise_bendList _ first le_rfl).imp fun {a b} hab x hx y hy => ?_⟩
  · rcases a with ⟨k, r⟩ | j
    · exact List.pairwise_map.2 ((hR.pairwise_run k r).imp fun hlt =>
        Prod.Lex.toLex_lt_toLex.2 (.inl hlt))
    · exact List.pairwise_singleton _ _
  rcases a with ⟨k, r⟩ | j <;> rcases b with ⟨k', r'⟩ | j' <;>
    simp only [blockPoints, List.mem_map, List.mem_singleton] at hx hy
  · obtain ⟨c, hc, rfl⟩ := hx
    obtain ⟨c', hc', rfl⟩ := hy
    exact Prod.Lex.toLex_lt_toLex.2 (.inl (hR.across_run_lt hbend hab hc hc'))
  · obtain ⟨c, hc, rfl⟩ := hx
    subst hy
    refine Prod.Lex.toLex_lt_toLex.2 (.inl ((hR.across_mean hbend hc).1 ?_))
    simp only [blockPlace, Fin.lt_def, Fin.ext_iff] at hab ⊢
    cases r <;> simp at hab ⊢ <;> split_ifs at hab <;> omega
  · obtain ⟨c, hc, rfl⟩ := hy
    subst hx
    refine Prod.Lex.toLex_lt_toLex.2 (.inl ((hR.across_mean hbend hc).2 ?_))
    simp only [blockPlace, Fin.lt_def, Fin.ext_iff] at hab ⊢
    cases r' <;> simp at hab ⊢ <;> split_ifs at hab <;> omega
  · subst hx hy
    refine Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, ?_⟩)
    cases j <;> cases j' <;> cases first <;> first | exact hlegs | simp [blockPlace] at hab

/-- **The row near the ends.** -/
theorem IsRuns.pairwise_outer (hR : IsRuns E L p kc R)
    (hbend : ∀ c, IsBend m H μ E L (bandLevel h) (p c) (kc c))
    (hleg : ∀ j, L (leg j) = bandLevel (l j)) (hfirst : l first ≤ l (!first))
    (hlegs : across (E (leg first)) < across (E (leg (!first)))) :
    (flatMap' (blockPoints R) (bendList l first)).Pairwise fun x y =>
      across (Sum.elim (E ∘ leg) p x) < across (Sum.elim (E ∘ leg) p y) := by
  refine List.pairwise_flatMap.2 ⟨fun a _ => ?_,
    (pairwise_bendList _ first hfirst).imp fun {a b} hab x hx y hy => ?_⟩
  · rcases a with ⟨k, r⟩ | j
    · exact List.pairwise_map.2 (hR.pairwise_run k r)
    · exact List.pairwise_singleton _ _
  rcases a with ⟨k, r⟩ | j <;> rcases b with ⟨k', r'⟩ | j' <;>
    simp only [blockPoints, List.mem_map, List.mem_singleton] at hx hy
  · obtain ⟨c, hc, rfl⟩ := hx
    obtain ⟨c', hc', rfl⟩ := hy
    exact hR.across_run_lt hbend hab hc hc'
  · obtain ⟨c, hc, rfl⟩ := hx
    subst hy
    show across (p c) < across (E (leg j'))
    rcases lt_trichotomy k (l j') with hk | rfl | hk
    · exact (hR.level k r c hc ▸ (hbend c).spectator).across_lt_of_level (hbend c).high
        ((hleg j').symm ▸ (hbend c).ends _) (bandLevel_lt_iff.2 hk)
    · cases r
      · exact hR.left_lt _ c hc _ (hleg j')
      · simp [blockPlace] at hab
        split_ifs at hab <;> omega
    · simp only [blockPlace, Fin.lt_def] at hab hk
      cases r <;> simp at hab <;> split_ifs at hab <;> omega
  · obtain ⟨c, hc, rfl⟩ := hy
    subst hx
    show across (E (leg j)) < across (p c)
    rcases lt_trichotomy (l j) k' with hk | rfl | hk
    · exact ((hleg j).symm ▸ (hbend c).ends _).across_lt_of_level (hbend c).high
        (hR.level k' r' c hc ▸ (hbend c).spectator) (bandLevel_lt_iff.2 hk)
    · cases r'
      · simp [blockPlace] at hab
      · exact hR.lt_right _ c hc _ (hleg j)
    · simp only [blockPlace, Fin.lt_def] at hab hk
      cases r' <;> simp at hab <;> split_ifs at hab <;> omega
  · subst hx hy
    cases j <;> cases j' <;> cases first <;>
      first
        | exact hlegs
        | (simp [blockPlace] at hab hfirst
           try (rw [Fin.le_iff_val_le_val] at hfirst; omega))

end DefectTQFT.SurgeryHQFT.BendTransfer

end
