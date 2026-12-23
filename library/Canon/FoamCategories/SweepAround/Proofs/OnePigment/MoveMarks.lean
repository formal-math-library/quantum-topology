/-
The components of the boundary of a piece between the oriented resolutions of a first or second
move.
-/
import Canon.FoamCategories.SweepAround.Proofs.OnePigment.Smoothing
import Canon.FoamCategories.SweepAround.Proofs.OnePigment.TriangleSides

/-!
# Arcs with two marks

In a move each arc of a side with crossings has two marks, the segments at crossings, and the
oriented resolution turns at each mark to another.  The places before, between and after the marks
have three colours on an arc and a table of the turns says which of them agree.  So the components
on the boundary of a piece are read off the tables: two for a first or second move.

## Main definitions

* `FloerLinks.OnePigment.byMarks`: colours that change only at the marks.
* `FloerLinks.OnePigment.IsMarked`: the marks and the table of turns.
* `FloerLinks.OnePigment.IsBalanced`: colours that agree at the turns.

## Main results

* `FloerLinks.OnePigment.rimCount_eq_card_of_marked`: the count between two marked sides.
* `FloerLinks.OnePigment.rimCount_eq_two_of_firstMove`.
* `FloerLinks.OnePigment.rimCount_eq_two_of_secondMove`.
-/

noncomputable section

open GlFoam FoamCat Set FloerLinks.RootValue
open FloerLinks.MovePlacement (IsArcIndex)

namespace FloerLinks.OnePigment

set_option maxSynthPendingDepth 3

variable {D D' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m a : ℕ} {L : Fin a → ℕ}
  {g : Fin a → ℕ → Fin D.numEdges} {L' : Fin a → ℕ} {g' : Fin a → ℕ → Fin D'.numEdges}
  {α : Type}

theorem MakeCrossing.partner_eq {c : Fin D.numCrossings} {e f : Fin D.numEdges}
    (h : MakeCrossing D c e f) : partner D e = f := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [partner_overEdge c, partner_underEdge c]

/-- The segments of a crossing in the disc are those of two places of the arcs. -/
theorem exists_places (hfit : FitsDisc D U m) (h : IsArcIndex D U L g) {c : Fin D.numCrossings}
    (hc : m ≤ (c : ℕ)) :
    ∃ i k j l, k < L i ∧ l < L j ∧ MakeCrossing D c (g i k) (g j l) := by
  obtain ⟨ho, hu⟩ := hfit.2.2.2 c hc
  obtain ⟨i, k, hk, e⟩ := h.cover _ ho
  obtain ⟨j, l, hl, e'⟩ := h.cover _ hu
  exact ⟨i, k, j, l, hk, hl, .inl ⟨e.symm, e'.symm⟩⟩

/-- A segment in the disc that is in none of the crossings there is its own partner. -/
theorem partner_eq_self (hU : StrictConvex ℝ U) (hfit : FitsDisc D U m) {e : Fin D.numEdges}
    (he : InDisc D U e)
    (hno : ∀ c : Fin D.numCrossings, m ≤ (c : ℕ) → D.overEdge c ≠ e ∧ D.underEdge c ≠ e) :
    partner D e = e := by
  rw [partner, dif_neg, dif_neg]
  · rintro ⟨c, rfl⟩
    exact (hno c ((MoveWrithe.le_crossing_iff hU hfit c).1 (.inr he))).2 rfl
  · rintro ⟨c, rfl⟩
    exact (hno c ((MoveWrithe.le_crossing_iff hU hfit c).1 (.inl he))).1 rfl

/-- Without crossings in the disc every segment there is its own partner. -/
theorem partner_eq_self_of_crossingless (hU : StrictConvex ℝ U) (hfit : FitsDisc D U m)
    (hm : D.numCrossings = m) {e : Fin D.numEdges} (he : InDisc D U e) : partner D e = e :=
  partner_eq_self hU hfit he fun c hc => absurd c.2 (by omega)

/-- It is enough to look at one place after each segment. -/
theorem isPlaceColouring_of_steps (h : IsArcIndex D U L g) {Q : Fin a → ℕ → α}
    (hQ : ∀ i k, k < L i → ∃ j l, l < L j ∧ g j l = partner D (g i k) ∧ Q i (k + 1) = Q j l) :
    IsPlaceColouring D L g Q := by
  intro i k j l hk hl e
  obtain ⟨j', l', hl', e', hQ'⟩ := hQ i k hk
  obtain ⟨rfl, rfl⟩ := h.inj j' j l' hl' l hl (e'.trans e.symm)
  exact hQ'

/-- Where the segments are their own partners the colour stays. -/
theorem colour_eq_of_run {R : Fin a → ℕ → α} (hR : IsPlaceColouring D L g R) {i : Fin a}
    {b b' : ℕ} (hb : b ≤ b') (hb' : b' ≤ L i)
    (hp : ∀ k, b ≤ k → k < b' → partner D (g i k) = g i k) : R i b' = R i b := by
  induction b', hb using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [hR i k i k (by omega) (by omega) (hp k hk k.lt_succ_self).symm,
      ih (by omega) fun l h₁ h₂ => hp l h₁ (by omega)]

/-- A place of a mark. -/
def mark (p p' : Fin a → ℕ) (x : Fin a × Fin 2) : ℕ :=
  ![p x.1, p' x.1] x.2

/-- Colours that change only at the marks. -/
def byMarks (p p' : Fin a → ℕ) (F : Fin a → Fin 3 → α) (i : Fin a) (k : ℕ) : α :=
  if k ≤ p i then F i 0 else if k ≤ p' i then F i 1 else F i 2

theorem byMarks_low {p p' : Fin a → ℕ} (F : Fin a → Fin 3 → α) {i : Fin a} {k : ℕ}
    (h : k ≤ p i) : byMarks p p' F i k = F i 0 :=
  if_pos h

theorem byMarks_zero {p p' : Fin a → ℕ} (F : Fin a → Fin 3 → α) (i : Fin a) :
    byMarks p p' F i 0 = F i 0 :=
  if_pos (Nat.zero_le _)

theorem byMarks_middle {p p' : Fin a → ℕ} (F : Fin a → Fin 3 → α) {i : Fin a} {k : ℕ}
    (h : p i < k) (h' : k ≤ p' i) : byMarks p p' F i k = F i 1 :=
  (if_neg (not_le.2 h)).trans (if_pos h')

theorem byMarks_high {p p' : Fin a → ℕ} (F : Fin a → Fin 3 → α) {i : Fin a} {k : ℕ}
    (h : p i ≤ p' i) (h' : p' i < k) : byMarks p p' F i k = F i 2 :=
  (if_neg (not_le.2 (h.trans_lt h'))).trans (if_neg (not_le.2 h'))

/-- The colours agree at the turns. -/
def IsBalanced (τ : Fin a × Fin 2 → Fin a × Fin 2) (F : Fin a → Fin 3 → α) : Prop :=
  ∀ x, F x.1 x.2.succ = F (τ x).1 (τ x).2.castSucc

/-- Each arc has two marks, at which the resolution turns as the table says, and no other
turns. -/
structure IsMarked (D : DrawnDiagram) (L : Fin a → ℕ) (g : Fin a → ℕ → Fin D.numEdges)
    (p p' : Fin a → ℕ) (τ : Fin a × Fin 2 → Fin a × Fin 2) : Prop where
  /-- The marks are two places of the arc in this order. -/
  lt : ∀ i, p i < p' i ∧ p' i < L i
  /-- Elsewhere there is no turn. -/
  rest : ∀ i k, k < L i → k ≠ p i → k ≠ p' i → partner D (g i k) = g i k
  /-- The turn at a mark. -/
  turn : ∀ x, partner D (g x.1 (mark p p' x)) = g (τ x).1 (mark p p' (τ x))

namespace IsMarked

variable {p p' : Fin a → ℕ} {τ : Fin a × Fin 2 → Fin a × Fin 2}
  (hM : IsMarked D L g p p' τ)
include hM

theorem mark_lt (x : Fin a × Fin 2) : mark p p' x < L x.1 := by
  obtain ⟨i, n⟩ := x
  have := hM.lt i
  fin_cases n <;> simp [mark] <;> omega

theorem byMarks_last (F : Fin a → Fin 3 → α) (i : Fin a) : byMarks p p' F i (L i) = F i 2 :=
  byMarks_high F (hM.lt i).1.le (hM.lt i).2

theorem byMarks_mark (F : Fin a → Fin 3 → α) (x : Fin a × Fin 2) :
    byMarks p p' F x.1 (mark p p' x) = F x.1 x.2.castSucc ∧
      byMarks p p' F x.1 (mark p p' x + 1) = F x.1 x.2.succ := by
  obtain ⟨i, n⟩ := x
  have := hM.lt i
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · exact ⟨byMarks_low F (k := p i) le_rfl,
      byMarks_middle F (k := p i + 1) (Nat.lt_succ_self _) this.1⟩
  · exact ⟨byMarks_middle F (k := p' i) this.1 le_rfl,
      byMarks_high F (k := p' i + 1) this.1.le (Nat.lt_succ_self _)⟩

/-- Balanced colours colour the places. -/
theorem isPlaceColouring (h : IsArcIndex D U L g) {F : Fin a → Fin 3 → α}
    (hF : IsBalanced τ F) : IsPlaceColouring D L g (byMarks p p' F) := by
  refine isPlaceColouring_of_steps h fun i k hk => ?_
  by_cases hmark : ∃ n, k = mark p p' (i, n)
  · obtain ⟨n, rfl⟩ := hmark
    refine ⟨(τ (i, n)).1, mark p p' (τ (i, n)), hM.mark_lt _, (hM.turn (i, n)).symm, ?_⟩
    rw [(hM.byMarks_mark F (i, n)).2, (hM.byMarks_mark F (τ (i, n))).1]
    exact hF (i, n)
  · simp only [not_exists, Fin.forall_fin_two] at hmark
    obtain ⟨n₁, n₂⟩ : k ≠ p i ∧ k ≠ p' i := hmark
    refine ⟨i, k, hk, (hM.rest i k hk n₁ n₂).symm, ?_⟩
    have h₁ : k + 1 ≤ p i ↔ k ≤ p i := by omega
    have h₂ : k + 1 ≤ p' i ↔ k ≤ p' i := by omega
    simp only [byMarks, h₁, h₂]

/-- Every colouring of the places is one by the marks. -/
theorem exists_balanced {R : Fin a → ℕ → α} (hR : IsPlaceColouring D L g R) :
    ∃ F, IsBalanced τ F ∧ ∀ i k, k ≤ L i → R i k = byMarks p p' F i k := by
  let F : Fin a → Fin 3 → α := fun i => ![R i 0, R i (p' i), R i (L i)]
  have key : ∀ i k, k ≤ L i → R i k = byMarks p p' F i k := by
    intro i k hk
    have := hM.lt i
    simp only [byMarks]
    split_ifs with h₁ h₂
    · exact colour_eq_of_run hR (Nat.zero_le k) hk fun l _ h₂ =>
        hM.rest i l (by omega) (by omega) (by omega)
    · exact (colour_eq_of_run hR h₂ (by omega) fun l h₃ h₄ =>
        hM.rest i l (by omega) (by omega) (by omega)).symm
    · exact (colour_eq_of_run hR hk le_rfl fun l h₃ h₄ =>
        hM.rest i l h₄ (by omega) (by omega)).symm
  refine ⟨F, fun x => ?_, key⟩
  rw [← (hM.byMarks_mark F x).2, ← (hM.byMarks_mark F (τ x)).1, ← key _ _ (hM.mark_lt x),
    ← key _ _ (hM.mark_lt (τ x)).le]
  exact hR _ _ _ _ (hM.mark_lt x) (hM.mark_lt (τ x)) (hM.turn x).symm

end IsMarked

section Count

variable (hA : AgreeOutside D D' U m) (h : IsArcIndex D U L g) (h' : IsArcIndex D' U L' g')
  (hs : ∀ i, D'.tail (g' i 0) = D.tail (g i 0))
  (he : ∀ i, D'.head (g' i (L' i - 1)) = D.head (g i (L i - 1)))
  {p p' : Fin a → ℕ} {τ : Fin a × Fin 2 → Fin a × Fin 2} (hM : IsMarked D L g p p' τ)
  {κ : Type} [Fintype κ] [Nonempty κ]
include hA h h' hs he hM

/-- **The count between two marked sides.** -/
theorem rimCount_eq_card_of_marked {q q' : Fin a → ℕ} {τ' : Fin a × Fin 2 → Fin a × Fin 2}
    (hM' : IsMarked D' L' g' q q' τ') {F F' : Fin a → Fin 3 → κ} (hF : IsBalanced τ F)
    (hF' : IsBalanced τ' F') (h0 : ∀ i, F i 0 = F' i 0) (h2 : ∀ i, F i 2 = F' i 2)
    (hsurj : ∀ x, ∃ i, F i 0 = x)
    (huniv : ∀ R R' : Fin a → Fin 3 → Set Trace.Space, IsBalanced τ R → IsBalanced τ' R' →
      (∀ i, R i 0 = R' i 0) → (∀ i, R i 2 = R' i 2) →
      ∃ G : κ → Set Trace.Space, ∀ i n, R i n = G (F i n) ∧ R' i n = G (F' i n)) :
    rimCount U (D.resolution (orientedState D)) (D'.resolution (orientedState D')) =
      Fintype.card κ := by
  refine rimCount_eq_card_of_places hA h h' hs he (hM.isPlaceColouring h hF)
    (hM'.isPlaceColouring h' hF') (fun i => by simp only [byMarks_zero, byMarks_zero, h0])
    (fun i => by simp only [hM.byMarks_last, hM'.byMarks_last, h2]) (fun x => ?_)
    fun R R' hR hR' hR0 hRL => ?_
  · obtain ⟨i, hi⟩ := hsurj x
    exact ⟨i, 0, .inl ⟨h.length_pos i, (byMarks_zero F i).trans hi⟩⟩
  · obtain ⟨S, hS, eS⟩ := hM.exists_balanced hR
    obtain ⟨S', hS', eS'⟩ := hM'.exists_balanced hR'
    obtain ⟨G, hG⟩ := huniv S S' hS hS'
      (fun i => by
        rw [← byMarks_zero S, ← byMarks_zero S', ← eS i 0 (Nat.zero_le _),
          ← eS' i 0 (Nat.zero_le _), hR0])
      (fun i => by
        rw [← hM.byMarks_last S, ← hM'.byMarks_last S', ← eS i _ le_rfl, ← eS' i _ le_rfl, hRL])
    refine ⟨G, fun i k hk => ?_, fun i k hk => ?_⟩
    · rw [eS i k hk.le]
      simp only [byMarks]
      split_ifs <;> exact (hG i _).1
    · rw [eS' i k hk.le]
      simp only [byMarks]
      split_ifs <;> exact (hG i _).2

/-- **The count between a marked side and one without crossings**, in both orders. -/
theorem rimCount_eq_card_of_marked_plain (hm : D'.numCrossings = m) {F : Fin a → Fin 3 → κ}
    (hF : IsBalanced τ F) (h2 : ∀ i, F i 2 = F i 0)
    (hsurj : ∀ x, ∃ i, F i 0 = x ∨ F i 1 = x)
    (huniv : ∀ R : Fin a → Fin 3 → Set Trace.Space, IsBalanced τ R → (∀ i, R i 2 = R i 0) →
      ∃ G : κ → Set Trace.Space, ∀ i n, R i n = G (F i n)) :
    rimCount U (D.resolution (orientedState D)) (D'.resolution (orientedState D')) =
        Fintype.card κ ∧
      rimCount U (D'.resolution (orientedState D')) (D.resolution (orientedState D)) =
        Fintype.card κ := by
  obtain ⟨hU, -, -, -, -, -, hfit', -⟩ := id hA
  have hplain : ∀ i k, k < L' i → partner D' (g' i k) = g' i k := fun i k hk =>
    partner_eq_self_of_crossingless hU hfit' hm (h'.inDisc i k hk)
  have hQ' : IsPlaceColouring D' L' g' fun i _ => F i 0 :=
    isPlaceColouring_of_steps h' fun i k hk => ⟨i, k, hk, (hplain i k hk).symm, rfl⟩
  have const : ∀ {R : Fin a → ℕ → Set Trace.Space}, IsPlaceColouring D' L' g' R →
      ∀ i k, k ≤ L' i → R i k = R i 0 := fun hR i k hk =>
    colour_eq_of_run hR (Nat.zero_le k) hk fun l _ hl => hplain i l (hl.trans_le hk)
  have hQ := hM.isPlaceColouring h hF
  have surj : ∀ x, ∃ i k, k < L i ∧ byMarks p p' F i k = x := fun x => by
    obtain ⟨i, hi | hi⟩ := hsurj x
    · exact ⟨i, 0, h.length_pos i, (byMarks_zero F i).trans hi⟩
    · exact ⟨i, p' i, (hM.lt i).2, ((hM.byMarks_mark F (i, 1)).1).trans hi⟩
  have univ : ∀ (R R' : Fin a → ℕ → Set Trace.Space), IsPlaceColouring D L g R →
      IsPlaceColouring D' L' g' R' → (∀ i, R i 0 = R' i 0) → (∀ i, R i (L i) = R' i (L' i)) →
      ∃ G : κ → Set Trace.Space, (∀ i k, k < L i → R i k = G (byMarks p p' F i k)) ∧
        ∀ i k, k < L' i → R' i k = G (F i 0) := by
    intro R R' hR hR' hR0 hRL
    obtain ⟨S, hS, eS⟩ := hM.exists_balanced hR
    have hS0 : ∀ i, S i 0 = R' i 0 := fun i => by
      rw [← byMarks_zero S, ← eS i 0 (Nat.zero_le _), hR0]
    obtain ⟨G, hG⟩ := huniv S hS fun i => by
      rw [hS0, ← hM.byMarks_last S, ← eS i _ le_rfl, hRL, const hR' i _ le_rfl]
    refine ⟨G, fun i k hk => ?_, fun i k hk => ?_⟩
    · rw [eS i k hk.le]
      simp only [byMarks]
      split_ifs <;> exact hG i _
    · rw [const hR' i k hk.le, ← hS0, hG]
  refine ⟨rimCount_eq_card_of_places hA h h' hs he hQ hQ' (fun i => byMarks_zero F i)
      (fun i => (hM.byMarks_last F i).trans (h2 i))
      (fun x => ?_) univ,
    rimCount_eq_card_of_places hA.symm h' h (fun i => (hs i).symm) (fun i => (he i).symm) hQ' hQ
      (fun i => (byMarks_zero F i).symm)
      (fun i => ((hM.byMarks_last F i).trans (h2 i)).symm) (fun x => ?_)
      fun R' R hR' hR h0' hL' => ?_⟩
  · obtain ⟨i, k, hk⟩ := surj x
    exact ⟨i, k, .inl hk⟩
  · obtain ⟨i, k, hk⟩ := surj x
    exact ⟨i, k, .inr hk⟩
  · obtain ⟨G, hG, hG'⟩ := univ R R' hR hR' (fun i => (h0' i).symm) fun i => (hL' i).symm
    exact ⟨G, hG', hG⟩

end Count

section FirstMove

/-- **A first move has two components.** -/
theorem rimCount_eq_two_of_firstMove {L L' : Fin 1 → ℕ} {g : Fin 1 → ℕ → Fin D.numEdges}
    {g' : Fin 1 → ℕ → Fin D'.numEdges} (hA : AgreeOutside D D' U m) (h : IsArcIndex D U L g)
    (h' : IsArcIndex D' U L' g') (hs : ∀ i, D'.tail (g' i 0) = D.tail (g i 0))
    (he : ∀ i, D'.head (g' i (L' i - 1)) = D.head (g i (L i - 1)))
    (hn : D.numCrossings = m + 1) (hn' : D'.numCrossings = m) :
    rimCount U (D.resolution (orientedState D)) (D'.resolution (orientedState D')) = 2 ∧
      rimCount U (D'.resolution (orientedState D')) (D.resolution (orientedState D)) = 2 := by
  obtain ⟨hU, -, -, -, -, hfit, -⟩ := id hA
  set c : Fin D.numCrossings := ⟨m, by omega⟩
  obtain ⟨i, x, j, y, hx, hy, hc⟩ := exists_places hfit h (c := c) le_rfl
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim j 0
  wlog hxy : x ≤ y generalizing x y
  · exact this y x hy hx hc.symm (le_of_not_ge hxy)
  have hne : x ≠ y := by
    rintro rfl
    rcases hc with ⟨e, e'⟩ | ⟨e, e'⟩ <;>
      exact Sum.inl_ne_inr (D.crossing_injective (a₁ := .inl c) (a₂ := .inr c) (e.trans e'.symm))
  have hM : IsMarked D L g (fun _ => x) (fun _ => y) (fun z => (z.1, z.2.rev)) := by
    refine ⟨fun i => ?_, fun i k hk hkx hky => ?_, fun z => ?_⟩
    · obtain rfl := Subsingleton.elim i 0
      omega
    · obtain rfl := Subsingleton.elim i 0
      refine partner_eq_self hU hfit (h.inDisc 0 k hk) fun b hb => ?_
      obtain rfl : b = c := Fin.ext (by have := b.2; simp only [c]; omega)
      rcases hc with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] <;>
        refine ⟨fun q => ?_, fun q => ?_⟩ <;>
        first
          | exact hkx (h.inj 0 0 x hx k hk q).2.symm
          | exact hky (h.inj 0 0 y hy k hk q).2.symm
    · obtain ⟨i, n⟩ := z
      obtain rfl := Subsingleton.elim i 0
      fin_cases n
      · exact hc.partner_eq
      · exact hc.symm.partner_eq
  refine rimCount_eq_card_of_marked_plain hA h h' hs he hM hn' (κ := Fin 2)
    (F := fun _ => ![0, 1, 0]) (fun z => ?_) (fun _ => rfl) (fun z => ?_) fun R hR h2 => ?_
  · obtain ⟨i, n⟩ := z
    fin_cases n <;> rfl
  · fin_cases z
    exacts [⟨0, .inl rfl⟩, ⟨0, .inr rfl⟩]
  · refine ⟨![R 0 0, R 0 1], fun i n => ?_⟩
    obtain rfl := Subsingleton.elim i 0
    fin_cases n
    exacts [rfl, rfl, h2 0]

end FirstMove

section SecondMove

variable {L L' : Fin 2 → ℕ} {g : Fin 2 → ℕ → Fin D.numEdges} {g' : Fin 2 → ℕ → Fin D'.numEdges}
  (hA : AgreeOutside D D' U m) (h : IsArcIndex D U L g) (h' : IsArcIndex D' U L' g')
  (hs : ∀ i, D'.tail (g' i 0) = D.tail (g i 0))
  (he : ∀ i, D'.head (g' i (L' i - 1)) = D.head (g i (L i - 1)))
include hA h h' hs he

/-- Two arcs with two common crossings, numbered along the first, give two components. -/
theorem rimCount_eq_two_of_ordered (hn' : D'.numCrossings = m) {c d : Fin D.numCrossings}
    {x x' y y' : ℕ} (hxx : x < x') (hx' : x' < L 0) (hy : y < L 1) (hy' : y' < L 1)
    (hc : MakeCrossing D c (g 0 x) (g 1 y)) (hd : MakeCrossing D d (g 0 x') (g 1 y'))
    (hcd : c ≠ d) (hall : ∀ b : Fin D.numCrossings, m ≤ (b : ℕ) → b = c ∨ b = d) :
    rimCount U (D.resolution (orientedState D)) (D'.resolution (orientedState D')) = 2 ∧
      rimCount U (D'.resolution (orientedState D')) (D.resolution (orientedState D)) = 2 := by
  obtain ⟨hU, -, -, -, -, hfit, -⟩ := id hA
  have hx : x < L 0 := hxx.trans hx'
  have hyy : y ≠ y' := fun e => hcd (hc.symm.unique (e ▸ hd.symm)).1
  have rest : ∀ i k, k < L i → k ≠ ![x, y] i → k ≠ ![x', y'] i → partner D (g i k) = g i k := by
    intro i k hk h₁ h₂
    refine partner_eq_self hU hfit (h.inDisc i k hk) fun b hb => ?_
    rcases hall b hb with rfl | rfl
    on_goal 1 => rcases hc with ⟨e, e'⟩ | ⟨e, e'⟩
    on_goal 3 => rcases hd with ⟨e, e'⟩ | ⟨e, e'⟩
    all_goals
      rw [e, e']
      refine ⟨fun q => ?_, fun q => ?_⟩ <;>
      · obtain ⟨rfl, rfl⟩ := h.inj _ i _ (by assumption) k hk q
        first | exact h₁ rfl | exact h₂ rfl
  rcases lt_or_gt_of_ne hyy with hlt' | hlt'
  · -- the arcs pass the crossings in one order
    have hM : IsMarked D L g ![x, y] ![x', y'] (fun z => (z.1.rev, z.2)) := by
      refine ⟨fun i => ?_, rest, fun ⟨i, n⟩ => ?_⟩
      · fin_cases i
        exacts [⟨hxx, hx'⟩, ⟨hlt', hy'⟩]
      · fin_cases i <;> fin_cases n
        exacts [hc.partner_eq, hd.partner_eq, hc.symm.partner_eq, hd.symm.partner_eq]
    refine rimCount_eq_card_of_marked_plain hA h h' hs he hM hn' (κ := Fin 2)
      (F := ![![0, 1, 0], ![1, 0, 1]]) ?_ ?_ ?_ fun R hR h2 => ⟨fun i => R i 0, fun i n => ?_⟩
    · rintro ⟨i, n⟩
      fin_cases i <;> fin_cases n <;> rfl
    · intro i
      fin_cases i <;> rfl
    · intro z
      exact ⟨z, .inl (by fin_cases z <;> rfl)⟩
    · fin_cases i <;> fin_cases n
      exacts [rfl, hR (0, 0), h2 0, rfl, hR (1, 0), h2 1]
  · -- the arcs pass the crossings in opposite orders
    have hM : IsMarked D L g ![x, y'] ![x', y] (fun z => (z.1.rev, z.2.rev)) := by
      refine ⟨fun i => ?_, fun i k hk h₁ h₂ => rest i k hk ?_ ?_, fun ⟨i, n⟩ => ?_⟩
      · fin_cases i
        exacts [⟨hxx, hx'⟩, ⟨hlt', hy⟩]
      · fin_cases i
        exacts [h₁, h₂]
      · fin_cases i
        exacts [h₂, h₁]
      · fin_cases i <;> fin_cases n
        exacts [hc.partner_eq, hd.partner_eq, hd.symm.partner_eq, hc.symm.partner_eq]
    refine rimCount_eq_card_of_marked_plain hA h h' hs he hM hn' (κ := Fin 2)
      (F := fun _ => ![0, 1, 0]) ?_ (fun _ => rfl) ?_
      fun R hR h2 => ⟨![R 0 0, R 0 1], fun i n => ?_⟩
    · rintro ⟨i, n⟩
      fin_cases i <;> fin_cases n <;> rfl
    · intro z
      fin_cases z
      exacts [⟨0, .inl rfl⟩, ⟨0, .inr rfl⟩]
    · have e₁ : R 1 0 = R 0 0 := (hR (0, 1)).symm.trans (h2 0)
      fin_cases i <;> fin_cases n
      exacts [rfl, rfl, h2 0, e₁, (hR (0, 0)).symm, (h2 1).trans e₁]

/-- **A second move has two components.** -/
theorem rimCount_eq_two_of_secondMove (hS : IsMoveShape D U m 2 2) (hn' : D'.numCrossings = m) :
    rimCount U (D.resolution (orientedState D)) (D'.resolution (orientedState D')) = 2 ∧
      rimCount U (D'.resolution (orientedState D')) (D.resolution (orientedState D)) = 2 := by
  obtain ⟨hU, -, -, -, -, hfit, -⟩ := id hA
  obtain ⟨hn, -, -, hself, -⟩ := hS
  have get : ∀ c : Fin D.numCrossings, m ≤ (c : ℕ) →
      ∃ x y, x < L 0 ∧ y < L 1 ∧ MakeCrossing D c (g 0 x) (g 1 y) := by
    intro c hc
    obtain ⟨i, x, j, y, hx, hy, hcm⟩ := exists_places hfit h hc
    have hij : i ≠ j := fun hij => hself le_rfl c hc (by
      rcases hcm with ⟨e, e'⟩ | ⟨e, e'⟩
      exacts [by rw [e, e', h.sameArc_iff hx hy]; exact hij,
        by rw [e, e', h.sameArc_iff hy hx]; exact hij.symm])
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
    exacts [⟨x, y, hx, hy, hcm⟩, ⟨y, x, hy, hx, hcm.symm⟩]
  obtain ⟨x, y, hx, hy, hc⟩ := get ⟨m, by omega⟩ le_rfl
  obtain ⟨x', y', hx', hy', hd⟩ := get ⟨m + 1, by omega⟩ (Nat.le_succ m)
  have hcd : (⟨m, by omega⟩ : Fin D.numCrossings) ≠ ⟨m + 1, by omega⟩ := by simp
  have hall : ∀ b : Fin D.numCrossings, m ≤ (b : ℕ) →
      b = ⟨m, by omega⟩ ∨ b = ⟨m + 1, by omega⟩ := fun b hb => by
    simp only [Fin.ext_iff]
    have := b.2
    omega
  rcases lt_trichotomy x x' with hlt | rfl | hlt
  · exact rimCount_eq_two_of_ordered hA h h' hs he hn' hlt hx' hy hy' hc hd hcd hall
  · exact absurd (hc.unique hd).1 hcd
  · exact rimCount_eq_two_of_ordered hA h h' hs he hn' hlt hx hy' hy hd hc hcd.symm
      fun b hb => (hall b hb).symm

end SecondMove

end FloerLinks.OnePigment

end
