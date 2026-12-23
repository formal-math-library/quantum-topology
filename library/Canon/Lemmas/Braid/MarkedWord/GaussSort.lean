/-
The chord diagram of the closure of a marked braid word is that of its Gauss word.
-/
import Canon.Lemmas.Braid.MarkedWord.GaussCode
import Canon.Lemmas.Braid.MarkedWord.ContactsSlot
import Canon.Lemmas.ChordDiagram.Endpoints

/-!
# Sorting the feet of the chords of a marked word

`Braid.MarkedWord.chordDiagramFrom w k₀` is defined by the coordinates of the feet of the chords
along the closed strand: the number of the turn times the length of the word, plus the place of
the marked letter. Sorting the feet by these coordinates lists the marks turn after turn, in the
order of the word within a turn: the Gauss word `(ev w).gauss k₀`.

## Main definitions

* `Braid.MarkedWord.turnFeet`: the feet of the chords met during one turn.

## Main results

* `Braid.MarkedWord.IsMarked.mem_contacts`, `Braid.MarkedWord.IsMarked.eq_of_mem_contacts`,
  `Braid.MarkedWord.IsMarked.pairwise_contacts`: the contacts of a marked word are the contacts
  of its marks, in the order of their places; the contact of a mark joins the slots in which the
  two strands at its letter start the word.
* `Braid.MarkedWord.chordDiagramFrom_eq_mk`: the chord diagram of the closure of a marked word
  with one cycle is the chord diagram of its Gauss word.
-/

namespace Braid

namespace MarkedWord

variable {n k : ℕ}

/-! ### The contacts of the marks -/

/-- The contact of a mark of a marked word: the slots of the two strands at its letter. -/
theorem IsMarked.mem_contacts {w : MarkedWord n k} (hw : w.IsMarked) (j : Fin k) :
    (j, w.slotAt (hw.idx j) true, w.slotAt (hw.idx j) false) ∈ contacts w := by
  rw [contacts_eq_filterMap, List.mem_filterMap]
  refine ⟨hw.idx j, List.mem_finRange _, ?_⟩
  simp only [hw.get_idx j]

/-- A contact of a marked word joins the slots of the two strands at the letter of its mark. -/
theorem IsMarked.eq_of_mem_contacts {w : MarkedWord n k} (hw : w.IsMarked)
    {c : Fin k × Fin n × Fin n} (hc : c ∈ contacts w) :
    c = (c.1, w.slotAt (hw.idx c.1) true, w.slotAt (hw.idx c.1) false) := by
  rw [contacts_eq_filterMap, List.mem_filterMap] at hc
  obtain ⟨l, -, hl⟩ := hc
  cases hx : (w.get l).2 with
  | inl b =>
    simp only [hx] at hl
    exact absurd hl (by simp)
  | inr j =>
    simp only [hx] at hl
    have hc' : c = (j, w.slotAt l true, w.slotAt l false) := (Option.some.inj hl).symm
    have hl' : l = hw.idx j := hw.idx_eq hx
    subst hc'
    rw [hl']

/-- The contacts of a marked word are listed in the order of the places of their marks. -/
theorem IsMarked.pairwise_contacts {w : MarkedWord n k} (hw : w.IsMarked) :
    (contacts w).Pairwise fun c c' => w.markIdx c.1 < w.markIdx c'.1 := by
  rw [contacts_eq_filterMap, List.pairwise_filterMap]
  refine (List.pairwise_lt_finRange w.length).imp ?_
  intro l l' hll' c hc c' hc'
  have key : ∀ (l : Fin w.length) (c : Fin k × Fin n × Fin n),
      (match (w.get l).2 with
        | Sum.inr j => some (j, w.slotAt l true, w.slotAt l false)
        | Sum.inl _ => none) = some c → (l : ℕ) = w.markIdx c.1 := by
    intro l c hc
    cases hx : (w.get l).2 with
    | inl b =>
      simp only [hx] at hc
      exact absurd hc (by simp)
    | inr j =>
      simp only [hx] at hc
      rw [← Option.some.inj hc]
      exact hw.eq_markIdx hx
  rw [← key l c hc, ← key l' c' hc']
  exact hll'

/-! ### The feet met during a turn -/

/-- Along a permutation with one cycle, the closed strand that starts in the slot `k₀` is after
`τ < n` turns in a slot that it reaches after `τ` turns and not before. -/
theorem turnFrom_pow_apply {π : Equiv.Perm (Fin n)} {k₀ : Fin n} (hc : ∀ s, π.SameCycle k₀ s)
    {τ : ℕ} (hτ : τ < n) : turnFrom π k₀ ((π ^ τ) k₀) = τ := by
  have hcyc : π.IsCycleOn ((Finset.univ : Finset (Fin n)) : Set (Fin n)) :=
    ⟨by simp, fun x _ y _ => (hc x).symm.trans (hc y)⟩
  have hex : ∃ τ', τ' < n ∧ (π ^ τ') k₀ = (π ^ τ) k₀ := ⟨τ, hτ, rfl⟩
  have hspec := Nat.find_spec hex
  rw [turnFrom, dif_pos hex]
  have hmod := (hcyc.pow_apply_eq_pow_apply (Finset.mem_univ k₀)).mp hspec.2
  rw [Finset.card_univ, Fintype.card_fin] at hmod
  exact Nat.ModEq.eq_of_lt_of_lt hmod hspec.1 hτ

/-- The foot of a contact met by the strand that starts a turn in the slot `x`: the left foot
of the chord if `x` is the left slot of the contact, the right foot if it is the right slot. -/
def footOf (x : Fin n) (c : Fin k × Fin n × Fin n) : Option (Fin k × Bool) :=
  if c.2.1 = x then some (c.1, true) else if c.2.2 = x then some (c.1, false) else none

/-- The feet met during one turn by the strand that starts the turn in the slot `x`, in the
order of the contacts. -/
def turnFeet (cs : List (Fin k × Fin n × Fin n)) (x : Fin n) : List (Fin k × Bool) :=
  cs.filterMap (footOf x)

/-- The foot of a contact is a foot of the chord of its mark, at the slot of the turn. -/
theorem footOf_eq_some {x : Fin n} {c : Fin k × Fin n × Fin n} {y : Fin k × Bool}
    (h : footOf x c = some y) :
    y.1 = c.1 ∧ (if y.2 then c.2.1 else c.2.2) = x := by
  unfold footOf at h
  split_ifs at h with h1 h2
  · obtain rfl := Option.some.inj h
    exact ⟨rfl, h1⟩
  · obtain rfl := Option.some.inj h
    exact ⟨rfl, h2⟩

/-- The marks of the feet met during a turn are the marks met during the turn. -/
theorem map_fst_turnFeet (cs : List (Fin k × Fin n × Fin n)) (x : Fin n) :
    (turnFeet cs x).map Prod.fst = Data.turnMarks cs x := by
  unfold turnFeet Data.turnMarks
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.filterMap_cons, List.filter_cons]
    by_cases h1 : c.2.1 = x
    · simp [footOf, h1, ih]
    · by_cases h2 : c.2.2 = x
      · simp [footOf, h1, h2, ih]
      · simp [footOf, h1, h2, ih]

/-- In a marked word with one cycle, a foot met in the turn number `τ` lies at the place of its
mark in that turn. -/
theorem IsMarked.foot_eq_of_mem_turnFeet {w : MarkedWord n k} (hw : w.IsMarked) {k₀ : Fin n}
    (hc : ∀ s, w.perm.SameCycle k₀ s) {τ : ℕ} (hτ : τ < n) {y : Fin k × Bool}
    (hy : y ∈ turnFeet (contacts w) ((w.perm ^ τ) k₀)) :
    w.foot k₀ y.1 y.2 = τ * w.length + w.markIdx y.1 := by
  obtain ⟨c, hcm, hcy⟩ := List.mem_filterMap.mp hy
  obtain ⟨h1, h2⟩ := footOf_eq_some hcy
  have hceq := hw.eq_of_mem_contacts hcm
  have hslot : w.slotAt (hw.idx y.1) y.2 = (w.perm ^ τ) k₀ := by
    rw [h1, ← h2]
    cases y.2
    · exact (congrArg (fun c => c.2.2) hceq).symm
    · exact (congrArg (fun c => c.2.1) hceq).symm
  rw [hw.foot_eq k₀ y.1 y.2, hslot, turnFrom_pow_apply hc hτ]

/-! ### The chord diagram -/

/-- The chord diagram of the closure of a marked word is the chord diagram of its Gauss word. -/
theorem chordDiagramFrom_eq_mk (w : MarkedWord n k) (hw : w.IsMarked) (k₀ : Fin n)
    (hc : ∀ s, w.perm.SameCycle k₀ s) :
    w.chordDiagramFrom k₀ = ChordDiagram.OnCircles.mk
      (fun _ : Fin 1 => ((ev w).gauss k₀).map Fin.val)
      ((ev w).isCode_gauss k₀ (valid_ev w hw k₀ hc)) := by
  -- the list of the feet, turn after turn
  obtain ⟨l, hl⟩ : ∃ l : List (Fin k × Bool),
      l = (List.range n).flatMap fun τ => turnFeet (contacts w) ((w.perm ^ τ) k₀) := ⟨_, rfl⟩
  have hmap : l.map Prod.fst = (ev w).gauss k₀ := by
    rw [hl, List.map_flatMap]
    simp only [map_fst_turnFeet]
    rfl
  -- every foot is in the list
  have hmem : ∀ y : Fin k × Bool, y ∈ l := by
    rintro ⟨j, b⟩
    have hspec := turnFrom_spec (hc (w.slotAt (hw.idx j) b))
    have hlt : turnFrom w.perm k₀ (w.slotAt (hw.idx j) b) < n :=
      lt_of_lt_of_le hspec.2 (by simpa using Function.minimalPeriod_le_card (f := w.perm) (x := k₀))
    rw [hl, List.mem_flatMap]
    refine ⟨_, List.mem_range.mpr hlt, List.mem_filterMap.mpr ⟨_, hw.mem_contacts j, ?_⟩⟩
    rw [hspec.1, footOf]
    cases b
    · rw [if_neg (slotAt_true_ne_false w _), if_pos rfl]
    · rw [if_pos rfl]
  -- the feet increase along the list
  have hpair : l.Pairwise fun y z => ((w.foot k₀ y.1 y.2 : ℕ) : ℝ) < (w.foot k₀ z.1 z.2 : ℕ) := by
    rw [hl, List.pairwise_flatMap]
    refine ⟨fun τ hτ => ?_, ?_⟩
    · have hτ' := List.mem_range.mp hτ
      rw [turnFeet, List.pairwise_filterMap]
      refine hw.pairwise_contacts.imp_of_mem ?_
      intro c c' hcm hcm' hlt y hy z hz
      rw [hw.foot_eq_of_mem_turnFeet hc hτ' (List.mem_filterMap.mpr ⟨c, hcm, hy⟩),
        hw.foot_eq_of_mem_turnFeet hc hτ' (List.mem_filterMap.mpr ⟨c', hcm', hz⟩),
        (footOf_eq_some hy).1, (footOf_eq_some hz).1]
      exact Nat.cast_lt.mpr (by omega)
    · refine List.pairwise_lt_range.imp_of_mem ?_
      intro τ τ' hτ hτ' hlt y hy z hz
      rw [hw.foot_eq_of_mem_turnFeet hc (List.mem_range.mp hτ) hy,
        hw.foot_eq_of_mem_turnFeet hc (List.mem_range.mp hτ') hz]
      have h1 : (τ + 1) * w.length ≤ τ' * w.length := Nat.mul_le_mul_right _ hlt
      have h2 := hw.markIdx_lt y.1
      rw [Nat.succ_mul] at h1
      exact Nat.cast_lt.mpr (by omega)
  have hwords : ChordDiagram.endpointWords (fun j b => ((0 : Fin 1), (w.foot k₀ j b : ℝ))) =
      fun _ => ((ev w).gauss k₀).map Fin.val := by
    funext c
    rw [ChordDiagram.endpointWords_eq_map_of_pairwise_lt _ c (l := l)
      (fun y => ⟨fun _ => Subsingleton.elim _ _, fun _ => hmem y⟩) hpair, ← hmap, List.map_map]
    rfl
  unfold chordDiagramFrom ChordDiagram.ofEndpoints
  congr 1

end MarkedWord

end Braid
