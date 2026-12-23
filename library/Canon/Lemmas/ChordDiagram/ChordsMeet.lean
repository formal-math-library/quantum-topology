/-
Isolated chords of a chord diagram on one circle, in terms of chords that meet.
-/
import Canon.Lemmas.ChordDiagram.Deframe
import Mathlib.Tactic

/-!
# Chords that meet, and isolated chords

Two chords of a chord diagram on a circle meet when their feet alternate along the circle. In a
Gauss code of the diagram this says that the names `a b a b` or `b a b a` follow each other in
the word, other names possibly between them. A chord is isolated when it meets no other chord.

## Main results

* `ChordDiagram.sublist_alternate_iff_count_eq_one`: in a word `l₁ a l₂ a l₃`, a chord `b` meets
  the chord `a` exactly when it has exactly one foot in the stretch `l₂`.
* `ChordDiagram.OnCircles.hasIsolatedChord_iff_exists_meets_no_other`: a diagram on one circle has
  an isolated chord, in the sense of `ChordDiagram.OnCircles.HasIsolatedChord` (one of the two
  arcs between the feet is closed under chords), exactly when some chord of one of its Gauss
  codes meets no other chord.
-/

namespace ChordDiagram

/-- In a word without the letter `a`, erasing the letters other than `a` and `b` leaves the
occurrences of `b`. -/
theorem filter_eq_or_eq_of_notMem {l : List ℕ} {a b : ℕ} (ha : a ∉ l) :
    l.filter (fun x => decide (x = a) || decide (x = b)) = List.replicate (l.count b) b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : x ≠ a := fun h => ha (h ▸ List.mem_cons_self)
    have ha' : a ∉ l := fun h => ha (List.mem_cons_of_mem _ h)
    by_cases hxb : x = b
    · subst hxb
      simp [ih ha', List.replicate_succ]
    · simp [hx, hxb, ih ha']

/-- A word in which the letter `a` occurs exactly twice reads `l₁ a l₂ a l₃`, with no `a` in the
three stretches. -/
theorem exists_eq_append_cons_append_cons_of_count_eq_two {l : List ℕ} {a : ℕ}
    (h : l.count a = 2) :
    ∃ l₁ l₂ l₃ : List ℕ, l = l₁ ++ a :: (l₂ ++ a :: l₃) ∧ a ∉ l₁ ∧ a ∉ l₂ ∧ a ∉ l₃ := by
  have ha : a ∈ l := List.count_pos_iff.mp (by omega)
  obtain ⟨l₁, t, rfl, h1⟩ := List.eq_append_cons_of_mem ha
  have ht : t.count a = 1 := by
    simpa [List.count_append, List.count_eq_zero_of_not_mem h1] using h
  have ha' : a ∈ t := List.count_pos_iff.mp (by omega)
  obtain ⟨l₂, l₃, rfl, h2⟩ := List.eq_append_cons_of_mem ha'
  refine ⟨l₁, l₂, l₃, rfl, h1, h2, ?_⟩
  have h3 : l₃.count a = 0 := by
    simpa [List.count_append, List.count_eq_zero_of_not_mem h2] using ht
  exact List.count_eq_zero.mp h3

/-- In a word `l₁ a l₂ a l₃` with no further `a`, a letter `b` other than `a` that occurs exactly
twice alternates with `a`, that is, `a b a b` or `b a b a` is a subsequence of the word, exactly
when `b` occurs exactly once in the stretch `l₂` between the two letters `a`. -/
theorem sublist_alternate_iff_count_eq_one {l₁ l₂ l₃ : List ℕ} {a b : ℕ} (h₁ : a ∉ l₁)
    (h₂ : a ∉ l₂) (h₃ : a ∉ l₃) (hab : b ≠ a)
    (hb : (l₁ ++ a :: (l₂ ++ a :: l₃)).count b = 2) :
    ([a, b, a, b].Sublist (l₁ ++ a :: (l₂ ++ a :: l₃)) ∨
      [b, a, b, a].Sublist (l₁ ++ a :: (l₂ ++ a :: l₃))) ↔ l₂.count b = 1 := by
  have hba : a ≠ b := fun h => hab h.symm
  have hf : (l₁ ++ a :: (l₂ ++ a :: l₃)).filter (fun x => decide (x = a) || decide (x = b))
      = List.replicate (l₁.count b) b ++
        a :: (List.replicate (l₂.count b) b ++ a :: List.replicate (l₃.count b) b) := by
    simp [List.filter_append, filter_eq_or_eq_of_notMem h₁,
      filter_eq_or_eq_of_notMem h₂, filter_eq_or_eq_of_notMem h₃]
  have hc : l₁.count b + l₂.count b + l₃.count b = 2 := by
    simpa [List.count_append, List.count_cons, hba, add_assoc] using hb
  have key : ∀ t : List ℕ, t.length = 4 → t.filter (fun x => decide (x = a) || decide (x = b)) = t →
      t.Sublist (l₁ ++ a :: (l₂ ++ a :: l₃)) →
      t = List.replicate (l₁.count b) b ++
        a :: (List.replicate (l₂.count b) b ++ a :: List.replicate (l₃.count b) b) := by
    intro t ht htf hs
    have h := hs.filter (fun x => decide (x = a) || decide (x = b))
    rw [htf, hf] at h
    refine h.eq_of_length ?_
    simp only [ht, List.length_append, List.length_cons, List.length_replicate]
    omega
  generalize l₁.count b = c₁ at hf hc key
  generalize l₂.count b = c₂ at hf hc key
  generalize l₃.count b = c₃ at hf hc key
  obtain rfl : c₃ = 2 - c₁ - c₂ := by omega
  have hc₁ : c₁ ≤ 2 := by omega
  have hc₂ : c₂ ≤ 2 := by omega
  constructor
  · rintro (h | h)
    · have e := key _ rfl (by simp [hab, hba]) h
      interval_cases c₁ <;> interval_cases c₂ <;>
        first
        | rfl
        | omega
        | simp [List.replicate, hab, hba] at e
    · have e := key _ rfl (by simp [hab, hba]) h
      interval_cases c₁ <;> interval_cases c₂ <;>
        first
        | rfl
        | omega
        | simp [List.replicate, hab, hba] at e
  · rintro rfl
    have hs := List.filter_sublist (p := fun x => decide (x = a) || decide (x = b))
      (l := l₁ ++ a :: (l₂ ++ a :: l₃))
    rw [hf] at hs
    interval_cases c₁
    · exact Or.inl (by simpa [List.replicate] using hs)
    · exact Or.inr (by simpa [List.replicate] using hs)
    · omega

/-- In a Gauss code on one circle every letter of the word occurs exactly twice. -/
theorem IsCode.count_eq_two {w : Fin 1 → List ℕ} (hw : IsCode w) {x : ℕ} (hx : x ∈ w 0) :
    (w 0).count x = 2 := by
  simpa using hw 0 x hx

/-- A Gauss code on one circle in which some chord `a` meets no other chord `b`, that is, neither
`a b a b` nor `b a b a` is a subsequence of the word, gives a diagram with an isolated chord: one
of the two arcs between the feet of `a` is closed under chords. -/
theorem OnCircles.hasIsolatedChord_mk_of_meets_no_other {w : Fin 1 → List ℕ} (hw : IsCode w)
    {a : ℕ} (ha : a ∈ w 0)
    (hno : ∀ b ∈ w 0, b ≠ a → ¬ ([a, b, a, b].Sublist (w 0) ∨ [b, a, b, a].Sublist (w 0))) :
    (OnCircles.mk w hw).HasIsolatedChord := by
  obtain ⟨l₁, l₂, l₃, hl, h1, h2, h3⟩ :=
    exists_eq_append_cons_append_cons_of_count_eq_two (hw.count_eq_two ha)
  have hrot : w 0 ~r a :: (l₂ ++ a :: (l₃ ++ l₁)) := by
    rw [hl]
    refine ⟨l₁.length, ?_⟩
    rw [List.rotate_append_length_eq]
    simp
  refine OnCircles.hasIsolatedChord_mk_of_isRotated hw hrot fun x hx => ?_
  have hxa : x ≠ a := fun h => h2 (h ▸ hx)
  have hxw : x ∈ w 0 := by
    rw [hl]
    simp [hx]
  have hx2 := hw.count_eq_two hxw
  have hmeet := hno x hxw hxa
  rw [hl] at hx2 hmeet
  rw [sublist_alternate_iff_count_eq_one h1 h2 h3 hxa hx2] at hmeet
  have hpos := List.count_pos_iff.mpr hx
  have hle : l₂.count x ≤ 2 := by
    simp only [List.count_append, List.count_cons] at hx2
    omega
  omega

/-- A chord diagram on one circle with an isolated chord, that is, a chord one of whose arcs is
closed under chords, has a Gauss code in which some chord `a` meets no other chord `b`: neither
`a b a b` nor `b a b a` is a subsequence of the word. -/
theorem OnCircles.HasIsolatedChord.exists_meets_no_other {D : OnCircles 1}
    (h : D.HasIsolatedChord) :
    ∃ (w : Fin 1 → List ℕ) (hw : IsCode w), OnCircles.mk w hw = D ∧ ∃ a ∈ w 0, ∀ b ∈ w 0,
      b ≠ a → ¬ ([a, b, a, b].Sublist (w 0) ∨ [b, a, b, a].Sublist (w 0)) := by
  obtain ⟨w, hw, c, a, s, v, hc, hs⟩ := OnCircles.hasIsolatedChord_iff_exists.mp h
  obtain ⟨hcode, hD⟩ := OnCircles.exists_mk_of_mem hw
  obtain rfl : c = 0 := Subsingleton.elim _ _
  have ha : a ∈ w 0 := by
    rw [hc]
    exact List.mem_cons_self
  have ha2 := hcode.count_eq_two ha
  rw [hc] at ha2
  have has : a ∉ s := by
    intro hmem
    have := List.count_pos_iff.mpr hmem
    simp [List.count_append] at ha2
    omega
  have hav : a ∉ v := by
    intro hmem
    have := List.count_pos_iff.mpr hmem
    simp [List.count_append] at ha2
    omega
  refine ⟨w, hcode, hD, a, ha, fun b hb hba => ?_⟩
  have hb2 := hcode.count_eq_two hb
  rw [hc] at hb2 ⊢
  have hiff := sublist_alternate_iff_count_eq_one (l₁ := []) (List.not_mem_nil) has hav hba
    (by simpa using hb2)
  simp only [List.nil_append] at hiff
  rw [hiff]
  by_cases hbs : b ∈ s
  · rw [hs b hbs]
    decide
  · rw [List.count_eq_zero_of_not_mem hbs]
    decide

/-- A chord diagram on one circle has an isolated chord, that is, a chord one of whose arcs is
closed under chords, exactly when in one of its Gauss codes some chord `a` meets no other chord
`b`: neither `a b a b` nor `b a b a` is a subsequence of the word. -/
theorem OnCircles.hasIsolatedChord_iff_exists_meets_no_other (D : OnCircles 1) :
    D.HasIsolatedChord ↔ ∃ (w : Fin 1 → List ℕ) (hw : IsCode w), OnCircles.mk w hw = D ∧
      ∃ a ∈ w 0, ∀ b ∈ w 0, b ≠ a →
        ¬ ([a, b, a, b].Sublist (w 0) ∨ [b, a, b, a].Sublist (w 0)) := by
  constructor
  · exact fun h => h.exists_meets_no_other
  · rintro ⟨w, hw, rfl, a, ha, hno⟩
    exact OnCircles.hasIsolatedChord_mk_of_meets_no_other hw ha hno

end ChordDiagram
