/-
The four-term combinations of chord diagrams with two and with three chords on one circle.
-/
import Canon.ChordDiagram.Space
import Canon.Lemmas.ChordDiagram.Order
import Mathlib.Tactic

/-!
# Four-term combinations of small order on one circle

A four-term combination on one circle is given by a word in which the moving chord is named once
and every other chord twice, and by the two places of the fixed chord. After renaming every chord
to the place of its first foot, the word is one of finitely many words of each length
(`ChordDiagram.exists_standard_form`), and the combinations of a given order can be listed.

With two chords, the four diagrams cancel in pairs (`ChordDiagram.standard_form_two`). With three
chords, they cancel in pairs or are the terms of one of two relations
(`ChordDiagram.standard_form_three`): the diagram with three chords side by side minus the
diagram with three parallel chords, and the diagram with two crossing chords and a chord aside,
minus twice the diagram in which one chord crosses the two others, plus the diagram with three
chords crossing pairwise (CDM, the example of Section 4.1).
-/

namespace ChordDiagram

/-- The first place at which a letter stands in a word is at most any place at which it
stands. -/
theorem idxOf_getElem_le (l : List ℕ) (j : ℕ) (hj : j < l.length) : l.idxOf l[j] ≤ j := by
  induction l generalizing j with
  | nil => simp at hj
  | cons x t ih =>
    cases j with
    | zero => simp
    | succ j =>
      have hj' : j < t.length := by simpa using hj
      simp only [List.getElem_cons_succ]
      rw [List.idxOf_cons]
      by_cases h : x == t[j]
      · simp [h]
      · simp only [h, cond_false]
        have := ih j hj'
        omega

/-- On one circle, putting a letter into a code is putting it into the only word. -/
theorem insertAt_one (w : Fin 1 → List ℕ) (c : Fin 1) (i b : ℕ) :
    insertAt w c i b = fun _ => (w 0).insertIdx i b := by
  funext d
  have hc : c = 0 := Subsingleton.elim _ _
  have hd : d = 0 := Subsingleton.elim _ _
  subst hc hd
  simp [insertAt]

/-- Equal codes give the same diagram. -/
theorem OnCircles.mk_congr {k : ℕ} {w w' : Fin k → List ℕ} (e : w = w') (h : IsCode w)
    (h' : IsCode w') : OnCircles.mk w h = OnCircles.mk w' h' := by
  subst e
  rfl

/-- The diagram obtained by putting a letter of the word into a code on one circle is also
obtained from the word in which every letter is renamed to the place of its first occurrence. -/
theorem exists_mk_insertAt_eq (w : Fin 1 → List ℕ) (c : Fin 1) (i b : ℕ) (hb : b ∈ w 0)
    (h : IsCode (insertAt w c i b)) :
    ∃ g : IsCode fun _ : Fin 1 => ((w 0).map fun x => (w 0).idxOf x).insertIdx i ((w 0).idxOf b),
      OnCircles.mk _ h = OnCircles.mk _ g := by
  have e₁ := insertAt_one w c i b
  have h' : IsCode fun _ : Fin 1 => (w 0).insertIdx i b := e₁ ▸ h
  have hmem : ∀ x ∈ flat (fun _ : Fin 1 => (w 0).insertIdx i b), x ∈ w 0 := by
    intro x hx
    obtain ⟨-, hx⟩ := mem_flat.mp hx
    rcases List.eq_or_mem_of_mem_insertIdx hx with rfl | hx
    · exact hb
    · exact hx
  have hf : ∀ x ∈ flat (fun _ : Fin 1 => (w 0).insertIdx i b),
      ∀ y ∈ flat (fun _ : Fin 1 => (w 0).insertIdx i b),
        (w 0).idxOf x = (w 0).idxOf y → x = y :=
    fun x hx y _ hxy => (List.idxOf_inj (hmem x hx)).mp hxy
  have e₂ : (fun _ : Fin 1 => ((w 0).insertIdx i b).map fun x => (w 0).idxOf x) =
      fun _ : Fin 1 => ((w 0).map fun x => (w 0).idxOf x).insertIdx i ((w 0).idxOf b) := by
    funext _
    rw [List.map_insertIdx]
  refine ⟨e₂ ▸ h'.map _ hf, ?_⟩
  rw [OnCircles.mk_congr e₁ h h', ← OnCircles.mk_map h' _ hf]
  exact OnCircles.mk_congr e₂ _ _

/-- The four diagrams of a four-term combination on one circle are given by a word in standard
form: every letter is the place of its first occurrence, so the letter at place `j` is at
most `j`. The moving letter `b'` stands in the word, and the fixed letter stands at the two
different places `i₁` and `i₂`. -/
theorem exists_standard_form (w : Fin 1 → List ℕ) (a b : ℕ) (c₁ c₂ : Fin 1) (i₁ i₂ : ℕ)
    (h₁ : IsCode (insertAt w c₁ i₁ b)) (h₂ : IsCode (insertAt w c₁ (i₁ + 1) b))
    (h₃ : IsCode (insertAt w c₂ i₂ b)) (h₄ : IsCode (insertAt w c₂ (i₂ + 1) b))
    (ha₁ : (w c₁)[i₁]? = some a) (ha₂ : (w c₂)[i₂]? = some a) (hne : (c₁, i₁) ≠ (c₂, i₂)) :
    ∃ (l : List ℕ) (b' : ℕ) (g₁ : IsCode fun _ : Fin 1 => l.insertIdx i₁ b')
      (g₂ : IsCode fun _ : Fin 1 => l.insertIdx (i₁ + 1) b')
      (g₃ : IsCode fun _ : Fin 1 => l.insertIdx i₂ b')
      (g₄ : IsCode fun _ : Fin 1 => l.insertIdx (i₂ + 1) b'),
      (∀ (j : ℕ) (hj : j < l.length), l[j] ≤ j) ∧ b' < l.length ∧ i₁ < l.length ∧
        i₂ < l.length ∧ i₁ ≠ i₂ ∧ l[i₁]? = l[i₂]? ∧
        OnCircles.mk _ h₁ = OnCircles.mk _ g₁ ∧ OnCircles.mk _ h₂ = OnCircles.mk _ g₂ ∧
        OnCircles.mk _ h₃ = OnCircles.mk _ g₃ ∧ OnCircles.mk _ h₄ = OnCircles.mk _ g₄ := by
  have hc₁ : c₁ = 0 := Subsingleton.elim _ _
  have hc₂ : c₂ = 0 := Subsingleton.elim _ _
  subst hc₁ hc₂
  have hi₁ : i₁ < (w 0).length := (List.getElem?_eq_some_iff.mp ha₁).1
  have hi₂ : i₂ < (w 0).length := (List.getElem?_eq_some_iff.mp ha₂).1
  have hb : b ∈ w 0 := by
    have hmem : b ∈ insertAt w 0 i₁ b 0 := by
      rw [insertAt_one]
      exact (List.mem_insertIdx hi₁.le).mpr (Or.inl rfl)
    have h := h₁ 0 b hmem
    rw [Fin.sum_univ_one, insertAt_one, (List.perm_insertIdx b (w 0) hi₁.le).count_eq,
      List.count_cons_self] at h
    exact List.count_pos_iff.mp (by omega)
  obtain ⟨g₁, e₁⟩ := exists_mk_insertAt_eq w 0 i₁ b hb h₁
  obtain ⟨g₂, e₂⟩ := exists_mk_insertAt_eq w 0 (i₁ + 1) b hb h₂
  obtain ⟨g₃, e₃⟩ := exists_mk_insertAt_eq w 0 i₂ b hb h₃
  obtain ⟨g₄, e₄⟩ := exists_mk_insertAt_eq w 0 (i₂ + 1) b hb h₄
  refine ⟨_, _, g₁, g₂, g₃, g₄, ?_, ?_, ?_, ?_, ?_, ?_, e₁, e₂, e₃, e₄⟩
  · intro j hj
    rw [List.getElem_map]
    exact idxOf_getElem_le (w 0) j (by simpa using hj)
  · rw [List.length_map]
    exact List.idxOf_lt_length_of_mem hb
  · rw [List.length_map]
    exact hi₁
  · rw [List.length_map]
    exact hi₂
  · intro h
    exact hne (by rw [h])
  · rw [List.getElem?_map, List.getElem?_map, ha₁, ha₂]

/-- The order of the diagram on one circle obtained by putting a letter into a word. -/
theorem OnCircles.order_mk_insertIdx {l : List ℕ} {i b : ℕ} (hi : i ≤ l.length)
    (h : IsCode fun _ : Fin 1 => l.insertIdx i b) :
    (OnCircles.mk _ h).order = (l.length + 1) / 2 := by
  rw [OnCircles.order_mk, Fin.sum_univ_one, List.length_insertIdx_of_le_length hi]

/-- The four diagrams of a four-term combination on one circle have at least two chords, the
fixed chord and the moving chord; their code has an even number of letters. -/
theorem two_le_order_of_standard_form {l : List ℕ} {b i₁ i₂ : ℕ}
    (g₁ : IsCode fun _ : Fin 1 => l.insertIdx i₁ b) (hi₁ : i₁ < l.length) (hi₂ : i₂ < l.length)
    (hne : i₁ ≠ i₂) : 2 ≤ (l.length + 1) / 2 ∧ l.length + 1 = 2 * ((l.length + 1) / 2) := by
  have h := g₁.length_flat
  rw [length_flat, Fin.sum_univ_one, List.length_insertIdx_of_le_length hi₁.le] at h
  omega

/-- The four-term combinations of diagrams with two chords on one circle: for every word in
standard form, the first of the four diagrams is the fourth and the second is the third. -/
theorem standard_form_two : ∀ (x₁ : Fin 2) (x₂ b i₁ i₂ : Fin 3), i₁ ≠ i₂ →
    [0, (x₁ : ℕ), (x₂ : ℕ)][(i₁ : ℕ)]? = [0, (x₁ : ℕ), (x₂ : ℕ)][(i₂ : ℕ)]? →
    IsCode (fun _ : Fin 1 => [0, (x₁ : ℕ), (x₂ : ℕ)].insertIdx (i₁ : ℕ) (b : ℕ)) →
    codes (fun _ : Fin 1 => [0, (x₁ : ℕ), (x₂ : ℕ)].insertIdx (i₁ : ℕ) (b : ℕ)) =
        codes (fun _ : Fin 1 => [0, (x₁ : ℕ), (x₂ : ℕ)].insertIdx ((i₂ : ℕ) + 1) (b : ℕ)) ∧
      codes (fun _ : Fin 1 => [0, (x₁ : ℕ), (x₂ : ℕ)].insertIdx ((i₁ : ℕ) + 1) (b : ℕ)) =
        codes (fun _ : Fin 1 => [0, (x₁ : ℕ), (x₂ : ℕ)].insertIdx (i₂ : ℕ) (b : ℕ)) := by
  decide

/-- Four values of `c` on words of six letters cancel in pairs or are the values on the terms of
one of the two four-term relations of order three. -/
abbrev RelationThree {α : Type*} (c : List ℕ → α) (S₁ S₂ S₃ S₄ : α) : Prop :=
  (S₁ = S₄ ∧ S₂ = S₃) ∨
    (S₂ = S₃ ∧ ((S₁ = c [0, 0, 1, 1, 2, 2] ∧ S₄ = c [0, 0, 1, 2, 2, 1]) ∨
      (S₁ = c [0, 0, 1, 2, 2, 1] ∧ S₄ = c [0, 0, 1, 1, 2, 2]))) ∨
    (S₁ = S₄ ∧ ((S₂ = c [0, 0, 1, 1, 2, 2] ∧ S₃ = c [0, 0, 1, 2, 2, 1]) ∨
      (S₂ = c [0, 0, 1, 2, 2, 1] ∧ S₃ = c [0, 0, 1, 1, 2, 2]))) ∨
    (S₂ = c [0, 1, 0, 2, 1, 2] ∧ S₄ = c [0, 1, 0, 2, 1, 2] ∧
      ((S₁ = c [0, 0, 1, 2, 1, 2] ∧ S₃ = c [0, 1, 2, 0, 1, 2]) ∨
        (S₁ = c [0, 1, 2, 0, 1, 2] ∧ S₃ = c [0, 0, 1, 2, 1, 2]))) ∨
    (S₁ = c [0, 1, 0, 2, 1, 2] ∧ S₃ = c [0, 1, 0, 2, 1, 2] ∧
      ((S₂ = c [0, 0, 1, 2, 1, 2] ∧ S₄ = c [0, 1, 2, 0, 1, 2]) ∨
        (S₂ = c [0, 1, 2, 0, 1, 2] ∧ S₄ = c [0, 0, 1, 2, 1, 2])))

/-- Four sets of standard codes of diagrams with three chords on one circle, taken with the
signs `+ - + -`, cancel in pairs, or are the terms of one of the two four-term relations of order
three: the diagram `0 0 1 1 2 2` minus the diagram `0 0 1 2 2 1`, with a third diagram that
cancels, or the diagram `0 0 1 2 1 2` minus twice the diagram `0 1 0 2 1 2` plus the diagram
`0 1 2 0 1 2`. -/
abbrev IsRelationThree (S₁ S₂ S₃ S₄ : Finset (Fin 1 → List ℕ)) : Prop :=
  RelationThree (fun l => codes ![l]) S₁ S₂ S₃ S₄

/-- A word with its letters renamed to the places where they first stand. -/
private def standardWord (l : List ℕ) : List ℕ :=
  l.map fun a => l.idxOf a

/-- One of the standard forms of the rotations of a word, chosen by reading them as numbers. It
is quicker to compute than the set of all of them. -/
private def leastWord (l : List ℕ) : List ℕ :=
  (List.range l.length).foldl
    (fun m r => if (standardWord (l.rotate r)).foldl (fun n a => 7 * n + a) 0 <
      m.foldl (fun n a => 7 * n + a) 0 then standardWord (l.rotate r) else m) (standardWord l)

/-- The least word of a word has the codes of the word. -/
private theorem codes_leastWord (l : List ℕ) : codes ![leastWord l] = codes ![l] := by
  have hs : ∀ v : List ℕ, codes ![standardWord v] = codes ![v] := fun v => by
    have hv : flat ![v] = v := by simp [flat]
    have h := codes_map ![v] (fun a => v.idxOf a) fun x hx y _ e =>
      (List.idxOf_inj (hv ▸ hx)).mp e
    convert h using 2
    funext d
    fin_cases d
    rfl
  have hr : ∀ r, codes ![standardWord (l.rotate r)] = codes ![l] := fun r => by
    rw [hs]
    refine (congrArg codes (funext fun d => ?_)).trans (codes_rotate ![l] fun _ => r)
    fin_cases d
    rfl
  have : ∀ (R : List ℕ) (m : List ℕ), codes ![m] = codes ![l] → codes ![R.foldl
      (fun m r => if (standardWord (l.rotate r)).foldl (fun n a => 7 * n + a) 0 <
        m.foldl (fun n a => 7 * n + a) 0 then standardWord (l.rotate r) else m) m] = codes ![l] := by
    intro R
    induction R with
    | nil => exact fun m hm => hm
    | cons r R ih =>
      intro m hm
      rw [List.foldl_cons]
      exact ih _ (by split <;> simp [hr, hm])
  exact this _ _ (hs l)

/-- A word into which a letter is inserted gives a code exactly when the letter put in front
does. -/
private theorem isCode_cons_of_insertIdx {l : List ℕ} {i b : ℕ} (hi : i ≤ l.length)
    (h : IsCode fun _ : Fin 1 => l.insertIdx i b) : IsCode fun _ : Fin 1 => b :: l := by
  intro c a ha
  have hp : (l.insertIdx i b).Perm (b :: l) := List.perm_insertIdx b l hi
  simpa [hp.count_eq] using h c a (hp.mem_iff.2 ha)

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
/-- The check of `standard_form_three`, with the places of the fixed chord chosen after the few
admissible words: choosing all seven numbers at once is slow to check. -/
private theorem standard_form_three_check : ∀ (x₁ : Fin 2) (x₂ : Fin 3) (x₃ : Fin 4)
    (x₄ b : Fin 5),
    IsCode (fun _ : Fin 1 => [(b : ℕ), 0, (x₁ : ℕ), (x₂ : ℕ), (x₃ : ℕ), (x₄ : ℕ)]) →
    ∀ i₁ i₂ : Fin 5, i₁ ≠ i₂ →
    [0, (x₁ : ℕ), (x₂ : ℕ), (x₃ : ℕ), (x₄ : ℕ)][(i₁ : ℕ)]? =
      [0, (x₁ : ℕ), (x₂ : ℕ), (x₃ : ℕ), (x₄ : ℕ)][(i₂ : ℕ)]? →
    RelationThree leastWord
      (leastWord ([0, (x₁ : ℕ), (x₂ : ℕ), (x₃ : ℕ), (x₄ : ℕ)].insertIdx (i₁ : ℕ) (b : ℕ)))
      (leastWord ([0, (x₁ : ℕ), (x₂ : ℕ), (x₃ : ℕ), (x₄ : ℕ)].insertIdx ((i₁ : ℕ) + 1) (b : ℕ)))
      (leastWord ([0, (x₁ : ℕ), (x₂ : ℕ), (x₃ : ℕ), (x₄ : ℕ)].insertIdx (i₂ : ℕ) (b : ℕ)))
      (leastWord ([0, (x₁ : ℕ), (x₂ : ℕ), (x₃ : ℕ), (x₄ : ℕ)].insertIdx ((i₂ : ℕ) + 1) (b : ℕ))) := by
  decide +kernel

/-- The four-term combinations of diagrams with three chords on one circle: for every word in
standard form, the four diagrams cancel in pairs or are the terms of one of the two four-term
relations of order three. -/
theorem standard_form_three : ∀ (x₁ : Fin 2) (x₂ : Fin 3) (x₃ : Fin 4) (x₄ b i₁ i₂ : Fin 5),
    i₁ ≠ i₂ →
    [0, (x₁ : ℕ), (x₂ : ℕ), (x₃ : ℕ), (x₄ : ℕ)][(i₁ : ℕ)]? =
      [0, (x₁ : ℕ), (x₂ : ℕ), (x₃ : ℕ), (x₄ : ℕ)][(i₂ : ℕ)]? →
    IsCode (fun _ : Fin 1 =>
      [0, (x₁ : ℕ), (x₂ : ℕ), (x₃ : ℕ), (x₄ : ℕ)].insertIdx (i₁ : ℕ) (b : ℕ)) →
    IsRelationThree
      (codes fun _ : Fin 1 =>
        [0, (x₁ : ℕ), (x₂ : ℕ), (x₃ : ℕ), (x₄ : ℕ)].insertIdx (i₁ : ℕ) (b : ℕ))
      (codes fun _ : Fin 1 =>
        [0, (x₁ : ℕ), (x₂ : ℕ), (x₃ : ℕ), (x₄ : ℕ)].insertIdx ((i₁ : ℕ) + 1) (b : ℕ))
      (codes fun _ : Fin 1 =>
        [0, (x₁ : ℕ), (x₂ : ℕ), (x₃ : ℕ), (x₄ : ℕ)].insertIdx (i₂ : ℕ) (b : ℕ))
      (codes fun _ : Fin 1 =>
        [0, (x₁ : ℕ), (x₂ : ℕ), (x₃ : ℕ), (x₄ : ℕ)].insertIdx ((i₂ : ℕ) + 1) (b : ℕ)) :=
  fun x₁ x₂ x₃ x₄ b i₁ i₂ hne he h => by
  have key := standard_form_three_check x₁ x₂ x₃ x₄ b
    (isCode_cons_of_insertIdx (by simp) h) i₁ i₂ hne he
  have hc : ∀ {u v : List ℕ}, leastWord u = leastWord v → codes ![u] = codes ![v] :=
    fun {u v} e => by rw [← codes_leastWord u, e, codes_leastWord]
  have hp : ∀ w : List ℕ, (fun _ : Fin 1 => w) = ![w] := fun w =>
    funext fun d => by fin_cases d; rfl
  simp only [hp]
  exact Or.imp (And.imp hc hc) (Or.imp (And.imp hc (Or.imp (And.imp hc hc) (And.imp hc hc)))
    (Or.imp (And.imp hc (Or.imp (And.imp hc hc) (And.imp hc hc)))
      (Or.imp (And.imp hc (And.imp hc (Or.imp (And.imp hc hc) (And.imp hc hc))))
        (And.imp hc (And.imp hc (Or.imp (And.imp hc hc) (And.imp hc hc))))))) key

end ChordDiagram
