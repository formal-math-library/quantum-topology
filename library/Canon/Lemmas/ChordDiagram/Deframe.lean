/-
Lemmas on the deframing of chord diagrams: making chords isolated in Gauss codes.
-/
import Canon.ChordDiagram.Deframing
import Canon.Lemmas.ChordDiagram.Splice

/-!
# Making chords isolated, and the deframing of a Gauss code

The deframing of a chord diagram is defined through a Gauss code `w` of the diagram, as the
alternating sum over sets `S` of self letters of the classes of the codes `isolate w S`: the case
`ε = -1` of the sums with weights `ε ^ |S|` (`ChordDiagram.OnCircles.isolateSum`). This file
proves that

* the sum does not depend on the code (`ChordDiagram.OnCircles.isolateSum_mk`): it does not
  change when the words are rotated, because an isolated chord can be moved along its circle
  modulo the four-term relations (`ChordDiagram.Space.ofWords_update_swap`), nor when the letters
  are renamed;
* the sum respects the four-term relations, for every `ε`
  (`ChordDiagram.OnCircles.fourTerm_le_ker_isolateSum`);
* the deframing of a diagram with an isolated chord is zero
  (`ChordDiagram.OnCircles.isolateSum_neg_one_eq_zero_of_hasIsolatedChord`);
* modulo the one-term relations the sum is the diagram itself
  (`ChordDiagram.OnCircles.toReduced_isolateSum`), and it is homogeneous of the same degree
  (`ChordDiagram.OnCircles.isolateSum_mem_degree`).
-/

noncomputable section

namespace ChordDiagram

variable {k : ℕ}

/-! ### Making chords isolated in one word -/

/-- Unfolding `isolateAux` on a word with a first letter. -/
theorem isolateAux_cons (S seen : Finset ℕ) (x : ℕ) (l : List ℕ) :
    isolateAux S seen (x :: l)
      = (if x ∈ S then (if x ∈ seen then [] else [x, x]) else [x])
        ++ isolateAux S (insert x seen) l := rfl

/-- `isolateAux` on a concatenation: the second word is treated with the letters of the first
counted as seen. -/
theorem isolateAux_append (S seen : Finset ℕ) (l₁ l₂ : List ℕ) :
    isolateAux S seen (l₁ ++ l₂)
      = isolateAux S seen l₁ ++ isolateAux S (seen ∪ l₁.toFinset) l₂ := by
  induction l₁ generalizing seen with
  | nil => simp [isolateAux]
  | cons x l ih =>
    rw [List.cons_append, isolateAux_cons, isolateAux_cons, ih, List.append_assoc]
    congr 3
    ext y
    simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons, List.mem_toFinset]
    tauto

/-- The result of `isolateAux` depends on the sets `S` and `seen` only through their letters
that occur in the word. -/
theorem isolateAux_congr {S S' seen seen' : Finset ℕ} {l : List ℕ}
    (hS : ∀ x ∈ l, (x ∈ S ↔ x ∈ S')) (hseen : ∀ x ∈ l, x ∈ S → (x ∈ seen ↔ x ∈ seen')) :
    isolateAux S seen l = isolateAux S' seen' l := by
  induction l generalizing seen seen' with
  | nil => rfl
  | cons x l ih =>
    rw [isolateAux_cons, isolateAux_cons]
    have h1 : (if x ∈ S then (if x ∈ seen then [] else [x, x]) else [x])
        = (if x ∈ S' then (if x ∈ seen' then [] else [x, x]) else [x]) := by
      by_cases hx : x ∈ S
      · have hx' : x ∈ S' := (hS x List.mem_cons_self).mp hx
        rw [if_pos hx, if_pos hx']
        by_cases hs : x ∈ seen
        · rw [if_pos hs, if_pos ((hseen x List.mem_cons_self hx).mp hs)]
        · rw [if_neg hs, if_neg fun h => hs ((hseen x List.mem_cons_self hx).mpr h)]
      · rw [if_neg hx, if_neg fun h => hx ((hS x List.mem_cons_self).mpr h)]
    rw [h1]
    congr 1
    refine ih (fun y hy => hS y (List.mem_cons_of_mem _ hy)) fun y hy hyS => ?_
    rw [Finset.mem_insert, Finset.mem_insert, hseen y (List.mem_cons_of_mem _ hy) hyS]

/-- Making no chord isolated does not change a word. -/
theorem isolateAux_of_forall_notMem {S : Finset ℕ} (seen : Finset ℕ) {l : List ℕ}
    (h : ∀ x ∈ l, x ∉ S) : isolateAux S seen l = l := by
  induction l generalizing seen with
  | nil => rfl
  | cons x l ih =>
    rw [isolateAux_cons, if_neg (h x List.mem_cons_self),
      ih _ fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

/-- Making no chord isolated does not change a word. -/
theorem isolateAux_empty (seen : Finset ℕ) (l : List ℕ) : isolateAux ∅ seen l = l :=
  isolateAux_of_forall_notMem seen fun _ _ => Finset.notMem_empty _

/-- The number of occurrences of a letter in the word made by `isolateAux`: a letter of `S` that
occurs and has not been seen occurs twice, other letters of `S` do not occur, and the letters
outside `S` occur as often as before. -/
theorem count_isolateAux (S seen : Finset ℕ) (l : List ℕ) (a : ℕ) :
    (isolateAux S seen l).count a
      = if a ∈ S then (if a ∈ l ∧ a ∉ seen then 2 else 0) else l.count a := by
  induction l generalizing seen with
  | nil => simp [isolateAux]
  | cons x l ih =>
    rw [isolateAux_cons, List.count_append, ih]
    by_cases haS : a ∈ S
    · simp only [haS, if_true]
      by_cases hxa : x = a
      · subst hxa
        by_cases hs : x ∈ seen
        · simp [haS, hs]
        · simp [haS, hs]
      · have hax : a ≠ x := fun h => hxa h.symm
        by_cases hxS : x ∈ S
        · by_cases hs : x ∈ seen
          · simp [hxS, hs, hax]
          · simp [hxS, hs, hax, hxa]
        · simp [hxS, hax, hxa]
    · simp only [haS, if_false]
      by_cases hxa : x = a
      · subst hxa
        simp [haS, add_comm]
      · have hax : a ≠ x := fun h => hxa h.symm
        by_cases hxS : x ∈ S
        · by_cases hs : x ∈ seen
          · simp [hxS, hs, hxa]
          · simp [hxS, hs, hxa]
        · simp [hxS, hxa]

/-- The letters of the word made by `isolateAux`. -/
theorem mem_isolateAux {S seen : Finset ℕ} {l : List ℕ} {a : ℕ} :
    a ∈ isolateAux S seen l ↔ a ∈ l ∧ (a ∈ S → a ∉ seen) := by
  rw [← List.count_pos_iff, count_isolateAux]
  by_cases haS : a ∈ S
  · simp only [haS, if_true, forall_true_left]
    by_cases h : a ∈ l ∧ a ∉ seen
    · simp [h]
    · simp only [h, if_false]
      simp
  · simp only [haS, if_false, false_imp_iff, and_true]
    exact List.count_pos_iff

/-- A later occurrence of a letter of `S` is left out by `isolateAux`. -/
theorem isolateAux_append_cons_of_mem {S seen : Finset ℕ} {x : ℕ} (hx : x ∈ S) (l₁ l₂ : List ℕ)
    (h : x ∈ seen ∨ x ∈ l₁) :
    isolateAux S seen (l₁ ++ x :: l₂) = isolateAux S seen (l₁ ++ l₂) := by
  rw [isolateAux_append, isolateAux_append, isolateAux_cons, if_pos hx]
  have hmem : x ∈ seen ∪ l₁.toFinset := by
    rw [Finset.mem_union, List.mem_toFinset]
    exact h
  rw [if_pos hmem, List.nil_append, Finset.insert_eq_of_mem hmem]

/-- The first occurrence of a letter of `S` is doubled by `isolateAux`. -/
theorem isolateAux_append_cons_of_notMem {S seen : Finset ℕ} {x : ℕ} (hx : x ∈ S) (l₁ l₂ : List ℕ)
    (hs : x ∉ seen) (hl : x ∉ l₁) :
    isolateAux S seen (l₁ ++ x :: l₂)
      = isolateAux S seen l₁ ++ x :: x :: isolateAux S (insert x (seen ∪ l₁.toFinset)) l₂ := by
  rw [isolateAux_append, isolateAux_cons, if_pos hx]
  have hmem : x ∉ seen ∪ l₁.toFinset := by
    rw [Finset.mem_union, List.mem_toFinset]
    exact fun h => h.elim hs hl
  rw [if_neg hmem]
  rfl

/-- A letter outside `S` is kept by `isolateAux`, and does not matter for the rest of the
word. -/
theorem isolateAux_append_cons_of_notMem_set {S : Finset ℕ} (seen : Finset ℕ) {x : ℕ} (hx : x ∉ S)
    (l₁ l₂ : List ℕ) :
    isolateAux S seen (l₁ ++ x :: l₂)
      = isolateAux S seen l₁ ++ x :: isolateAux S (seen ∪ l₁.toFinset) l₂ := by
  rw [isolateAux_append, isolateAux_cons, if_neg hx, List.singleton_append]
  congr 2
  refine isolateAux_congr (fun _ _ => Iff.rfl) fun y _ hyS => ?_
  rw [Finset.mem_insert]
  constructor
  · rintro (h | h)
    · exact absurd (h ▸ hyS) hx
    · exact h
  · exact Or.inr

/-- Renaming the letters injectively commutes with `isolateAux`. -/
theorem isolateAux_map {S S' seen seen' : Finset ℕ} {l : List ℕ} (g : ℕ → ℕ)
    (hg : ∀ a ∈ l, ∀ b ∈ l, g a = g b → a = b)
    (hS : ∀ x ∈ l, (g x ∈ S' ↔ x ∈ S)) (hseen : ∀ x ∈ l, (g x ∈ seen' ↔ x ∈ seen)) :
    isolateAux S' seen' (l.map g) = (isolateAux S seen l).map g := by
  induction l generalizing seen seen' with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, isolateAux_cons, isolateAux_cons, List.map_append]
    have h1 : (if g x ∈ S' then (if g x ∈ seen' then [] else [g x, g x]) else [g x])
        = (if x ∈ S then (if x ∈ seen then [] else [x, x]) else [x]).map g := by
      simp only [hS x List.mem_cons_self, hseen x List.mem_cons_self]
      split_ifs <;> rfl
    rw [h1]
    congr 1
    refine ih (fun a ha b hb => hg a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      (fun y hy => hS y (List.mem_cons_of_mem _ hy)) fun y hy => ?_
    rw [Finset.mem_insert, Finset.mem_insert, hseen y (List.mem_cons_of_mem _ hy)]
    constructor
    · rintro (h | h)
      · exact Or.inl (hg y (List.mem_cons_of_mem _ hy) x List.mem_cons_self h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (congrArg g h)
      · exact Or.inr h

/-! ### Families of words -/

/-- The word of a circle after making chords isolated. -/
theorem isolate_apply (w : Fin k → List ℕ) (S : Finset ℕ) (c : Fin k) :
    isolate w S c = isolateAux S ∅ (w c) := rfl

/-- Making chords isolated commutes with replacing the word of one circle. -/
theorem isolate_update (w : Fin k → List ℕ) (S : Finset ℕ) (c : Fin k) (l : List ℕ) :
    isolate (Function.update w c l) S = Function.update (isolate w S) c (isolateAux S ∅ l) := by
  funext c'
  by_cases hc : c' = c
  · subst hc
    rw [isolate_apply, Function.update_self, Function.update_self]
  · rw [isolate_apply, Function.update_of_ne hc, Function.update_of_ne hc, isolate_apply]

/-- Making no chord isolated does not change a family of words. -/
theorem isolate_empty (w : Fin k → List ℕ) : isolate w ∅ = w :=
  funext fun _ => isolateAux_empty _ _

/-- A letter is a self letter of a family when it occurs twice in one of the words. -/
theorem mem_selfLetters {w : Fin k → List ℕ} {a : ℕ} :
    a ∈ selfLetters w ↔ ∃ c, (w c).count a = 2 := by
  unfold selfLetters
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨c, -, h⟩
    exact ⟨c, h⟩
  · rintro ⟨c, h⟩
    exact ⟨c, List.count_pos_iff.mp (by omega), h⟩

/-- The self letters of a family depend only on the numbers of occurrences of the letters in
the words. -/
theorem selfLetters_congr {w v : Fin k → List ℕ} (h : ∀ c a, (v c).count a = (w c).count a) :
    selfLetters v = selfLetters w := by
  ext a
  simp only [mem_selfLetters, h]

/-- A letter that occurs at most twice in a family and twice in one word occurs twice in every
word in which it occurs. -/
theorem count_eq_two_of_mem_selfLetters {w : Fin k → List ℕ} {x : ℕ}
    (hle : (flat w).count x ≤ 2) (hx : x ∈ selfLetters w) {c : Fin k} (hc : x ∈ w c) :
    (w c).count x = 2 := by
  obtain ⟨c₀, h₀⟩ := mem_selfLetters.mp hx
  by_cases hcc : c = c₀
  · rw [hcc, h₀]
  · exfalso
    rw [count_flat] at hle
    have h1 : ∑ c' ∈ ({c, c₀} : Finset (Fin k)), (w c').count x ≤ ∑ c', (w c').count x :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_pair hcc, h₀] at h1
    have h2 : 0 < (w c).count x := List.count_pos_iff.mpr hc
    omega

/-- In a Gauss code no letter occurs more than twice. -/
theorem IsCode.count_flat_le {w : Fin k → List ℕ} (hw : IsCode w) (x : ℕ) :
    (flat w).count x ≤ 2 := by
  by_cases hx : x ∈ flat w
  · exact (isCode_iff_flat.mp hw x hx).le
  · rw [List.count_eq_zero_of_not_mem hx]
    omega

/-- In a Gauss code with one foot missing no letter occurs more than twice. -/
theorem IsCodeMissing.count_flat_le {w : Fin k → List ℕ} {b : ℕ} (hw : IsCodeMissing w b) (x : ℕ) :
    (flat w).count x ≤ 2 := by
  by_cases hx : x ∈ flat w
  · by_cases hxb : x = b
    · rw [hxb, hw.1]
      omega
    · exact (hw.2 x hx hxb).le
  · rw [List.count_eq_zero_of_not_mem hx]
    omega

/-- Making chords isolated does not change the numbers of occurrences of the letters in a word,
when every chosen letter that occurs in the word occurs twice in it. -/
theorem count_isolate {w : Fin k → List ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, ∀ c, x ∈ w c → (w c).count x = 2) (c : Fin k) (a : ℕ) :
    (isolate w S c).count a = (w c).count a := by
  rw [isolate_apply, count_isolateAux]
  by_cases ha : a ∈ S
  · rw [if_pos ha]
    by_cases hc : a ∈ w c
    · rw [if_pos ⟨hc, Finset.notMem_empty _⟩, hS a ha c hc]
    · rw [if_neg fun h => hc h.1, List.count_eq_zero_of_not_mem hc]
  · rw [if_neg ha]

/-- The numbers of occurrences of the letters in the concatenation depend only on those in the
words. -/
theorem count_flat_congr {w v : Fin k → List ℕ} (h : ∀ c a, (v c).count a = (w c).count a)
    (a : ℕ) : (flat v).count a = (flat w).count a := by
  rw [count_flat, count_flat]
  exact Finset.sum_congr rfl fun c _ => h c a

/-- Being a Gauss code depends only on the numbers of occurrences of the letters in the words. -/
theorem IsCode.of_count_eq {w v : Fin k → List ℕ} (hw : IsCode w)
    (h : ∀ c a, (v c).count a = (w c).count a) : IsCode v := by
  intro c a ha
  simp only [h]
  exact hw c a (List.count_pos_iff.mp (by rw [← h]; exact List.count_pos_iff.mpr ha))

/-- Being a Gauss code with one foot missing depends only on the numbers of occurrences of the
letters in the words. -/
theorem IsCodeMissing.of_count_eq {w v : Fin k → List ℕ} {b : ℕ} (hw : IsCodeMissing w b)
    (h : ∀ c a, (v c).count a = (w c).count a) : IsCodeMissing v b := by
  refine ⟨by rw [count_flat_congr h, hw.1], fun a ha hab => ?_⟩
  rw [count_flat_congr h]
  refine hw.2 a ?_ hab
  rw [← List.count_pos_iff, ← count_flat_congr h]
  exact List.count_pos_iff.mpr ha

variable (R : Type*) [CommRing R]

/-! ### The class of a family of words -/

/-- The class of a family that is not a Gauss code is zero. -/
theorem Space.ofWords_of_not_isCode {w : Fin k → List ℕ} (h : ¬ IsCode w) :
    Space.ofWords R w = 0 :=
  dif_neg h

/-- The generalised four-term relation for a family with one word replaced: a letter `b` may be
moved across a stretch `s` in which every other letter occurs twice. -/
theorem Space.ofWords_update_stretch (w : Fin k → List ℕ) (c : Fin k) (b : ℕ)
    (l₁ s l₂ : List ℕ) (hs : ∀ x ∈ s, x ≠ b → s.count x = 2) :
    Space.ofWords R (Function.update w c (l₁ ++ s ++ b :: l₂))
      = Space.ofWords R (Function.update w c (l₁ ++ b :: s ++ l₂)) := by
  set w' := Function.update w c (l₁ ++ s ++ l₂) with hw'
  have hc : w' c = l₁ ++ s ++ l₂ := Function.update_self ..
  have e1 : insertAt w' c (l₁.length + s.length) b
      = Function.update w c (l₁ ++ s ++ b :: l₂) := by
    unfold insertAt
    rw [hc, hw', Function.update_idem, ← List.length_append, insertIdx_append_length]
  have e2 : insertAt w' c l₁.length b = Function.update w c (l₁ ++ b :: s ++ l₂) := by
    unfold insertAt
    rw [hc, hw', Function.update_idem, List.append_assoc, insertIdx_append_length]
    simp
  have hi1 : l₁.length ≤ (w' c).length := by rw [hc]; simp
  have hi2 : l₁.length + s.length ≤ (w' c).length := by rw [hc]; simp
  rw [← e1, ← e2]
  by_cases hcode : IsCode (insertAt w' c l₁.length b)
  · exact Space.ofWords_insertAt_stretch R (IsCodeMissing.of_isCode_insertAt hi1 hcode) c l₁ s l₂
      hc hs
  · have hcode' : ¬ IsCode (insertAt w' c (l₁.length + s.length) b) := fun h =>
      hcode ((IsCodeMissing.of_isCode_insertAt hi2 h).isCode_insertAt c hi1)
    rw [Space.ofWords_of_not_isCode R hcode, Space.ofWords_of_not_isCode R hcode']

/-- A stretch `P` of a word in which every letter occurs twice may be moved across any stretch
`u` next to it without changing the class of the family. -/
theorem Space.ofWords_update_swap (w : Fin k → List ℕ) (c : Fin k) (l₁ u P l₂ : List ℕ)
    (hP : ∀ x ∈ P, P.count x = 2) :
    Space.ofWords R (Function.update w c (l₁ ++ u ++ P ++ l₂))
      = Space.ofWords R (Function.update w c (l₁ ++ P ++ u ++ l₂)) := by
  induction u generalizing l₁ with
  | nil => simp
  | cons y u ih =>
    have h1 := ih (l₁ ++ [y])
    have h2 := Space.ofWords_update_stretch R w c y l₁ P (u ++ l₂) fun x hx _ => hP x hx
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h1 h2 ⊢
    rw [h1, ← h2]

/-- A function of families of words that does not change when one word is replaced by a related
word takes the same value at two families with related words. -/
theorem eq_of_forall_update_eq {β : Type*} (G : (Fin k → List ℕ) → β)
    (ρ : List ℕ → List ℕ → Prop)
    (h : ∀ (v : Fin k → List ℕ) (c : Fin k) (l l' : List ℕ), ρ l l' →
      G (Function.update v c l') = G (Function.update v c l))
    {w w' : Fin k → List ℕ} (hw : ∀ c, ρ (w c) (w' c)) : G w' = G w := by
  have key : ∀ T : Finset (Fin k), G (T.piecewise w' w) = G w := by
    intro T
    induction T using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | insert c T hc ih =>
      rw [Finset.piecewise_insert, h _ c _ _ (hw c), ← ih]
      congr 1
      rw [Function.update_eq_self_iff, Finset.piecewise_eq_of_notMem _ _ _ hc]
  have := key Finset.univ
  rwa [Finset.piecewise_univ] at this


/-! ### Rotating a word -/

/-- Moving the first letter of a word to its end does not change the class of the family in which
chords are made isolated. -/
theorem Space.ofWords_update_isolateAux_rotate_one (v : Fin k → List ℕ) (c : Fin k)
    (S : Finset ℕ) (x : ℕ) (l : List ℕ) (hx : x ∈ S → l.count x = 1) :
    Space.ofWords R (Function.update v c (isolateAux S ∅ (l ++ [x])))
      = Space.ofWords R (Function.update v c (isolateAux S ∅ (x :: l))) := by
  by_cases hxS : x ∈ S
  · have hmem : x ∈ l := List.count_pos_iff.mp (by rw [hx hxS]; omega)
    obtain ⟨l₁, l₂, rfl, h₁⟩ := List.eq_append_cons_of_mem hmem
    have e1 : isolateAux S ∅ (x :: (l₁ ++ x :: l₂))
        = [] ++ [x, x] ++ isolateAux S ∅ l₁
          ++ isolateAux S (insert x (∅ ∪ l₁.toFinset)) l₂ := by
      rw [isolateAux_cons, if_pos hxS, if_neg (Finset.notMem_empty _),
        isolateAux_append_cons_of_mem hxS _ _ (Or.inl (Finset.mem_insert_self _ _)),
        isolateAux_append, List.nil_append, List.append_assoc]
      congr 2
      · exact isolateAux_congr (fun _ _ => Iff.rfl) fun y hy _ => by
          simp only [Finset.mem_insert, Finset.notMem_empty, or_false, iff_false]
          rintro rfl
          exact h₁ hy
    have e2 : isolateAux S ∅ (l₁ ++ x :: l₂ ++ [x])
        = [] ++ isolateAux S ∅ l₁ ++ [x, x]
          ++ isolateAux S (insert x (∅ ∪ l₁.toFinset)) l₂ := by
      rw [List.append_assoc, List.cons_append,
        isolateAux_append_cons_of_notMem hxS _ _ (Finset.notMem_empty _) h₁,
        isolateAux_append_cons_of_mem hxS _ _ (Or.inl (Finset.mem_insert_self _ _)),
        List.append_nil]
      simp
    rw [e1, e2]
    exact Space.ofWords_update_swap R v c [] _ [x, x] _ (by simp)
  · have e1 : isolateAux S ∅ (x :: l) = x :: isolateAux S ∅ l := by
      have := isolateAux_append_cons_of_notMem_set ∅ hxS [] l
      simpa [isolateAux] using this
    have e2 : isolateAux S ∅ (l ++ [x]) = isolateAux S ∅ l ++ [x] := by
      have := isolateAux_append_cons_of_notMem_set ∅ hxS l []
      simpa [isolateAux] using this
    rw [e1, e2]
    refine Space.ofWords_of_isRotated R fun c' => ?_
    by_cases hc : c' = c
    · subst hc
      rw [Function.update_self, Function.update_self]
      exact ⟨1, by simp⟩
    · rw [Function.update_of_ne hc, Function.update_of_ne hc]

/-- Rotating a word does not change the class of the family in which chords are made isolated,
when every chosen letter that occurs in the word occurs twice in it. -/
theorem Space.ofWords_update_isolateAux_rotate (v : Fin k → List ℕ) (c : Fin k) (S : Finset ℕ)
    (l : List ℕ) (hl : ∀ x ∈ S, x ∈ l → l.count x = 2) (n : ℕ) :
    Space.ofWords R (Function.update v c (isolateAux S ∅ (l.rotate n)))
      = Space.ofWords R (Function.update v c (isolateAux S ∅ l)) := by
  induction n generalizing l with
  | zero => rw [List.rotate_zero]
  | succ n ih =>
    cases l with
    | nil => rw [List.rotate_nil]
    | cons x l =>
      rw [List.rotate_cons_succ, ih (l ++ [x])]
      · refine Space.ofWords_update_isolateAux_rotate_one R v c S x l fun hxS => ?_
        have := hl x hxS List.mem_cons_self
        rw [List.count_cons_self] at this
        omega
      · intro y hy hmem
        have h1 : y ∈ x :: l := by
          rw [List.mem_append, List.mem_singleton] at hmem
          rw [List.mem_cons]
          tauto
        have h2 := hl y hy h1
        rw [List.count_append, List.count_singleton]
        rw [List.count_cons] at h2
        simp only [beq_iff_eq] at h2 ⊢
        omega

/-- Rotating the words of a family does not change the class of the family in which chords are
made isolated, when every chosen letter that occurs in a word occurs twice in it. -/
theorem Space.ofWords_isolate_rotate (w : Fin k → List ℕ) (r : Fin k → ℕ) (S : Finset ℕ)
    (hS : ∀ x ∈ S, ∀ c, x ∈ w c → (w c).count x = 2) :
    Space.ofWords R (isolate (fun c => (w c).rotate (r c)) S)
      = Space.ofWords R (isolate w S) := by
  refine eq_of_forall_update_eq (Space.ofWords R)
    (fun L L' => ∃ (l : List ℕ) (n : ℕ), (∀ x ∈ S, x ∈ l → l.count x = 2) ∧
      L = isolateAux S ∅ l ∧ L' = isolateAux S ∅ (l.rotate n)) ?_ fun c => ?_
  · rintro v c _ _ ⟨l, n, hl, rfl, rfl⟩
    exact Space.ofWords_update_isolateAux_rotate R v c S l hl n
  · exact ⟨w c, r c, fun x hx => hS x hx c, rfl, rfl⟩

/-! ### The deframing of a Gauss code -/

/-- Rotating the words of a Gauss code does not change its self letters. -/
theorem selfLetters_rotate (w : Fin k → List ℕ) (r : Fin k → ℕ) :
    selfLetters (fun c => (w c).rotate (r c)) = selfLetters w :=
  selfLetters_congr fun c a => (List.rotate_perm (w c) (r c)).count_eq a

/-- The self letters of a family occur in it. -/
theorem mem_flat_of_mem_selfLetters {w : Fin k → List ℕ} {a : ℕ} (ha : a ∈ selfLetters w) :
    a ∈ flat w := by
  obtain ⟨c, hc⟩ := mem_selfLetters.mp ha
  exact mem_flat.mpr ⟨c, List.count_pos_iff.mp (by omega)⟩

/-- Renaming the letters of a family injectively renames its self letters. -/
theorem selfLetters_map (w : Fin k → List ℕ) (g : ℕ → ℕ)
    (hg : ∀ a ∈ flat w, ∀ b ∈ flat w, g a = g b → a = b) :
    selfLetters (fun c => (w c).map g) = (selfLetters w).image g := by
  ext b
  rw [mem_selfLetters, Finset.mem_image]
  constructor
  · rintro ⟨c, hc⟩
    have hb : b ∈ (w c).map g := List.count_pos_iff.mp (by omega)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    refine ⟨a, mem_selfLetters.mpr ⟨c, ?_⟩, rfl⟩
    rw [← hc, count_map_of_injOn fun b' hb' h =>
      hg b' (mem_flat.mpr ⟨c, hb'⟩) a (mem_flat.mpr ⟨c, ha⟩) h]
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨c, hc⟩ := mem_selfLetters.mp ha
    have hac : a ∈ w c := List.count_pos_iff.mp (by omega)
    refine ⟨c, ?_⟩
    rw [count_map_of_injOn fun b' hb' h =>
      hg b' (mem_flat.mpr ⟨c, hb'⟩) a (mem_flat.mpr ⟨c, hac⟩) h, hc]

/-- The letters of a family in which chords are made isolated are letters of the family. -/
theorem mem_flat_of_mem_flat_isolate {w : Fin k → List ℕ} {S : Finset ℕ} {a : ℕ}
    (ha : a ∈ flat (isolate w S)) : a ∈ flat w := by
  obtain ⟨c, hc⟩ := mem_flat.mp ha
  exact mem_flat.mpr ⟨c, (mem_isolateAux.mp hc).1⟩

/-- Renaming the letters injectively commutes with making chords isolated. -/
theorem isolate_map (w : Fin k → List ℕ) (g : ℕ → ℕ)
    (hg : ∀ a ∈ flat w, ∀ b ∈ flat w, g a = g b → a = b) {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ∈ flat w) :
    isolate (fun c => (w c).map g) (S.image g) = fun c => (isolate w S c).map g := by
  funext c
  rw [isolate_apply, isolate_apply]
  refine isolateAux_map g
    (fun a ha b hb => hg a (mem_flat.mpr ⟨c, ha⟩) b (mem_flat.mpr ⟨c, hb⟩))
    (fun x hx => ?_) fun x _ => by simp
  rw [Finset.mem_image]
  constructor
  · rintro ⟨s, hs, hsx⟩
    rw [← hg s (hS s hs) x (mem_flat.mpr ⟨c, hx⟩) hsx]
    exact hs
  · exact fun h => ⟨x, h, rfl⟩

/-- The weighted sum of the codes with some chords made isolated does not change when the words
of the Gauss code are rotated. -/
theorem sum_isolate_rotate (ε : R) {w : Fin k → List ℕ} (hw : IsCode w) (r : Fin k → ℕ) :
    ∑ S ∈ (selfLetters fun c => (w c).rotate (r c)).powerset,
        ε ^ S.card • Space.ofWords R (isolate (fun c => (w c).rotate (r c)) S)
      = ∑ S ∈ (selfLetters w).powerset, ε ^ S.card • Space.ofWords R (isolate w S) := by
  rw [selfLetters_rotate]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Space.ofWords_isolate_rotate R w r S fun x hx c hc =>
    count_eq_two_of_mem_selfLetters (hw.count_flat_le x) (Finset.mem_powerset.mp hS hx) hc]

/-- The weighted sum of the codes with some chords made isolated does not change when the
letters of the Gauss code are renamed injectively. -/
theorem sum_isolate_map (ε : R) {w : Fin k → List ℕ} (g : ℕ → ℕ)
    (hg : ∀ a ∈ flat w, ∀ b ∈ flat w, g a = g b → a = b) :
    ∑ S ∈ (selfLetters fun c => (w c).map g).powerset,
        ε ^ S.card • Space.ofWords R (isolate (fun c => (w c).map g) S)
      = ∑ S ∈ (selfLetters w).powerset, ε ^ S.card • Space.ofWords R (isolate w S) := by
  have hinj : Set.InjOn g (selfLetters w : Set ℕ) := fun a ha b hb h =>
    hg a (mem_flat_of_mem_selfLetters ha) b (mem_flat_of_mem_selfLetters hb) h
  rw [selfLetters_map w g hg, Finset.powerset_image, Finset.sum_image]
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hS' : S ⊆ selfLetters w := Finset.mem_powerset.mp hS
    rw [Finset.card_image_of_injOn (hinj.mono (by exact_mod_cast hS')),
      isolate_map w g hg fun x hx => mem_flat_of_mem_selfLetters (hS' hx),
      Space.ofWords_map R _ g fun a ha b hb =>
        hg a (mem_flat_of_mem_flat_isolate ha) b (mem_flat_of_mem_flat_isolate hb)]
  · intro S₁ h₁ S₂ h₂ h
    have h₁' : (S₁ : Set ℕ) ⊆ selfLetters w := by exact_mod_cast Finset.mem_powerset.mp h₁
    have h₂' : (S₂ : Set ℕ) ⊆ selfLetters w := by exact_mod_cast Finset.mem_powerset.mp h₂
    have h' : g '' (S₁ : Set ℕ) = g '' (S₂ : Set ℕ) := by
      have := congrArg (fun T : Finset ℕ => (T : Set ℕ)) h
      simpa using this
    exact_mod_cast (hinj.image_eq_image_iff h₁' h₂').mp h'

variable {R} in
/-- The weighted sum for the diagram of a Gauss code `w`: the sum over all sets `S` of self
letters of `w` of `ε ^ |S|` times the class of `w` with the chords of `S` made isolated. The code
of the diagram may be chosen freely. -/
theorem OnCircles.isolateSum_mk (ε : R) {w : Fin k → List ℕ} (hw : IsCode w) :
    OnCircles.isolateSum ε (OnCircles.mk w hw)
      = ∑ S ∈ (selfLetters w).powerset, ε ^ S.card • Space.ofWords R (isolate w S) :=
  OnCircles.lift_mk
    (fun w => ∑ S ∈ (selfLetters w).powerset, ε ^ S.card • Space.ofWords R (isolate w S))
    (fun _ r hw => sum_isolate_rotate R ε hw r) (fun _ g _ hg => sum_isolate_map R ε g hg) hw


/-! ### Putting a foot into a word -/

/-- Counting a letter that is not chosen as seen does not matter. -/
theorem isolateAux_insert_seen_of_notMem {S : Finset ℕ} {b : ℕ} (hb : b ∉ S) (seen : Finset ℕ)
    (l : List ℕ) : isolateAux S (insert b seen) l = isolateAux S seen l := by
  refine isolateAux_congr (fun _ _ => Iff.rfl) fun y _ hyS => ?_
  rw [Finset.mem_insert]
  constructor
  · rintro (h | h)
    · exact absurd (h ▸ hyS) hb
    · exact h
  · exact Or.inr

/-- A word with a given letter at place `i` splits at that place. -/
theorem exists_eq_append_cons_of_getElem? {l : List ℕ} {i a : ℕ} (h : l[i]? = some a) :
    ∃ u₁ u₂, l = u₁ ++ a :: u₂ ∧ u₁.length = i := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  refine ⟨l.take i, l.drop (i + 1), ?_, ?_⟩
  · rw [List.getElem_cons_drop, List.take_append_drop]
  · rw [List.length_take]
    omega

/-- The number of occurrences of a letter in a word is at most that in the whole family. -/
theorem count_le_count_flat (w : Fin k → List ℕ) (c : Fin k) (a : ℕ) :
    (w c).count a ≤ (flat w).count a := by
  rw [count_flat]
  exact Finset.single_le_sum (f := fun c => (w c).count a) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ c)

/-- Putting a letter into a word changes the numbers of occurrences only for that letter and
that word. -/
theorem count_insertAt (w : Fin k → List ℕ) (c : Fin k) {i : ℕ} (hi : i ≤ (w c).length)
    (b : ℕ) (c' : Fin k) (a : ℕ) :
    (insertAt w c i b c').count a = (w c').count a + if c' = c ∧ a = b then 1 else 0 := by
  unfold insertAt
  by_cases hc : c' = c
  · subst hc
    rw [Function.update_self, (List.perm_insertIdx b (w c') hi).count_eq, List.count_cons]
    by_cases hab : a = b
    · subst hab
      simp
    · have : ¬ b = a := fun h => hab h.symm
      simp [hab, this]
  · rw [Function.update_of_ne hc]
    simp [hc]

/-- The missing letter of a Gauss code with one foot missing is not a self letter. -/
theorem IsCodeMissing.notMem_selfLetters {w : Fin k → List ℕ} {b : ℕ} (hw : IsCodeMissing w b) :
    b ∉ selfLetters w := by
  intro h
  obtain ⟨c, hc⟩ := mem_selfLetters.mp h
  have := count_le_count_flat w c b
  rw [hw.1] at this
  omega

/-- The self letters of a Gauss code with one foot of `b` missing, after the foot is put back into
the word of the circle `c`: the letter `b` becomes a self letter when its other foot is on `c`. -/
theorem selfLetters_insertAt {w : Fin k → List ℕ} {b : ℕ} (hw : IsCodeMissing w b) (c : Fin k)
    {i : ℕ} (hi : i ≤ (w c).length) :
    selfLetters (insertAt w c i b)
      = if b ∈ w c then insert b (selfLetters w) else selfLetters w := by
  ext a
  rw [mem_selfLetters]
  simp only [count_insertAt w c hi]
  by_cases hab : a = b
  · subst hab
    have hle : ∀ c', (w c').count a ≤ 1 := fun c' => by
      have := count_le_count_flat w c' a
      rwa [hw.1] at this
    have h1 : (∃ c', (w c').count a + (if c' = c ∧ a = a then 1 else 0) = 2) ↔ a ∈ w c := by
      constructor
      · rintro ⟨c', hc'⟩
        have := hle c'
        by_cases hcc : c' = c
        · subst hcc
          exact List.count_pos_iff.mp (by simp at hc'; omega)
        · simp [hcc] at hc'
          omega
      · intro h
        refine ⟨c, ?_⟩
        have := hle c
        have := List.count_pos_iff.mpr h
        simp
        omega
    rw [h1]
    by_cases h : a ∈ w c
    · simp [h]
    · simp [h, hw.notMem_selfLetters]
  · simp only [hab, and_false, if_false, add_zero]
    rw [← mem_selfLetters]
    by_cases h : b ∈ w c
    · simp [h, hab]
    · simp [h]

variable {R} in
/-- The deframing sum of a Gauss code with one foot of `b` missing, after the foot is put back:
the sets of self letters without `b`, and those with `b` when the other foot of `b` is on the
same circle. -/
theorem sum_isolate_insertAt {w : Fin k → List ℕ} {b : ℕ} (hw : IsCodeMissing w b) (c : Fin k)
    {i : ℕ} (hi : i ≤ (w c).length) (t : Finset ℕ → Space R k) :
    ∑ S ∈ (selfLetters (insertAt w c i b)).powerset, t S
      = ∑ S ∈ (selfLetters w).powerset, t S
        + if b ∈ w c then ∑ S ∈ (selfLetters w).powerset, t (insert b S) else 0 := by
  rw [selfLetters_insertAt hw c hi]
  by_cases h : b ∈ w c
  · rw [if_pos h, if_pos h, Finset.sum_powerset_insert hw.notMem_selfLetters]
  · rw [if_neg h, if_neg h, add_zero]

/-- Making chords isolated commutes with putting in a letter that is not chosen; the letter
lands after the image of the stretch before it. -/
theorem isolate_insertAt (w : Fin k → List ℕ) (c : Fin k) {i : ℕ} (hi : i ≤ (w c).length)
    {b : ℕ} {S : Finset ℕ} (hb : b ∉ S) :
    isolate (insertAt w c i b) S
      = insertAt (isolate w S) c (isolateAux S ∅ ((w c).take i)).length b := by
  unfold insertAt
  rw [isolate_update]
  congr 1
  have hlen : ((w c).take i).length = i := by rw [List.length_take]; omega
  have h1 : (w c).insertIdx i b = (w c).take i ++ b :: (w c).drop i := by
    have := insertIdx_append_length ((w c).take i) ((w c).drop i) b
    rwa [List.take_append_drop, hlen] at this
  have h2 : isolateAux S ∅ (w c) = isolateAux S ∅ ((w c).take i)
      ++ isolateAux S (∅ ∪ ((w c).take i).toFinset) ((w c).drop i) := by
    rw [← isolateAux_append, List.take_append_drop]
  rw [h1, isolateAux_append_cons_of_notMem_set ∅ hb, isolate_apply, h2, insertIdx_append_length]

/-- The image of a stretch of a word under making chords isolated grows with the stretch. -/
theorem length_isolateAux_take_le (S : Finset ℕ) (l : List ℕ) {i j : ℕ} (hij : i ≤ j) :
    (isolateAux S ∅ (l.take i)).length ≤ (isolateAux S ∅ (l.take j)).length := by
  have h : l.take j = l.take i ++ (l.take j).drop i := by
    conv_lhs => rw [← List.take_append_drop i (l.take j)]
    rw [List.take_take, min_eq_left hij]
  rw [h, isolateAux_append, List.length_append]
  omega

/-- A letter that is not chosen keeps its place relative to the image of the stretch before it,
and makes that image one letter longer. -/
theorem getElem?_isolate (w : Fin k → List ℕ) (c : Fin k) {i a : ℕ} {S : Finset ℕ}
    (ha : (w c)[i]? = some a) (haS : a ∉ S) :
    (isolate w S c)[(isolateAux S ∅ ((w c).take i)).length]? = some a ∧
      (isolateAux S ∅ ((w c).take (i + 1))).length
        = (isolateAux S ∅ ((w c).take i)).length + 1 := by
  obtain ⟨u₁, u₂, hw, hlen⟩ := exists_eq_append_cons_of_getElem? ha
  have h1 : (w c).take i = u₁ := by
    rw [hw, ← hlen, List.take_left']
    rfl
  have h2 : (w c).take (i + 1) = u₁ ++ [a] := by
    rw [hw, ← hlen]
    have : u₁ ++ a :: u₂ = (u₁ ++ [a]) ++ u₂ := by simp
    rw [this, List.take_left']
    simp
  rw [h1, h2, isolate_apply, hw, isolateAux_append_cons_of_notMem_set ∅ haS,
    isolateAux_append_cons_of_notMem_set ∅ haS]
  constructor
  · simp
  · simp [isolateAux]

variable {R}

/-! ### The four-term relations -/

/-- If the chord `a` or the chord `b` is made isolated, then moving a foot of `b` across a foot
of `a` does not change the class. -/
theorem Space.ofWords_isolate_insertAt_succ (w : Fin k → List ℕ) (c : Fin k) {i a b : ℕ}
    (S : Finset ℕ) (ha : (w c)[i]? = some a) (hS : a ∈ S ∨ b ∈ S) :
    Space.ofWords R (isolate (insertAt w c (i + 1) b) S)
      = Space.ofWords R (isolate (insertAt w c i b) S) := by
  by_cases hab : a = b
  · subst hab
    rw [insertAt_succ_of_getElem? w c ha]
  obtain ⟨u₁, u₂, hw, hlen⟩ := exists_eq_append_cons_of_getElem? ha
  have e1 : insertAt w c i b = Function.update w c (u₁ ++ b :: a :: u₂) := by
    unfold insertAt
    rw [hw, ← hlen, insertIdx_append_length]
  have e2 : insertAt w c (i + 1) b = Function.update w c (u₁ ++ a :: b :: u₂) := by
    unfold insertAt
    have : u₁ ++ a :: u₂ = (u₁ ++ [a]) ++ u₂ := by simp
    have hlen' : (u₁ ++ [a]).length = i + 1 := by simp [hlen]
    rw [hw, this, ← hlen', insertIdx_append_length]
    simp
  rw [e1, e2, isolate_update, isolate_update]
  have hba : b ≠ a := fun h => hab h.symm
  by_cases hbS : b ∈ S
  · by_cases hb1 : b ∈ u₁
    · have h1 : isolateAux S ∅ (u₁ ++ b :: a :: u₂) = isolateAux S ∅ (u₁ ++ a :: u₂) :=
        isolateAux_append_cons_of_mem hbS _ _ (Or.inr hb1)
      have h2 : isolateAux S ∅ (u₁ ++ a :: b :: u₂) = isolateAux S ∅ (u₁ ++ a :: u₂) := by
        have := isolateAux_append_cons_of_mem (seen := ∅) hbS (u₁ ++ [a]) u₂
          (Or.inr (List.mem_append_left _ hb1))
        simpa using this
      rw [h1, h2]
    · have h1 : isolateAux S ∅ (u₁ ++ b :: a :: u₂)
          = isolateAux S ∅ u₁ ++ [b, b]
            ++ (if a ∈ S then (if a ∈ u₁ then [] else [a, a]) else [a])
            ++ isolateAux S (insert a (insert b u₁.toFinset)) u₂ := by
        rw [isolateAux_append_cons_of_notMem hbS _ _ (Finset.notMem_empty _) hb1,
          isolateAux_cons]
        simp only [Finset.empty_union, Finset.mem_insert, List.mem_toFinset, hab, false_or,
          List.append_assoc, List.cons_append, List.nil_append]
      have h2 : isolateAux S ∅ (u₁ ++ a :: b :: u₂)
          = isolateAux S ∅ u₁ ++ (if a ∈ S then (if a ∈ u₁ then [] else [a, a]) else [a])
            ++ [b, b] ++ isolateAux S (insert a (insert b u₁.toFinset)) u₂ := by
        rw [isolateAux_append, isolateAux_cons, isolateAux_cons, if_pos hbS]
        have hbn : b ∉ insert a ((∅ : Finset ℕ) ∪ u₁.toFinset) := by
          simp [hba, hb1]
        rw [if_neg hbn, Finset.insert_comm b a]
        simp only [Finset.empty_union, List.mem_toFinset, List.append_assoc, List.cons_append,
          List.nil_append]
      rw [h1, h2]
      exact Space.ofWords_update_swap R _ c _ _ [b, b] _ (by simp)
  · have haS : a ∈ S := hS.resolve_right hbS
    by_cases ha1 : a ∈ u₁
    · have h1 : isolateAux S ∅ (u₁ ++ a :: b :: u₂) = isolateAux S ∅ (u₁ ++ b :: u₂) :=
        isolateAux_append_cons_of_mem haS _ _ (Or.inr ha1)
      have h2 : isolateAux S ∅ (u₁ ++ b :: a :: u₂) = isolateAux S ∅ (u₁ ++ b :: u₂) := by
        have := isolateAux_append_cons_of_mem (seen := ∅) haS (u₁ ++ [b]) u₂
          (Or.inr (List.mem_append_left _ ha1))
        simpa using this
      rw [h1, h2]
    · have h1 : isolateAux S ∅ (u₁ ++ a :: b :: u₂)
          = isolateAux S ∅ u₁ ++ [a, a] ++ b :: isolateAux S (insert a u₁.toFinset) u₂ := by
        rw [isolateAux_append_cons_of_notMem haS _ _ (Finset.notMem_empty _) ha1,
          isolateAux_cons, if_neg hbS, isolateAux_insert_seen_of_notMem hbS]
        simp only [Finset.empty_union, List.append_assoc, List.cons_append, List.nil_append]
      have h2 : isolateAux S ∅ (u₁ ++ b :: a :: u₂)
          = isolateAux S ∅ u₁ ++ b :: [a, a] ++ isolateAux S (insert a u₁.toFinset) u₂ := by
        have han : a ∉ (∅ : Finset ℕ) ∪ u₁.toFinset := by simp [ha1]
        rw [isolateAux_append_cons_of_notMem_set ∅ hbS, isolateAux_cons, if_pos haS, if_neg han]
        simp only [Finset.empty_union, List.append_assoc, List.cons_append, List.nil_append]
      rw [h1, h2]
      exact Space.ofWords_update_stretch R _ c b _ [a, a] _ (by simp)

/-- The four-term relation among the classes of four Gauss codes in which the same chords, with
both feet on one circle, are made isolated. -/
theorem Space.fourTerm_relation_isolate {w : Fin k → List ℕ} {b : ℕ} (hw : IsCodeMissing w b)
    {a : ℕ} {c₁ c₂ : Fin k} {i₁ i₂ : ℕ} (h₁ : (w c₁)[i₁]? = some a) (h₂ : (w c₂)[i₂]? = some a)
    (hne : (c₁, i₁) ≠ (c₂, i₂)) {S : Finset ℕ} (hS : S ⊆ selfLetters w) :
    Space.ofWords R (isolate (insertAt w c₁ i₁ b) S)
      - Space.ofWords R (isolate (insertAt w c₁ (i₁ + 1) b) S)
      + Space.ofWords R (isolate (insertAt w c₂ i₂ b) S)
      - Space.ofWords R (isolate (insertAt w c₂ (i₂ + 1) b) S) = 0 := by
  by_cases haS : a ∈ S
  · rw [Space.ofWords_isolate_insertAt_succ w c₁ S h₁ (Or.inl haS),
      Space.ofWords_isolate_insertAt_succ w c₂ S h₂ (Or.inl haS)]
    abel
  · have hbS : b ∉ S := fun h => hw.notMem_selfLetters (hS h)
    have hi₁ : i₁ < (w c₁).length := (List.getElem?_eq_some_iff.mp h₁).1
    have hi₂ : i₂ < (w c₂).length := (List.getElem?_eq_some_iff.mp h₂).1
    have hcount : ∀ c a, (isolate w S c).count a = (w c).count a :=
      count_isolate fun x hx c hc =>
        count_eq_two_of_mem_selfLetters (hw.count_flat_le x) (hS hx) hc
    have hmiss : IsCodeMissing (isolate w S) b := hw.of_count_eq hcount
    obtain ⟨g₁, s₁⟩ := getElem?_isolate w c₁ h₁ haS
    obtain ⟨g₂, s₂⟩ := getElem?_isolate w c₂ h₂ haS
    rw [isolate_insertAt w c₁ hi₁.le hbS, isolate_insertAt w c₁ (Nat.succ_le_of_lt hi₁) hbS,
      isolate_insertAt w c₂ hi₂.le hbS, isolate_insertAt w c₂ (Nat.succ_le_of_lt hi₂) hbS, s₁, s₂]
    refine Space.fourTerm_relation R hmiss g₁ g₂ ?_
    intro h
    obtain ⟨rfl, hj⟩ := Prod.mk.inj h
    have hi : i₁ ≠ i₂ := fun h' => hne (by rw [h'])
    rcases Nat.lt_or_gt_of_ne hi with hlt | hlt
    · have := length_isolateAux_take_le S (w c₁) (show i₁ + 1 ≤ i₂ from hlt)
      omega
    · have := length_isolateAux_take_le S (w c₁) (show i₂ + 1 ≤ i₁ from hlt)
      omega

/-- The weighted sums of the four Gauss codes of a four-term relation add up to zero. -/
theorem sum_isolate_fourTerm (ε : R) {w : Fin k → List ℕ} {b : ℕ} (hw : IsCodeMissing w b) {a : ℕ}
    {c₁ c₂ : Fin k} {i₁ i₂ : ℕ} (h₁ : (w c₁)[i₁]? = some a) (h₂ : (w c₂)[i₂]? = some a)
    (hne : (c₁, i₁) ≠ (c₂, i₂)) :
    ∑ S ∈ (selfLetters (insertAt w c₁ i₁ b)).powerset,
        ε ^ S.card • Space.ofWords R (isolate (insertAt w c₁ i₁ b) S)
      - ∑ S ∈ (selfLetters (insertAt w c₁ (i₁ + 1) b)).powerset,
        ε ^ S.card • Space.ofWords R (isolate (insertAt w c₁ (i₁ + 1) b) S)
      + ∑ S ∈ (selfLetters (insertAt w c₂ i₂ b)).powerset,
        ε ^ S.card • Space.ofWords R (isolate (insertAt w c₂ i₂ b) S)
      - ∑ S ∈ (selfLetters (insertAt w c₂ (i₂ + 1) b)).powerset,
        ε ^ S.card • Space.ofWords R (isolate (insertAt w c₂ (i₂ + 1) b) S) = 0 := by
  have hi₁ : i₁ < (w c₁).length := (List.getElem?_eq_some_iff.mp h₁).1
  have hi₂ : i₂ < (w c₂).length := (List.getElem?_eq_some_iff.mp h₂).1
  rw [sum_isolate_insertAt hw c₁ hi₁.le, sum_isolate_insertAt hw c₁ (Nat.succ_le_of_lt hi₁),
    sum_isolate_insertAt hw c₂ hi₂.le, sum_isolate_insertAt hw c₂ (Nat.succ_le_of_lt hi₂)]
  have hb : ∀ (c : Fin k) (i : ℕ), (w c)[i]? = some a →
      ∑ S ∈ (selfLetters w).powerset, ε ^ (insert b S).card
          • Space.ofWords R (isolate (insertAt w c (i + 1) b) (insert b S))
        = ∑ S ∈ (selfLetters w).powerset, ε ^ (insert b S).card
          • Space.ofWords R (isolate (insertAt w c i b) (insert b S)) := fun c i h =>
    Finset.sum_congr rfl fun S _ => by
      rw [Space.ofWords_isolate_insertAt_succ w c (insert b S) h
        (Or.inr (Finset.mem_insert_self b S))]
  rw [hb c₁ i₁ h₁, hb c₂ i₂ h₂]
  have key : ∑ S ∈ (selfLetters w).powerset, ε ^ S.card
        • (Space.ofWords R (isolate (insertAt w c₁ i₁ b) S)
          - Space.ofWords R (isolate (insertAt w c₁ (i₁ + 1) b) S)
          + Space.ofWords R (isolate (insertAt w c₂ i₂ b) S)
          - Space.ofWords R (isolate (insertAt w c₂ (i₂ + 1) b) S)) = 0 :=
    Finset.sum_eq_zero fun S hS => by
      rw [Space.fourTerm_relation_isolate hw h₁ h₂ hne (Finset.mem_powerset.mp hS), smul_zero]
  simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at key
  rw [← key]
  abel

variable (R)

variable {R} in
/-- The weighted sum of the diagrams with some chords made isolated, extended linearly to the
free module on the diagrams, vanishes on the four-term relations, whatever the weight `ε`. -/
theorem OnCircles.fourTerm_le_ker_isolateSum (ε : R) :
    fourTerm R k ≤ LinearMap.ker
      (Finsupp.linearCombination R (OnCircles.isolateSum ε : OnCircles k → Space R k)) := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, k₁, k₂, k₃, k₄, h₁, h₂, hne, rfl⟩
  have hi₁ : i₁ < (w c₁).length := (List.getElem?_eq_some_iff.mp h₁).1
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul]
  rw [OnCircles.isolateSum_mk, OnCircles.isolateSum_mk, OnCircles.isolateSum_mk,
    OnCircles.isolateSum_mk]
  exact sum_isolate_fourTerm ε (IsCodeMissing.of_isCode_insertAt hi₁.le k₁) h₁ h₂ hne


/-! ### Isolated chords -/

/-- When the letter `a` occurs in the word of the circle `c` only, adding `a` to the chords that
are made isolated changes the word of `c` only. -/
theorem isolate_insert_eq_update {w : Fin k → List ℕ} {a : ℕ} {c : Fin k}
    (h : ∀ c', c' ≠ c → a ∉ w c') (S : Finset ℕ) :
    isolate w (insert a S) = Function.update (isolate w S) c (isolateAux (insert a S) ∅ (w c)) := by
  funext c'
  by_cases hc : c' = c
  · subst hc
    rw [Function.update_self, isolate_apply]
  · rw [Function.update_of_ne hc, isolate_apply, isolate_apply]
    refine isolateAux_congr (fun x hx => ?_) fun _ _ _ => Iff.rfl
    rw [Finset.mem_insert]
    constructor
    · rintro (rfl | hxS)
      · exact absurd hx (h c' hc)
      · exact hxS
    · exact Or.inr

/-- Making an isolated chord isolated does not change the class: if a word of a Gauss code reads
`a s a v` with `s` closed, then adding `a` to the chords that are made isolated gives the same
class modulo the four-term relations. -/
theorem Space.ofWords_isolate_insert_of_isolated {w : Fin k → List ℕ} (hw : IsCode w) {c : Fin k}
    {a : ℕ} {s v : List ℕ} (hc : w c = a :: (s ++ a :: v)) (hs : ∀ x ∈ s, s.count x = 2)
    {S : Finset ℕ} (haS : a ∉ S) :
    Space.ofWords R (isolate w (insert a S)) = Space.ofWords R (isolate w S) := by
  have hcount : (w c).count a ≤ 2 := (count_le_count_flat w c a).trans (hw.count_flat_le a)
  rw [hc] at hcount
  simp only [List.count_cons_self, List.count_append] at hcount
  have has : a ∉ s := fun h => by
    have := List.count_pos_iff.mpr h
    omega
  have hav : a ∉ v := fun h => by
    have := List.count_pos_iff.mpr h
    omega
  have hother : ∀ c', c' ≠ c → a ∉ w c' := by
    intro c' hc' hmem
    have h1 := hw.count_flat_le a
    rw [count_flat] at h1
    have h2 : ∑ c'' ∈ ({c', c} : Finset (Fin k)), (w c'').count a ≤ ∑ c'', (w c'').count a :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_pair hc', hc] at h2
    simp only [List.count_cons_self, List.count_append] at h2
    have := List.count_pos_iff.mpr hmem
    omega
  have haS' : a ∈ insert a S := Finset.mem_insert_self a S
  have e1 : isolateAux (insert a S) ∅ (w c)
      = [a] ++ a :: isolateAux S ∅ s ++ isolateAux S (∅ ∪ s.toFinset) v := by
    rw [hc, isolateAux_cons, if_pos haS', if_neg (Finset.notMem_empty _),
      isolateAux_append_cons_of_mem haS' _ _ (Or.inl (Finset.mem_insert_self _ _)),
      isolateAux_append]
    have h1 : isolateAux (insert a S) (insert a ∅) s = isolateAux S ∅ s := by
      refine isolateAux_congr (fun x hx => ?_) fun x hx _ => ?_
      · rw [Finset.mem_insert]
        exact ⟨fun h => h.resolve_left fun hxa => has (hxa ▸ hx), Or.inr⟩
      · simp only [Finset.mem_insert, Finset.notMem_empty, or_false, iff_false]
        exact fun hxa => has (hxa ▸ hx)
    have h2 : isolateAux (insert a S) (insert a ∅ ∪ s.toFinset) v
        = isolateAux S (∅ ∪ s.toFinset) v := by
      refine isolateAux_congr (fun x hx => ?_) fun x hx _ => ?_
      · rw [Finset.mem_insert]
        exact ⟨fun h => h.resolve_left fun hxa => hav (hxa ▸ hx), Or.inr⟩
      · simp only [Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false, false_or]
        exact ⟨fun h => h.resolve_left fun hxa => hav (hxa ▸ hx), Or.inr⟩
    rw [h1, h2]
    simp
  have e2 : isolateAux S ∅ (w c)
      = [a] ++ isolateAux S ∅ s ++ a :: isolateAux S (∅ ∪ s.toFinset) v := by
    rw [hc, isolateAux_cons, if_neg haS, isolateAux_insert_seen_of_notMem haS,
      isolateAux_append_cons_of_notMem_set ∅ haS]
    simp
  have e3 : isolate w S = Function.update (isolate w S) c (isolateAux S ∅ (w c)) :=
    (Function.update_eq_self_iff.mpr rfl).symm
  rw [isolate_insert_eq_update hother, e1, e3, e2, Function.update_idem]
  refine (Space.ofWords_update_stretch R _ c a [a] (isolateAux S ∅ s) _ fun x hx _ => ?_).symm
  rw [count_isolateAux]
  have hxs : x ∈ s := (mem_isolateAux.mp hx).1
  by_cases hxS : x ∈ S
  · rw [if_pos hxS, if_pos ⟨hxs, Finset.notMem_empty _⟩]
  · rw [if_neg hxS, hs x hxs]

/-- The deframing sum of a Gauss code one of whose words reads `a s a v` with `s` closed is
zero. -/
theorem sum_isolate_eq_zero_of_isolated {w : Fin k → List ℕ} (hw : IsCode w) {c : Fin k}
    {a : ℕ} {s v : List ℕ} (hc : w c = a :: (s ++ a :: v)) (hs : ∀ x ∈ s, s.count x = 2) :
    ∑ S ∈ (selfLetters w).powerset, (-1 : R) ^ S.card • Space.ofWords R (isolate w S) = 0 := by
  have ha : a ∈ selfLetters w := by
    refine mem_selfLetters.mpr ⟨c, ?_⟩
    have h1 : (w c).count a ≤ 2 := (count_le_count_flat w c a).trans (hw.count_flat_le a)
    rw [hc] at h1 ⊢
    simp only [List.count_cons_self, List.count_append] at h1 ⊢
    omega
  rw [← Finset.insert_erase ha, Finset.sum_powerset_insert (Finset.notMem_erase a _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun S hS => ?_
  have haS : a ∉ S := fun h => Finset.notMem_erase a _ (Finset.mem_powerset.mp hS h)
  rw [Space.ofWords_isolate_insert_of_isolated R hw hc hs haS, Finset.card_insert_of_notMem haS,
    pow_succ, mul_neg_one, neg_smul, add_neg_cancel]

/-- The deframing of a chord diagram with an isolated chord is zero. -/
theorem OnCircles.isolateSum_neg_one_eq_zero_of_hasIsolatedChord {D : OnCircles k}
    (h : D.HasIsolatedChord) : OnCircles.isolateSum (-1 : R) D = 0 := by
  obtain ⟨w, hw, c, a, s, v, hc, hs⟩ := OnCircles.hasIsolatedChord_iff_exists.mp h
  obtain ⟨hcode, rfl⟩ := OnCircles.exists_mk_of_mem hw
  rw [OnCircles.isolateSum_mk]
  exact sum_isolate_eq_zero_of_isolated R hcode hc hs

/-- The deframing of chord diagrams, extended linearly to the free module on the diagrams,
vanishes on the one-term relations. -/
theorem OnCircles.oneTerm_le_ker_isolateSum_neg_one :
    oneTerm R k ≤ LinearMap.ker
      (Finsupp.linearCombination R (OnCircles.isolateSum (-1 : R) : OnCircles k → Space R k)) := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨D, hD, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_single, one_smul]
  exact OnCircles.isolateSum_neg_one_eq_zero_of_hasIsolatedChord R hD

/-- A Gauss code with chosen self letters made isolated is a Gauss code. -/
theorem IsCode.isolate {w : Fin k → List ℕ} (hw : IsCode w) {S : Finset ℕ}
    (hS : S ⊆ selfLetters w) : IsCode (isolate w S) :=
  hw.of_count_eq <| count_isolate fun x hx _ hc =>
    count_eq_two_of_mem_selfLetters (hw.count_flat_le x) (hS hx) hc

/-- A Gauss code one of whose words reads, from a suitable starting point, `a s a v` with `s`
closed has an isolated chord. -/
theorem OnCircles.hasIsolatedChord_mk_of_isRotated {W : Fin k → List ℕ} (hW : IsCode W)
    {c : Fin k} {a : ℕ} {s v : List ℕ} (hc : W c ~r a :: (s ++ a :: v))
    (hs : ∀ x ∈ s, s.count x = 2) : (OnCircles.mk W hW).HasIsolatedChord := by
  have hrot : ∀ c', W c' ~r Function.update W c (a :: (s ++ a :: v)) c' := fun c' => by
    by_cases hc' : c' = c
    · subst hc'
      rw [Function.update_self]
      exact hc
    · rw [Function.update_of_ne hc']
  have hW' := hW.of_isRotated hrot
  rw [← OnCircles.mk_eq_of_isRotated hW hW' hrot]
  exact OnCircles.hasIsolatedChord_mk hW' (Function.update_self ..) hs

/-- Making a chord isolated gives a diagram with an isolated chord. -/
theorem OnCircles.hasIsolatedChord_mk_isolate {w : Fin k → List ℕ} (hw : IsCode w)
    {S : Finset ℕ} (hS : S ⊆ selfLetters w) (hne : S.Nonempty) :
    (OnCircles.mk (isolate w S) (hw.isolate hS)).HasIsolatedChord := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨c, hc⟩ := mem_selfLetters.mp (hS hx)
  have hmem : x ∈ w c := List.count_pos_iff.mp (by omega)
  obtain ⟨l₁, l₂, hl, h₁⟩ := List.eq_append_cons_of_mem hmem
  refine OnCircles.hasIsolatedChord_mk_of_isRotated (c := c) (a := x) (s := [])
    (v := isolateAux S (insert x (∅ ∪ l₁.toFinset)) l₂ ++ isolateAux S ∅ l₁) _ ?_ (by simp)
  rw [isolate_apply, hl, isolateAux_append_cons_of_notMem hx _ _ (Finset.notMem_empty _) h₁]
  have := List.isRotated_append (l := isolateAux S ∅ l₁)
    (l' := x :: x :: isolateAux S (insert x (∅ ∪ l₁.toFinset)) l₂)
  simpa using this

variable {R} in
/-- Modulo the one-term relations the weighted sum of the diagrams with some chords made isolated
is the diagram itself; in particular this holds for the deframing of a chord diagram. -/
theorem OnCircles.toReduced_isolateSum (ε : R) (D : OnCircles k) :
    Space.toReduced R k (OnCircles.isolateSum ε D) = ReducedSpace.of R D := by
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [OnCircles.isolateSum_mk, map_sum,
    Finset.sum_eq_single (∅ : Finset ℕ)]
  · rw [Finset.card_empty, pow_zero, one_smul, isolate_empty, Space.ofWords_of_isCode R hw,
      Space.toReduced_of]
  · intro S hS hne
    have hS' := Finset.mem_powerset.mp hS
    rw [map_smul, Space.ofWords_of_isCode R (hw.isolate hS'), Space.toReduced_of,
      ReducedSpace.of_eq_zero_of_hasIsolatedChord R
        (OnCircles.hasIsolatedChord_mk_isolate hw hS' (Finset.nonempty_iff_ne_empty.mpr hne)),
      smul_zero]
  · intro h
    exact absurd (Finset.empty_mem_powerset _) h

variable {R} in
/-- The weighted sum of the diagrams with some chords made isolated is homogeneous of the degree
of the diagram; in particular so is the deframing of a chord diagram. -/
theorem OnCircles.isolateSum_mem_degree (ε : R) (D : OnCircles k) :
    OnCircles.isolateSum ε D ∈ Space.degree R k D.order := by
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [OnCircles.isolateSum_mk]
  refine Submodule.sum_mem _ fun S hS => Submodule.smul_mem _ _ ?_
  have hS' := Finset.mem_powerset.mp hS
  rw [Space.ofWords_of_isCode R (hw.isolate hS')]
  have horder : (OnCircles.mk (isolate w S) (hw.isolate hS')).order
      = (OnCircles.mk w hw).order := by
    rw [OnCircles.order_mk, OnCircles.order_mk]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    refine List.Perm.length_eq (List.perm_iff_count.mpr fun a => ?_)
    exact count_isolate (fun x hx _ hc =>
      count_eq_two_of_mem_selfLetters (hw.count_flat_le x) (hS' hx) hc) c a
  rw [← horder]
  exact Space.of_mem_degree R _

end ChordDiagram

end
