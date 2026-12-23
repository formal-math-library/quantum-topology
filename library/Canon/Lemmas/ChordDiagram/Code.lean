/-
Gauss codes of chord diagrams on circles: rotation, renaming, and when two codes give the same
diagram.
-/
import Canon.ChordDiagram.Circles
import Mathlib.Tactic

/-!
# Gauss codes up to rotation and renaming

Two Gauss codes give the same chord diagram exactly when one is obtained from the other by
rotating each word and renaming the letters injectively (`ChordDiagram.OnCircles.mk_eq_mk_iff`).
This file proves that, and provides the tool `ChordDiagram.OnCircles.lift` for defining functions
on diagrams by their values on codes.
-/

namespace ChordDiagram

variable {k : ℕ}

/-- The concatenation of the words of a family. -/
def flat (w : Fin k → List ℕ) : List ℕ := (List.ofFn w).flatten

/-- A letter occurs in the concatenation of a family of words exactly when it occurs in one of
the words. -/
theorem mem_flat {w : Fin k → List ℕ} {a : ℕ} : a ∈ flat w ↔ ∃ c, a ∈ w c := by
  unfold flat
  rw [List.mem_flatten]
  constructor
  · rintro ⟨l, hl, ha⟩
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hl
    exact ⟨c, ha⟩
  · rintro ⟨c, ha⟩
    exact ⟨w c, List.mem_ofFn.mpr ⟨c, rfl⟩, ha⟩

/-- Renaming the letters of a family renames the letters of its concatenation. -/
theorem flat_map (w : Fin k → List ℕ) (f : ℕ → ℕ) :
    flat (fun c => (w c).map f) = (flat w).map f := by
  unfold flat
  rw [List.map_flatten, List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]
  rfl

/-- The number of occurrences of a letter in the concatenation is the sum of its numbers of
occurrences in the words. -/
theorem count_flat (w : Fin k → List ℕ) (a : ℕ) : (flat w).count a = ∑ c, (w c).count a := by
  unfold flat
  rw [List.count_flatten, ← List.sum_ofFn, List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]
  rfl

/-- The length of the concatenation is the sum of the lengths of the words. -/
theorem length_flat (w : Fin k → List ℕ) : (flat w).length = ∑ c, (w c).length := by
  unfold flat
  rw [List.length_flatten, ← List.sum_ofFn, List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]
  rfl

/-- A family of words is a Gauss code exactly when every letter of its concatenation occurs
twice in it. -/
theorem isCode_iff_flat {w : Fin k → List ℕ} : IsCode w ↔ ∀ a ∈ flat w, (flat w).count a = 2 := by
  constructor
  · intro h a ha
    obtain ⟨c, hc⟩ := mem_flat.mp ha
    rw [count_flat]
    exact h c a hc
  · intro h c a ha
    rw [← count_flat]
    exact h a (mem_flat.mpr ⟨c, ha⟩)

/-- The standard form of a family, in terms of its concatenation. -/
theorem standardize_apply (w : Fin k → List ℕ) (c : Fin k) :
    standardize w c = (w c).map fun a => (flat w).idxOf a := rfl

/-- The place of the first occurrence of a letter is not changed by an injective renaming. -/
theorem idxOf_map_of_injOn {l : List ℕ} {f : ℕ → ℕ} (hf : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b)
    {a : ℕ} (ha : a ∈ l) : (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons]
    by_cases hx : x = a
    · subst hx
      simp
    · have hfx : f x ≠ f a := fun h =>
        hx (hf x List.mem_cons_self a ha h)
      have ha' : a ∈ l := by
        rcases List.mem_cons.mp ha with h | h
        · exact absurd h.symm hx
        · exact h
      have hbeq1 : (f x == f a) = false := by simpa using hfx
      have hbeq2 : (x == a) = false := by simpa using hx
      rw [hbeq1, hbeq2]
      simp only [cond_false, add_left_inj]
      exact ih (fun a ha b hb => hf a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) ha'

/-- Renaming the letters of a family injectively does not change its standard form. -/
theorem standardize_map (w : Fin k → List ℕ) (f : ℕ → ℕ)
    (hf : ∀ a ∈ flat w, ∀ b ∈ flat w, f a = f b → a = b) :
    standardize (fun c => (w c).map f) = standardize w := by
  funext c
  rw [standardize_apply, standardize_apply, List.map_map, flat_map]
  apply List.map_congr_left
  intro a ha
  exact idxOf_map_of_injOn hf (mem_flat.mpr ⟨c, ha⟩)

/-- The standard codes of a family are the standard forms of the families obtained from it by
rotating each word. -/
theorem mem_codes {w S : Fin k → List ℕ} :
    S ∈ codes w ↔ ∃ v : Fin k → List ℕ, (∀ c, w c ~r v c) ∧ S = standardize v := by
  unfold codes
  rw [Finset.mem_image]
  constructor
  · rintro ⟨r, -, rfl⟩
    exact ⟨fun c => (w c).rotate (r c), fun c => ⟨r c, rfl⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    choose n hn using hv
    refine ⟨fun c => n c % (w c).length % ((w c).length + 1), ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro c
      rw [Finset.mem_range]
      exact Nat.mod_lt _ (Nat.succ_pos _)
    · congr 1
      funext c
      rw [← hn c]
      rcases Nat.eq_zero_or_pos (w c).length with h0 | hpos
      · rw [List.length_eq_zero_iff.mp h0]
        simp
      · show (w c).rotate (n c % (w c).length % ((w c).length + 1)) = (w c).rotate (n c)
        rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ hpos) (Nat.le_succ _)), List.rotate_mod]

/-- Families whose words are rotations of each other have the same standard codes. -/
theorem codes_eq_of_isRotated {w v : Fin k → List ℕ} (h : ∀ c, w c ~r v c) : codes v = codes w := by
  ext S
  rw [mem_codes, mem_codes]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, fun c => (h c).trans (hu c), rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, fun c => (h c).symm.trans (hu c), rfl⟩

/-- Rotating the words of a family does not change its standard codes. -/
theorem codes_rotate (w : Fin k → List ℕ) (r : Fin k → ℕ) :
    codes (fun c => (w c).rotate (r c)) = codes w :=
  codes_eq_of_isRotated fun c => ⟨r c, rfl⟩

/-- A letter occurs in a family exactly when it occurs in a family of rotated words. -/
theorem mem_flat_of_isRotated {w v : Fin k → List ℕ} (h : ∀ c, w c ~r v c) {a : ℕ} :
    a ∈ flat v ↔ a ∈ flat w := by
  rw [mem_flat, mem_flat]
  exact exists_congr fun c => (h c).mem_iff.symm

/-- Renaming the letters of a family injectively does not change its standard codes. -/
theorem codes_map (w : Fin k → List ℕ) (f : ℕ → ℕ)
    (hf : ∀ a ∈ flat w, ∀ b ∈ flat w, f a = f b → a = b) :
    codes (fun c => (w c).map f) = codes w := by
  ext S
  rw [mem_codes, mem_codes]
  constructor
  · rintro ⟨u, hu, rfl⟩
    choose n hn using hu
    refine ⟨fun c => (w c).rotate (n c), fun c => ⟨n c, rfl⟩, ?_⟩
    have hu' : u = fun c => ((w c).rotate (n c)).map f := by
      funext c
      rw [← hn c, List.map_rotate]
    rw [hu']
    refine standardize_map _ f ?_
    intro a ha b hb
    exact hf a ((mem_flat_of_isRotated fun c => ⟨n c, rfl⟩).mp ha) b
      ((mem_flat_of_isRotated fun c => ⟨n c, rfl⟩).mp hb)
  · rintro ⟨u, hu, rfl⟩
    choose n hn using hu
    refine ⟨fun c => (u c).map f, fun c => ⟨n c, ?_⟩, ?_⟩
    · show ((w c).map f).rotate (n c) = (u c).map f
      rw [← hn c, List.map_rotate]
    · refine (standardize_map _ f ?_).symm
      intro a ha b hb
      exact hf a ((mem_flat_of_isRotated fun c => ⟨n c, hn c⟩).mp ha) b
        ((mem_flat_of_isRotated fun c => ⟨n c, hn c⟩).mp hb)


/-- The standard form of the concatenation. -/
theorem flat_standardize (w : Fin k → List ℕ) :
    flat (standardize w) = (flat w).map fun a => (flat w).idxOf a :=
  flat_map w _

/-- Two families with the same standard form differ by an injective renaming of the letters. -/
theorem exists_map_of_standardize_eq {v v' : Fin k → List ℕ} (h : standardize v = standardize v') :
    ∃ f : ℕ → ℕ, (∀ a ∈ flat v, ∀ b ∈ flat v, f a = f b → a = b) ∧ ∀ c, v' c = (v c).map f := by
  have hc : ∀ c, (v c).map (fun a => (flat v).idxOf a) = (v' c).map (fun a => (flat v').idxOf a) :=
    fun c => congrFun h c
  have hlen : ∀ c, (v c).length = (v' c).length := fun c => by
    have := congrArg List.length (hc c)
    simpa using this
  have hF : (flat v).map (fun a => (flat v).idxOf a) = (flat v').map (fun a => (flat v').idxOf a) := by
    rw [← flat_standardize, ← flat_standardize, h]
  have hFlen : (flat v).length = (flat v').length := by
    have := congrArg List.length hF
    simpa using this
  -- the first place of `a` in `flat v` carries, in `flat v'`, a letter with the same first place
  have key : ∀ a ∈ flat v, ∃ hP : (flat v).idxOf a < (flat v').length,
      (flat v').idxOf ((flat v')[(flat v).idxOf a]) = (flat v).idxOf a := by
    intro a ha
    have hP : (flat v).idxOf a < (flat v).length := List.idxOf_lt_length_of_mem ha
    have hP' : (flat v).idxOf a < (flat v').length := hFlen ▸ hP
    refine ⟨hP', ?_⟩
    have h1 : ((flat v).map (fun a => (flat v).idxOf a))[(flat v).idxOf a]'(by simpa using hP)
        = ((flat v').map (fun a => (flat v').idxOf a))[(flat v).idxOf a]'(by simpa using hP') := by
      simp only [hF]
    rw [List.getElem_map, List.getElem_map, List.getElem_idxOf hP] at h1
    exact h1.symm
  refine ⟨fun a => (flat v').getD ((flat v).idxOf a) 0, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨hP, hPa⟩ := key a ha
    obtain ⟨hQ, hQb⟩ := key b hb
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hP,
      List.getElem?_eq_getElem hQ, Option.getD_some] at hab
    have : (flat v).idxOf a = (flat v).idxOf b := by
      rw [← hPa, ← hQb, hab]
    exact (List.idxOf_inj ha).mp this
  · intro c
    apply List.ext_getElem
    · rw [List.length_map, hlen c]
    · intro p hp' hp
      rw [List.length_map] at hp
      rw [List.getElem_map]
      have h1 : ((v c).map (fun a => (flat v).idxOf a))[p]'(by simpa using hp)
          = ((v' c).map (fun a => (flat v').idxOf a))[p]'(by simpa using hp') := by
        simp only [hc c]
      rw [List.getElem_map, List.getElem_map] at h1
      have hmem : (v' c)[p] ∈ flat v' := mem_flat.mpr ⟨c, List.getElem_mem hp'⟩
      have hlt : (flat v').idxOf ((v' c)[p]) < (flat v').length := List.idxOf_lt_length_of_mem hmem
      show (v' c)[p] = (flat v').getD ((flat v).idxOf ((v c)[p])) 0
      rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
        List.getElem_idxOf hlt]


/-- Rotating the words of a Gauss code gives a Gauss code. -/
theorem IsCode.of_isRotated {w v : Fin k → List ℕ} (hw : IsCode w) (h : ∀ c, w c ~r v c) :
    IsCode v := by
  intro c a ha
  have h1 : ∀ c', (v c').count a = (w c').count a := fun c' =>
    ((h c').perm.count_eq a).symm
  simp only [h1]
  exact hw c a ((h c).mem_iff.mpr ha)

/-- Rotating the words of a Gauss code gives a Gauss code. -/
theorem IsCode.rotate {w : Fin k → List ℕ} (hw : IsCode w) (r : Fin k → ℕ) :
    IsCode fun c => (w c).rotate (r c) :=
  hw.of_isRotated fun c => ⟨r c, rfl⟩

/-- An injective renaming does not change the number of occurrences of a letter. -/
theorem count_map_of_injOn {l : List ℕ} {f : ℕ → ℕ} {a : ℕ}
    (hf : ∀ b ∈ l, f b = f a → b = a) : (l.map f).count (f a) = l.count a := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.count_cons, List.count_cons,
      ih fun b hb => hf b (List.mem_cons_of_mem _ hb)]
    by_cases hx : x = a
    · subst hx
      simp
    · have : f x ≠ f a := fun h => hx (hf x List.mem_cons_self h)
      simp [hx, this]

/-- Renaming the letters of a Gauss code injectively gives a Gauss code. -/
theorem IsCode.map {w : Fin k → List ℕ} (hw : IsCode w) (f : ℕ → ℕ)
    (hf : ∀ a ∈ flat w, ∀ b ∈ flat w, f a = f b → a = b) : IsCode fun c => (w c).map f := by
  rw [isCode_iff_flat] at hw ⊢
  intro a' ha'
  rw [flat_map] at ha' ⊢
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
  rw [count_map_of_injOn fun b hb hba => hf b hb a ha hba]
  exact hw a ha

/-- Rotating the words of a Gauss code does not change its diagram. -/
theorem OnCircles.mk_eq_of_isRotated {w v : Fin k → List ℕ} (hw : IsCode w) (hv : IsCode v)
    (h : ∀ c, w c ~r v c) : OnCircles.mk v hv = OnCircles.mk w hw :=
  Subtype.ext (codes_eq_of_isRotated h)

/-- Renaming the letters of a Gauss code injectively does not change its diagram. -/
theorem OnCircles.mk_map {w : Fin k → List ℕ} (hw : IsCode w) (f : ℕ → ℕ)
    (hf : ∀ a ∈ flat w, ∀ b ∈ flat w, f a = f b → a = b) :
    OnCircles.mk (fun c => (w c).map f) (hw.map f hf) = OnCircles.mk w hw :=
  Subtype.ext (codes_map w f hf)

/-- The standard form of a family is one of its standard codes. -/
theorem standardize_mem_codes (w : Fin k → List ℕ) : standardize w ∈ codes w :=
  mem_codes.mpr ⟨w, fun _ => List.IsRotated.refl _, rfl⟩

/-- Two Gauss codes give the same chord diagram exactly when the second is obtained from the first
by rotating each word and then renaming the letters injectively. -/
theorem OnCircles.mk_eq_mk_iff {w w' : Fin k → List ℕ} (hw : IsCode w) (hw' : IsCode w') :
    OnCircles.mk w' hw' = OnCircles.mk w hw ↔
      ∃ (r : Fin k → ℕ) (f : ℕ → ℕ), (∀ a ∈ flat w, ∀ b ∈ flat w, f a = f b → a = b) ∧
        ∀ c, w' c = ((w c).rotate (r c)).map f := by
  constructor
  · intro h
    have h1 : codes w' = codes w := congrArg Subtype.val h
    have h2 : standardize w' ∈ codes w := h1 ▸ standardize_mem_codes w'
    obtain ⟨v, hv, hs⟩ := mem_codes.mp h2
    choose r hr using hv
    obtain ⟨f, hf, hf'⟩ := exists_map_of_standardize_eq hs.symm
    refine ⟨r, f, ?_, ?_⟩
    · intro a ha b hb
      exact hf a ((mem_flat_of_isRotated fun c => ⟨r c, hr c⟩).mpr ha) b
        ((mem_flat_of_isRotated fun c => ⟨r c, hr c⟩).mpr hb)
    · intro c
      rw [hf' c, hr c]
  · rintro ⟨r, f, hf, h⟩
    have hw'' : w' = fun c => ((w c).rotate (r c)).map f := funext h
    subst hw''
    apply Subtype.ext
    show codes _ = codes w
    rw [codes_map, codes_rotate]
    intro a ha b hb
    exact hf a ((mem_flat_of_isRotated fun c => ⟨r c, rfl⟩).mp ha) b
      ((mem_flat_of_isRotated fun c => ⟨r c, rfl⟩).mp hb)

/-- Every chord diagram is the diagram of a Gauss code. -/
theorem OnCircles.exists_mk (D : OnCircles k) : ∃ (w : Fin k → List ℕ) (h : IsCode w),
    D = OnCircles.mk w h := by
  obtain ⟨S, w, h, rfl⟩ := D
  exact ⟨w, h, rfl⟩

/-- The standard form of a family has words of the same lengths. -/
theorem length_standardize (w : Fin k → List ℕ) (c : Fin k) :
    (standardize w c).length = (w c).length := by
  rw [standardize_apply, List.length_map]

/-- The order of the diagram of a Gauss code is half the total length of the code. -/
theorem OnCircles.order_mk {w : Fin k → List ℕ} (hw : IsCode w) :
    (OnCircles.mk w hw).order = (∑ c, (w c).length) / 2 := by
  unfold OnCircles.order
  show (codes w).sup _ = _
  have h : ∀ S ∈ codes w, (∑ c, (S c).length) / 2 = (∑ c, (w c).length) / 2 := by
    intro S hS
    obtain ⟨v, hv, rfl⟩ := mem_codes.mp hS
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [length_standardize, (hv c).perm.length_eq]
  rw [Finset.sup_congr rfl h]
  exact Finset.sup_const ⟨_, standardize_mem_codes w⟩ _

/-- A function on chord diagrams defined by its values on Gauss codes: the value of `f` at some
Gauss code of the diagram. When `f` takes the same value at all codes of a diagram, this is that
common value (`ChordDiagram.OnCircles.lift_mk`). -/
noncomputable def OnCircles.lift {β : Type*} (f : (Fin k → List ℕ) → β) (D : OnCircles k) : β :=
  f (Classical.choose D.2)

/-- If `f` is invariant under rotating the words and under injective renamings of Gauss codes,
then `OnCircles.lift f` takes the value `f w` at the diagram of any Gauss code `w`. -/
theorem OnCircles.lift_mk {β : Type*} (f : (Fin k → List ℕ) → β)
    (hrot : ∀ (w : Fin k → List ℕ) (r : Fin k → ℕ), IsCode w →
      f (fun c => (w c).rotate (r c)) = f w)
    (hmap : ∀ (w : Fin k → List ℕ) (g : ℕ → ℕ), IsCode w →
      (∀ a ∈ flat w, ∀ b ∈ flat w, g a = g b → a = b) → f (fun c => (w c).map g) = f w)
    {w : Fin k → List ℕ} (hw : IsCode w) : OnCircles.lift f (OnCircles.mk w hw) = f w := by
  unfold OnCircles.lift
  have hspec := Classical.choose_spec (OnCircles.mk w hw).2
  set w' := Classical.choose (OnCircles.mk w hw).2 with hw'def
  have h1 : OnCircles.mk w' hspec.1 = OnCircles.mk w hw := Subtype.ext hspec.2
  obtain ⟨r, g, hg, h⟩ := (OnCircles.mk_eq_mk_iff hw hspec.1).mp h1
  have : w' = fun c => ((w c).rotate (r c)).map g := funext h
  rw [this, hmap _ g (hw.rotate r), hrot w r hw]
  intro a ha b hb
  exact hg a ((mem_flat_of_isRotated fun c => ⟨r c, rfl⟩).mp ha) b
    ((mem_flat_of_isRotated fun c => ⟨r c, rfl⟩).mp hb)


/-- A family of words is a Gauss code with one foot of the chord `b` missing: the letter `b`
occurs once and every other letter that occurs does so twice. -/
def IsCodeMissing (w : Fin k → List ℕ) (b : ℕ) : Prop :=
  (flat w).count b = 1 ∧ ∀ a ∈ flat w, a ≠ b → (flat w).count a = 2

/-- Inserting a letter into a word changes the numbers of occurrences only for that letter. -/
theorem count_flat_insertAt (w : Fin k → List ℕ) (c : Fin k) {i : ℕ} (hi : i ≤ (w c).length)
    (b a : ℕ) : (flat (insertAt w c i b)).count a = (flat w).count a + if a = b then 1 else 0 := by
  rw [count_flat, count_flat]
  have h : ∀ c', (insertAt w c i b c').count a
      = (w c').count a + if c' = c then (if a = b then 1 else 0) else 0 := by
    intro c'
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
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The letters of a family with one more letter inserted. -/
theorem mem_flat_insertAt (w : Fin k → List ℕ) (c : Fin k) {i : ℕ} (hi : i ≤ (w c).length)
    (b a : ℕ) : a ∈ flat (insertAt w c i b) ↔ a = b ∨ a ∈ flat w := by
  rw [mem_flat, mem_flat]
  unfold insertAt
  constructor
  · rintro ⟨c', hc'⟩
    by_cases hc : c' = c
    · subst hc
      rw [Function.update_self, List.mem_insertIdx hi] at hc'
      rcases hc' with h | h
      · exact Or.inl h
      · exact Or.inr ⟨c', h⟩
    · rw [Function.update_of_ne hc] at hc'
      exact Or.inr ⟨c', hc'⟩
  · rintro (h | ⟨c', hc'⟩)
    · refine ⟨c, ?_⟩
      rw [Function.update_self, List.mem_insertIdx hi]
      exact Or.inl h
    · by_cases hc : c' = c
      · subst hc
        refine ⟨c', ?_⟩
        rw [Function.update_self, List.mem_insertIdx hi]
        exact Or.inr hc'
      · refine ⟨c', ?_⟩
        rw [Function.update_of_ne hc]
        exact hc'

/-- Putting the missing foot back anywhere gives a Gauss code. -/
theorem IsCodeMissing.isCode_insertAt {w : Fin k → List ℕ} {b : ℕ} (h : IsCodeMissing w b)
    (c : Fin k) {i : ℕ} (hi : i ≤ (w c).length) : IsCode (insertAt w c i b) := by
  rw [isCode_iff_flat]
  intro a ha
  rw [count_flat_insertAt w c hi]
  rw [mem_flat_insertAt w c hi] at ha
  by_cases hab : a = b
  · subst hab
    rw [h.1]
    simp
  · rcases ha with ha | ha
    · exact absurd ha hab
    · rw [h.2 a ha hab]
      simp [hab]

end ChordDiagram
