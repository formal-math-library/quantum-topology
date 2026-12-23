/-
Counting the letters of lune words.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LuneFace
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Counting the letters of lune words

The number modulo two of the sets of letters that make a word from `i` to `j` satisfies the
recursion of the chains: the first letter is the step after `i`, and then comes a lune on the other
side and the letters of a shorter word.  For a lune the sets with a peak are the root faces.

## Main results

* `BorderedFloer.CurveFloer.wordCount_eq`: the recursion.
* `BorderedFloer.CurveFloer.wordCount_true_of_forward`: the count at a forward pair.
-/

noncomputable section

namespace BorderedFloer.CurveFloer

variable {w w' : ℕ → ℝ} {up b : Bool} {i j : ℕ} {S : Finset ℕ}

/-- `S` is the set of letters of a word on the side `up` from `i` to `j`, with a peak if `b`. -/
structure IsLetters (w : ℕ → ℝ) (up b : Bool) (i j : ℕ) (S : Finset ℕ) : Prop where
  /-- The letters are steps of the walk. -/
  bounds : ∀ a ∈ S, i ≤ a ∧ a < j
  /-- The first step is a letter. -/
  first_mem : i ∈ S
  /-- Between two consecutive letters lies a child. -/
  child : ∀ a ∈ S, a + 1 < j →
    ∃ c ∈ S, a + 1 < c ∧ (∀ e ∈ S, e ≤ a ∨ c ≤ e) ∧ IsLune w (!up) (a + 1) c
  /-- With a peak one letter is forward and the others backward, without all are backward. -/
  kind : if b then ∃ P ∈ S, Forward w up P (P + 1) ∧ ∀ a ∈ S, a ≠ P → Forward w up (a + 1) a
    else ∀ a ∈ S, Forward w up (a + 1) a

/-- A root face is a set of letters with a peak whose word runs forward. -/
theorem isFace_iff_isLetters :
    IsFace w up i j S ↔ IsLetters w up true i j S ∧ Forward w up i j :=
  ⟨fun h => ⟨⟨h.bounds, h.first_mem, h.child, by simpa using h.peak⟩, h.chord⟩,
    fun h => ⟨h.1.bounds, h.1.first_mem, h.1.child, by simpa using h.1.kind, h.2⟩⟩

/-- No pair of places is forward in both directions. -/
theorem Forward.asymm {p q : ℕ} (h : Forward w up p q) : ¬ Forward w up q p := by
  cases up <;> simp only [Forward, if_true, Bool.false_eq_true, if_false] at h ⊢ <;>
    exact h.not_gt

/-- The letters of a word are its first step and the letters after a lune on the other side. -/
theorem isLetters_iff : IsLetters w up b i j S ↔
    (S = {i} ∧ j = i + 1 ∧ (if b then Forward w up i (i + 1) else Forward w up (i + 1) i)) ∨
      ∃ l, i + 1 < l ∧ l < j ∧ IsLune w (!up) (i + 1) l ∧ ∃ T, S = insert i T ∧
        (Forward w up (i + 1) i ∧ IsLetters w up b l j T ∨
          b = true ∧ Forward w up i (i + 1) ∧ IsLetters w up false l j T) := by
  constructor
  · intro h
    have hij := (h.bounds i h.first_mem).2
    by_cases hlast : i + 1 < j
    · obtain ⟨l, hl, hil, hgap, hlune⟩ := h.child i h.first_mem hlast
      have hlT : ∀ a ∈ S.erase i, l ≤ a ∧ a < j := fun a ha => by
        rw [Finset.mem_erase] at ha
        obtain ⟨h1, h2⟩ := h.bounds a ha.2
        exact ⟨(hgap a ha.2).resolve_left (by omega), h2⟩
      have hchild : ∀ a ∈ S.erase i, a + 1 < j → ∃ c ∈ S.erase i, a + 1 < c ∧
          (∀ e ∈ S.erase i, e ≤ a ∨ c ≤ e) ∧ IsLune w (!up) (a + 1) c := fun a ha ha' => by
        obtain ⟨c, hc, h1, h2, h3⟩ := h.child a (Finset.mem_of_mem_erase ha) ha'
        exact ⟨c, Finset.mem_erase.2 ⟨by have := hlT a ha; omega, hc⟩, h1,
          fun e he => h2 e (Finset.mem_of_mem_erase he), h3⟩
      have hfirst : l ∈ S.erase i := Finset.mem_erase.2 ⟨by omega, hl⟩
      refine Or.inr ⟨l, hil, (h.bounds l hl).2, hlune, S.erase i,
        (Finset.insert_erase h.first_mem).symm, ?_⟩
      have hk := h.kind
      cases b
      · simp only [Bool.false_eq_true, if_false] at hk
        exact Or.inl ⟨hk i h.first_mem, hlT, hfirst, hchild,
          by simpa using fun a _ ha => hk a ha⟩
      · simp only [if_true] at hk
        obtain ⟨P, hP, hP1, hP2⟩ := hk
        by_cases hiP : i = P
        · subst hiP
          exact Or.inr ⟨rfl, hP1, hlT, hfirst, hchild,
            by simpa using fun a hne ha => hP2 a ha hne⟩
        · refine Or.inl ⟨hP2 i h.first_mem hiP, hlT, hfirst, hchild, ?_⟩
          simp only [if_true]
          exact ⟨P, Finset.mem_erase.2 ⟨Ne.symm hiP, hP⟩, hP1,
            fun a ha hne => hP2 a (Finset.mem_of_mem_erase ha) hne⟩
    · have hS : S = {i} := Finset.eq_singleton_iff_unique_mem.2
        ⟨h.first_mem, fun a ha => by have := h.bounds a ha; omega⟩
      refine Or.inl ⟨hS, by omega, ?_⟩
      have hk := h.kind
      cases b <;> simpa [hS] using hk
  · rintro (⟨rfl, rfl, hb⟩ | ⟨l, hil, hlj, hlune, T, rfl, hT⟩)
    · exact ⟨by simp, by simp, by simp, by cases b <;> simpa using hb⟩
    · obtain ⟨hbd, hfst, hch⟩ : (∀ a ∈ T, l ≤ a ∧ a < j) ∧ l ∈ T ∧ ∀ a ∈ T, a + 1 < j →
          ∃ c ∈ T, a + 1 < c ∧ (∀ e ∈ T, e ≤ a ∨ c ≤ e) ∧ IsLune w (!up) (a + 1) c := by
        rcases hT with ⟨-, h⟩ | ⟨-, -, h⟩ <;> exact ⟨h.bounds, h.first_mem, h.child⟩
      refine ⟨fun a ha => ?_, by simp, fun a ha ha' => ?_, ?_⟩
      · rcases Finset.mem_insert.1 ha with rfl | ha
        · omega
        · have := hbd a ha; omega
      · rcases Finset.mem_insert.1 ha with rfl | haT
        · refine ⟨l, by simp [hfst], hil, fun e he => ?_, hlune⟩
          rcases Finset.mem_insert.1 he with rfl | he
          · exact Or.inl le_rfl
          · exact Or.inr (hbd e he).1
        · obtain ⟨c, hc, h1, h2, h3⟩ := hch a haT ha'
          refine ⟨c, by simp [hc], h1, fun e he => ?_, h3⟩
          rcases Finset.mem_insert.1 he with rfl | he
          · exact Or.inl (by have := hbd a haT; omega)
          · exact h2 e he
      · rcases hT with ⟨hback, h⟩ | ⟨rfl, hfwd, h⟩
        · have hk := h.kind
          cases b
          · simp only [Bool.false_eq_true, if_false] at hk ⊢
            simpa [hback] using hk
          · simp only [if_true] at hk ⊢
            obtain ⟨P, hP, hP1, hP2⟩ := hk
            refine ⟨P, by simp [hP], hP1, fun a ha hne => ?_⟩
            rcases Finset.mem_insert.1 ha with rfl | ha
            · exact hback
            · exact hP2 a ha hne
        · have hk := h.kind
          simp only [Bool.false_eq_true, if_false] at hk
          simp only [if_true]
          exact ⟨i, by simp, hfwd, fun a ha hne => hk a ((Finset.mem_insert.1 ha).resolve_left hne)⟩

open Classical in
/-- The sets of letters of the words from `i` to `j`. -/
def letterSets (w : ℕ → ℝ) (up b : Bool) (i j : ℕ) : Finset (Finset ℕ) :=
  (Finset.Ico i j).powerset.filter fun S => IsLetters w up b i j S

/-- Membership in the sets of letters. -/
theorem mem_letterSets : S ∈ letterSets w up b i j ↔ IsLetters w up b i j S := by
  simp only [letterSets, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  exact fun h a ha => Finset.mem_Ico.2 (h.bounds a ha)

/-- The number of the sets of letters modulo two. -/
def wordCount (w : ℕ → ℝ) (up b : Bool) (i j : ℕ) : ZMod 2 :=
  (letterSets w up b i j).card

open Classical in
/-- The recursion of the count. -/
theorem wordCount_eq : wordCount w up b i j =
    (if j = i + 1 ∧ (if b then Forward w up i (i + 1) else Forward w up (i + 1) i) then 1 else 0) +
      ∑ l ∈ (Finset.Ioo (i + 1) j).filter (fun l => IsLune w (!up) (i + 1) l),
        ((if Forward w up (i + 1) i then wordCount w up b l j else 0) +
          if b = true ∧ Forward w up i (i + 1) then wordCount w up false l j else 0) := by
  set F : ℕ → Finset (Finset ℕ) := fun l =>
    (if Forward w up (i + 1) i then letterSets w up b l j else ∅) ∪
      if b = true ∧ Forward w up i (i + 1) then letterSets w up false l j else ∅ with hF
  set s := (Finset.Ioo (i + 1) j).filter fun l => IsLune w (!up) (i + 1) l
  set one : Finset (Finset ℕ) :=
    if j = i + 1 ∧ (if b then Forward w up i (i + 1) else Forward w up (i + 1) i) then {{i}} else ∅
  have hFmem : ∀ l T, T ∈ F l → (∀ a ∈ T, l ≤ a) ∧ l ∈ T := fun l T hT => by
    simp only [hF, Finset.mem_union] at hT
    rcases hT with hT | hT <;> split_ifs at hT <;>
      simp only [Finset.notMem_empty, mem_letterSets] at hT
    · exact ⟨fun a ha => (hT.bounds a ha).1, hT.first_mem⟩
    · exact ⟨fun a ha => (hT.bounds a ha).1, hT.first_mem⟩
  have hset : letterSets w up b i j = one ∪ s.biUnion fun l => (F l).image (insert i) := by
    ext S
    rw [mem_letterSets, isLetters_iff]
    simp only [one, s, hF, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_filter, Finset.mem_Ioo]
    refine or_congr ?_ ⟨?_, ?_⟩
    · split_ifs <;> simp_all
    · rintro ⟨l, h1, h2, h3, T, rfl, hT⟩
      refine ⟨l, ⟨⟨h1, h2⟩, h3⟩, T, ?_, rfl⟩
      rcases hT with ⟨h4, h5⟩ | ⟨h4, h5, h6⟩
      · exact Or.inl (by rw [if_pos h4, mem_letterSets]; exact h5)
      · exact Or.inr (by rw [if_pos ⟨h4, h5⟩, mem_letterSets]; exact h6)
    · rintro ⟨l, ⟨⟨h1, h2⟩, h3⟩, T, hT, rfl⟩
      refine ⟨l, h1, h2, h3, T, rfl, ?_⟩
      rcases hT with hT | hT <;> split_ifs at hT with h4 <;>
        simp only [Finset.notMem_empty, mem_letterSets] at hT
      · exact Or.inl ⟨h4, hT⟩
      · exact Or.inr ⟨h4.1, h4.2, hT⟩
  have hnot : ∀ l ∈ s, ∀ T ∈ F l, i ∉ T := fun l hl T hT hi => by
    simp only [s, Finset.mem_filter, Finset.mem_Ioo] at hl
    have := (hFmem l T hT).1 i hi
    omega
  have hdis : Disjoint one (s.biUnion fun l => (F l).image (insert i)) := by
    simp only [Finset.disjoint_left, one]
    intro S hS hS'
    simp only [s, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Ioo] at hS'
    obtain ⟨l, ⟨⟨h1, h2⟩, -⟩, -⟩ := hS'
    have hne : j ≠ i + 1 := by omega
    simp [hne] at hS
  have hpw : (s : Set ℕ).PairwiseDisjoint fun l => (F l).image (insert i) := by
    intro l hl l' hl' hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
    rintro _ ⟨T, hT, rfl⟩ ⟨T', hT', he⟩
    have hTT : T' = T := by
      rw [← Finset.erase_insert (hnot l' hl' T' hT'), he, Finset.erase_insert (hnot l hl T hT)]
    subst hTT
    exact hne (le_antisymm ((hFmem l T' hT).1 l' (hFmem l' T' hT').2)
      ((hFmem l' T' hT').1 l (hFmem l T' hT).2))
  have hone : (one.card : ZMod 2) =
      if j = i + 1 ∧ (if b then Forward w up i (i + 1) else Forward w up (i + 1) i) then 1 else 0 := by
    simp only [one]
    split_ifs <;> simp
  rw [wordCount, hset, Finset.card_union_of_disjoint hdis, Finset.card_biUnion hpw, Nat.cast_add,
    Nat.cast_sum, hone]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun l hl => ?_)
  rw [Finset.card_image_of_injOn fun T hT T' hT' h => by
    rw [← Finset.erase_insert (hnot l hl T hT), h, Finset.erase_insert (hnot l hl T' hT')]]
  simp only [hF]
  by_cases h1 : Forward w up (i + 1) i
  · simp [h1, fun h => h1.asymm h, wordCount]
  · by_cases h2 : b = true ∧ Forward w up i (i + 1) <;> simp [h1, h2, wordCount]

/-- No word joins a place to one that is not after it. -/
theorem wordCount_eq_zero_of_le (h : j ≤ i) : wordCount w up b i j = 0 := by
  have : letterSets w up b i j = ∅ := Finset.eq_empty_of_forall_notMem fun S hS => by
    have := (mem_letterSets.1 hS).bounds i (mem_letterSets.1 hS).first_mem
    omega
  simp [wordCount, this]

/-- The count only depends on the places between the ends. -/
theorem wordCount_congr (h : ∀ k, i ≤ k → k ≤ j → w k = w' k) :
    wordCount w up b i j = wordCount w' up b i j := by
  have key : ∀ {v v' : ℕ → ℝ}, (∀ k, i ≤ k → k ≤ j → v k = v' k) → ∀ S,
      IsLetters v up b i j S → IsLetters v' up b i j S := by
    intro v v' hv S hS
    have hF : ∀ p q, i ≤ p → p ≤ j → i ≤ q → q ≤ j → Forward v up p q → Forward v' up p q :=
      fun p q a1 a2 a3 a4 hf => by simpa only [Forward, hv p a1 a2, hv q a3 a4] using hf
    refine ⟨hS.bounds, hS.first_mem, fun a ha ha' => ?_, ?_⟩
    · obtain ⟨c, hc, h1, h2, h3⟩ := hS.child a ha ha'
      exact ⟨c, hc, h1, h2, h3.comp (g := id)
        (fun k hk hk' => (hv k (by have := hS.bounds a ha; omega)
          (by have := hS.bounds c hc; omega)).symm) fun _ _ _ => rfl⟩
    · have hk := hS.kind
      have hb := hS.bounds
      cases b
      · simp only [Bool.false_eq_true, if_false] at hk ⊢
        exact fun a ha => hF _ _ (by have := hb a ha; omega) (hb a ha).2 (hb a ha).1
          (hb a ha).2.le (hk a ha)
      · simp only [if_true] at hk ⊢
        obtain ⟨P, hP, h1, h2⟩ := hk
        exact ⟨P, hP, hF _ _ (hb P hP).1 (hb P hP).2.le (by have := hb P hP; omega) (hb P hP).2 h1,
          fun a ha hne => hF _ _ (by have := hb a ha; omega) (hb a ha).2 (hb a ha).1
            (hb a ha).2.le (h2 a ha hne)⟩
  simp only [wordCount]
  congr 2
  ext S
  simp only [mem_letterSets]
  exact ⟨key h S, key (fun k hk hk' => (h k hk hk').symm) S⟩

open Classical in
/-- At a forward pair of places the count with a peak says whether there is a lune, if lunes have
only one root face. -/
theorem wordCount_true_of_forward (hu : ∀ S T, IsFace w up i j S → IsFace w up i j T → S = T)
    (hf : Forward w up i j) :
    wordCount w up true i j = if IsLune w up i j then 1 else 0 := by
  split_ifs with h
  · obtain ⟨S, hS⟩ := isLune_iff_exists_isFace.1 h
    have : letterSets w up true i j = {S} := Finset.eq_singleton_iff_unique_mem.2
      ⟨mem_letterSets.2 (isFace_iff_isLetters.1 hS).1,
        fun T hT => hu T S (isFace_iff_isLetters.2 ⟨mem_letterSets.1 hT, hf⟩) hS⟩
    simp [wordCount, this]
  · have : letterSets w up true i j = ∅ := Finset.eq_empty_of_forall_notMem fun T hT =>
      h (isFace_iff_isLetters.2 ⟨mem_letterSets.1 hT, hf⟩).isLune
    simp [wordCount, this]

end BorderedFloer.CurveFloer

end
