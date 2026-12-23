/-
Compression of a one-face chord pattern along some of its chords.
-/
import Canon.Lemmas.DefectTQFT.AGS.ChordWord
import Mathlib.Data.List.TakeWhile

/-!
# Compression of a chord pattern

Let some chords of a pattern with one face form a pattern with one face by themselves. The other
ends lie in the gaps at the corners of that smaller pattern. Lined up along its walk, they form
again a pattern with one face, whose word is that of the given pattern without the letters of the
chosen chords. Each element is corrected by the values of the parts of the smaller word that are
still to be read at its two ends; the word of the given pattern then has the product of the two
values.

## Main definitions

* `FreeGroup.ChordPattern.sub`, `free`: the ends of the chosen chords and the others.
* `FreeGroup.ChordPattern.subCorner`: the corner of the smaller pattern that contains a corner.
* `FreeGroup.ChordPattern.compress`, `compressMarking`: the compression.

## Main results

* `FreeGroup.ChordPattern.IsFace.compress`: the compression has one face, with the shortened word.
-/

namespace FreeGroup.ChordPattern

variable {α : Type*} [DecidableEq α]

/-- The ends of the chords in `P`. -/
def sub (σ : List (α × Bool)) (P : List α) : List (α × Bool) :=
  σ.filter fun l => decide (l.1 ∈ P)

/-- The ends of the chords outside `P`. -/
def free (σ : List (α × Bool)) (P : List α) : List (α × Bool) :=
  σ.filter fun l => decide (l.1 ∉ P)

/-- The ends up to a corner. -/
def before (σ : List (α × Bool)) : Option (α × Bool) → List (α × Bool)
  | none => []
  | some x => σ.take (σ.idxOf x + 1)

/-- The ends after a corner. -/
def after (σ : List (α × Bool)) : Option (α × Bool) → List (α × Bool)
  | none => σ
  | some x => σ.drop (σ.idxOf x + 1)

/-- The corner of the chords in `P` that contains a corner. -/
def subCorner (σ : List (α × Bool)) (P : List α) (k : Option (α × Bool)) : Option (α × Bool) :=
  (sub (before σ k) P).getLast?

/-- The free ends that follow a corner. -/
def gap (σ : List (α × Bool)) (P : List α) (k : Option (α × Bool)) : List (α × Bool) :=
  (after σ k).takeWhile fun l => decide (l.1 ∉ P)

/-- The letters of the smaller word still to be read at one of its corners. -/
def rest (σ : List (α × Bool)) (P : List α) : Option (α × Bool) → List (α × Bool)
  | none => word (sub σ P)
  | some p => ((word (sub σ P)).dropWhile fun x => decide (x ≠ flipLetter p)).tail

/-- The free ends still to come from a corner along the walk of the smaller pattern. -/
def remainder (σ : List (α × Bool)) (P : List α) (k : Option (α × Bool)) : List (α × Bool) :=
  gap σ P k ++ (rest σ P (subCorner σ P k)).flatMap fun v => gap σ P (some (flipLetter v))

/-- The free ends lined up along the walk of the smaller pattern. -/
def compress (σ : List (α × Bool)) (P : List α) : List (α × Bool) :=
  remainder σ P none

section Marking

variable {G : Type*} [Group G]

/-- The correction at a corner of the smaller pattern. -/
def potential (σ : List (α × Bool)) (P : List α) (f : α → G) (k : Option (α × Bool)) : G :=
  (wordValue f (rest σ P k))⁻¹

/-- The corrected elements. -/
def compressMarking (σ : List (α × Bool)) (P : List α) (f : α → G) (x : α) : G :=
  if x ∈ P then f x
  else potential σ P f (subCorner σ P (some (x, true))) * f x *
    (potential σ P f (subCorner σ P (some (x, false))))⁻¹

theorem letterValue_compressMarking (σ : List (α × Bool)) {P : List α} (f : α → G)
    {l : α × Bool} (h : l.1 ∉ P) :
    letterValue (compressMarking σ P f) l = potential σ P f (subCorner σ P (some l)) *
      letterValue f l * (potential σ P f (subCorner σ P (some (flipLetter l))))⁻¹ := by
  rcases l with ⟨x, _ | _⟩ <;> simp [letterValue, compressMarking, flipLetter, h, mul_assoc]

end Marking

variable {σ w : List (α × Bool)} {P : List α}

theorem mem_sub {l : α × Bool} : l ∈ sub σ P ↔ l ∈ σ ∧ l.1 ∈ P := by simp [sub]

theorem mem_free {l : α × Bool} : l ∈ free σ P ↔ l ∈ σ ∧ l.1 ∉ P := by simp [free]

theorem sub_append (A B : List (α × Bool)) : sub (A ++ B) P = sub A P ++ sub B P := by
  simp [sub]

theorem before_append_after (σ : List (α × Bool)) (k : Option (α × Bool)) :
    before σ k ++ after σ k = σ := by
  cases k <;> simp [before, after]

theorem nextEnd_eq_head_after (σ : List (α × Bool)) (k : Option (α × Bool)) :
    nextEnd σ k = (after σ k).head? := by
  cases k <;> simp [nextEnd, after, List.head?_drop]

theorem before_after_of_split {C D : List (α × Bool)} {v : α × Bool} (e : σ = C ++ v :: D)
    (h : v ∉ C) : before σ (some v) = C ++ [v] ∧ after σ (some v) = D := by
  subst e
  simp [before, after, List.idxOf_append_of_notMem h, List.take_append, List.drop_append,
    List.take_of_length_le]

/-- The data at the corner after the next end. -/
theorem before_after_step (hn : σ.Nodup) {k : Option (α × Bool)} {v : α × Bool}
    (h : nextEnd σ k = some v) :
    before σ (some v) = before σ k ++ [v] ∧ after σ k = v :: after σ (some v) := by
  rw [nextEnd_eq_head_after, List.head?_eq_some_iff] at h
  obtain ⟨D, hD⟩ := h
  have e := before_append_after σ k
  rw [hD] at e
  obtain ⟨h₁, h₂⟩ := before_after_of_split e.symm (nodup_split (e.symm ▸ hn)).1
  exact ⟨h₁, by rw [hD, h₂]⟩

theorem after_eq_nil {k : Option (α × Bool)} (h : nextEnd σ k = none) : after σ k = [] := by
  simpa [nextEnd_eq_head_after] using h

theorem nextEnd_getLast {A B : List (α × Bool)} (hn : (A ++ B).Nodup) :
    nextEnd (A ++ B) A.getLast? = B.head? := by
  rcases List.eq_nil_or_concat' A with rfl | ⟨A', a, rfl⟩
  · simp [nextEnd]
  · simp only [List.append_assoc, List.singleton_append] at hn ⊢
    rw [show (A' ++ [a]).getLast? = some a by simp]
    exact nextEnd_append (nodup_split hn).1

theorem nextEnd_subCorner (hn : σ.Nodup) (k : Option (α × Bool)) :
    nextEnd (sub σ P) (subCorner σ P k) = (sub (after σ k) P).head? := by
  have e : sub σ P = sub (before σ k) P ++ sub (after σ k) P := by
    rw [← sub_append, before_append_after]
  rw [e]
  exact nextEnd_getLast (e ▸ hn.filter _)

theorem subCorner_step (hn : σ.Nodup) {k : Option (α × Bool)} {v : α × Bool}
    (h : nextEnd σ k = some v) :
    subCorner σ P (some v) = if v.1 ∈ P then some v else subCorner σ P k := by
  rw [subCorner, (before_after_step hn h).1, sub_append]
  by_cases hv : v.1 ∈ P <;> simp [sub, hv, subCorner]

theorem gap_step (hn : σ.Nodup) {k : Option (α × Bool)} {v : α × Bool}
    (h : nextEnd σ k = some v) :
    gap σ P k = if v.1 ∈ P then [] else v :: gap σ P (some v) := by
  rw [gap, (before_after_step hn h).2]
  by_cases hv : v.1 ∈ P <;> simp [gap, hv]

theorem subCorner_of_mem (hn : σ.Nodup) {v : α × Bool} (hv : v ∈ σ) (hP : v.1 ∈ P) :
    subCorner σ P (some v) = some v := by
  obtain ⟨C, D, rfl⟩ := List.append_of_mem hv
  rw [subCorner, (before_after_of_split rfl (nodup_split hn).1).1, sub_append]
  simp [sub, hP]

/-- A corner that keeps the ends of `P` and its own end keeps its smaller corner. -/
theorem subCorner_filter (σ : List (α × Bool)) {x : α × Bool} {p : α × Bool → Bool}
    (hp : ∀ l, l.1 ∈ P → p l = true) (hx : p x = true) :
    subCorner (σ.filter p) P (some x) = subCorner σ P (some x) := by
  have hsub : ∀ u : List (α × Bool), sub (u.filter p) P = sub u P := fun u => by
    rw [sub, sub, List.filter_filter]
    exact List.filter_congr fun l _ => by
      by_cases hl : l.1 ∈ P <;> simp [hl, hp]
  by_cases h : x ∈ σ
  · obtain ⟨C, D, e, hC, -⟩ : ∃ C D, σ = C ++ x :: D ∧ x ∉ C ∧ True := by
      obtain ⟨C, D, e⟩ := List.eq_append_cons_of_mem h
      exact ⟨C, D, e.1, e.2, trivial⟩
    have e' : σ.filter p = C.filter p ++ x :: D.filter p := by simp [e, hx]
    rw [subCorner, subCorner, (before_after_of_split e hC).1,
      (before_after_of_split e' (fun hx' => hC (List.mem_filter.1 hx').1)).1, sub_append,
      sub_append, hsub]
  · have h' : x ∉ σ.filter p := fun hx' => h (List.mem_filter.1 hx').1
    rw [subCorner, subCorner, before, before, List.idxOf_of_notMem h, List.idxOf_of_notMem h',
      List.take_of_length_le (Nat.le_succ _), List.take_of_length_le (Nat.le_succ _), hsub]

/-- A corner of the smaller pattern. -/
theorem subCorner_valid (σ : List (α × Bool)) (k : Option (α × Bool)) :
    ∀ p ∈ subCorner σ P k, p ∈ sub σ P := fun p hp => by
  rw [← before_append_after σ k, sub_append]
  exact List.mem_append_left _ (List.mem_of_getLast? hp)

section Rest

variable (hP : IsFace (sub σ P) (word (sub σ P)))
include hP

theorem exists_isPath_rest {k : Option (α × Bool)} (hk : ∀ p ∈ k, p ∈ sub σ P) :
    ∃ k', IsPath (sub σ P) k (rest σ P k) k' ∧ nextEnd (sub σ P) k' = none := by
  obtain ⟨k', hp, hk'⟩ := hP.path
  cases k with
  | none => exact ⟨k', hp, hk'⟩
  | some p =>
    obtain ⟨A, B, e, hA⟩ :=
      List.eq_append_cons_of_mem (hP.perm.mem_iff.2 (hP.flip_mem p (hk p rfl)))
    rw [e] at hp
    obtain ⟨m, -, -, hB⟩ := isPath_append_iff.1 hp
    rw [flipLetter_flipLetter] at hB
    refine ⟨k', ?_, hk'⟩
    have : rest σ P (some p) = B := by
      rw [rest, e, List.dropWhile_append_of_pos fun a ha => by
        simpa using fun h : a = flipLetter p => hA (h ▸ ha)]
      simp
    rwa [this]

theorem rest_eq_cons {k : Option (α × Bool)} {v : α × Bool} (hk : ∀ p ∈ k, p ∈ sub σ P)
    (h : nextEnd (sub σ P) k = some v) : rest σ P k = v :: rest σ P (some (flipLetter v)) := by
  obtain ⟨m, hm, hm'⟩ := exists_isPath_rest hP hk
  obtain ⟨m', hp, hp'⟩ := exists_isPath_rest hP (k := some (flipLetter v))
    fun p e => Option.some.inj e ▸ hP.flip_mem v (mem_of_nextEnd h)
  exact (hm.unique hm' (show IsPath (sub σ P) k (v :: _) m' from ⟨h, hp⟩) hp').1

theorem rest_eq_nil {k : Option (α × Bool)} (hk : ∀ p ∈ k, p ∈ sub σ P)
    (h : nextEnd (sub σ P) k = none) : rest σ P k = [] := by
  obtain ⟨m, hm, hm'⟩ := exists_isPath_rest hP hk
  exact (hm.unique hm' (show IsPath (sub σ P) k [] k from rfl) h).1

variable {k : Option (α × Bool)} {v : α × Bool} (hn : σ.Nodup)
include hn

omit hP in
theorem nextEnd_subCorner_of_mem (h : nextEnd σ k = some v) (hv : v.1 ∈ P) :
    nextEnd (sub σ P) (subCorner σ P k) = some v := by
  rw [nextEnd_subCorner hn, (before_after_step hn h).2]
  simp [sub, hv]

theorem rest_subCorner_eq_nil (h : nextEnd σ k = none) : rest σ P (subCorner σ P k) = [] :=
  rest_eq_nil hP (subCorner_valid σ k) <| by
    rw [nextEnd_subCorner hn, after_eq_nil h]
    rfl

omit hP in
theorem remainder_step_free (h : nextEnd σ k = some v) (hv : v.1 ∉ P) :
    remainder σ P k = v :: remainder σ P (some v) := by
  simp [remainder, gap_step hn h, subCorner_step hn h, hv]

theorem remainder_step_mem (h : nextEnd σ k = some v) (hv : v.1 ∈ P) :
    remainder σ P k = remainder σ P (some (flipLetter v)) := by
  have hf : flipLetter v ∈ sub σ P := hP.flip_mem v (mem_sub.2 ⟨mem_of_nextEnd h, hv⟩)
  rw [remainder, remainder, gap_step hn h, if_pos hv,
    rest_eq_cons hP (subCorner_valid σ k) (nextEnd_subCorner_of_mem hn h hv),
    subCorner_of_mem hn (mem_sub.1 hf).1 (mem_sub.1 hf).2]
  simp

theorem remainder_eq_nil (h : nextEnd σ k = none) : remainder σ P k = [] := by
  simp [remainder, gap, after_eq_nil h, rest_subCorner_eq_nil hP hn h]

end Rest

variable (hn : σ.Nodup) (hP : IsFace (sub σ P) (word (sub σ P)))

include hn hP in
/-- The compression ends with the remainder of every corner. -/
theorem exists_compress_eq_append {C D : List (α × Bool)} (e : σ = C ++ D) :
    ∃ A, compress σ P = A ++ remainder σ P C.getLast? := by
  induction C using List.reverseRecOn generalizing D with
  | nil => exact ⟨[], rfl⟩
  | append_singleton C x ih =>
    rw [List.append_assoc, List.singleton_append] at e
    obtain ⟨A, hA⟩ := ih e
    have h : nextEnd σ C.getLast? = some x := by
      rw [e, nextEnd_getLast (e ▸ hn)]
      rfl
    rw [show (C ++ [x]).getLast? = some x by simp]
    by_cases hx : x.1 ∈ P
    · have hxσ : x ∈ σ := by simp [e]
      have hmem : flipLetter x ∈ word (sub σ P) :=
        hP.perm.mem_iff.2 (hP.flip_mem x (mem_sub.2 ⟨hxσ, hx⟩))
      obtain ⟨U, V, hU, hUx⟩ := List.eq_append_cons_of_mem hmem
      have hrest : rest σ P (some x) = V := by
        rw [rest, hU, List.dropWhile_append_of_pos fun a ha => by
          simpa using fun h : a = flipLetter x => hUx (h ▸ ha)]
        simp
      refine ⟨gap σ P none ++ U.flatMap fun v => gap σ P (some (flipLetter v)), ?_⟩
      rw [compress, remainder, remainder, subCorner_of_mem hn hxσ hx, hrest,
        show rest σ P (subCorner σ P none) = word (sub σ P) from rfl, hU]
      simp [List.flatMap_append]
    · exact ⟨A ++ [x], by rw [hA, remainder_step_free hn h hx]; simp⟩

include hn hP in
/-- A free end is followed by its remainder. -/
theorem exists_compress_eq_append_cons {x : α × Bool} (hx : x ∈ σ) (hxP : x.1 ∉ P) :
    ∃ A, compress σ P = A ++ x :: remainder σ P (some x) := by
  obtain ⟨C, D, e⟩ := List.append_of_mem hx
  obtain ⟨A, hA⟩ := exists_compress_eq_append hn hP e
  have h : nextEnd σ C.getLast? = some x := by
    rw [e, nextEnd_getLast (e ▸ hn)]
    rfl
  exact ⟨A, by rw [hA, remainder_step_free hn h hxP]⟩

theorem mem_gap {k : Option (α × Bool)} {x : α × Bool} (h : x ∈ gap σ P k) :
    x ∈ σ ∧ x.1 ∉ P := by
  refine ⟨?_, by simpa using List.mem_takeWhile_imp h⟩
  rw [← before_append_after σ k]
  exact List.mem_append_right _ ((List.takeWhile_subset _) h)

theorem subCorner_of_mem_gap (hn : σ.Nodup) {k : Option (α × Bool)} {x : α × Bool}
    (h : x ∈ gap σ P k) : subCorner σ P (some x) = subCorner σ P k := by
  induction e : gap σ P k generalizing k with
  | nil => simp [e] at h
  | cons v r ih =>
    have hv : nextEnd σ k = some v := by
      rw [nextEnd_eq_head_after, List.head?_eq_some_iff]
      obtain ⟨D, hD⟩ : gap σ P k <+: after σ k := List.takeWhile_prefix _
      exact ⟨r ++ D, by rw [← hD, e]; rfl⟩
    have hvP : v.1 ∉ P := (mem_gap (e ▸ List.mem_cons_self : v ∈ gap σ P k)).2
    have he := gap_step (P := P) hn hv
    rw [if_neg hvP, e, List.cons.injEq] at he
    have hstep : subCorner σ P (some v) = subCorner σ P k := by
      rw [subCorner_step hn hv, if_neg hvP]
    rw [e, List.mem_cons] at h
    rcases h with rfl | h
    · exact hstep
    · rw [ih (k := some v) (by rwa [← he.2]) he.2.symm, hstep]

include hn hP in
theorem compress_perm : (compress σ P).Perm (free σ P) := by
  refine (List.perm_ext_iff_of_nodup ?_ (hn.filter _)).2 fun x => ⟨fun h => ?_, fun h => ?_⟩
  · have e : compress σ P = (none :: (word (sub σ P)).map fun v => some (flipLetter v)).flatMap
        (gap σ P) := by
      rw [compress, remainder, List.flatMap_cons, List.flatMap_map]
      rfl
    rw [e, List.nodup_flatMap]
    refine ⟨fun k _ => ?_, ?_⟩
    · refine List.Nodup.sublist (List.takeWhile_sublist _) ?_
      have := before_append_after σ k ▸ hn
      exact (List.nodup_append.1 this).2.1
    · have hs : ∀ k ∈ none :: (word (sub σ P)).map fun v => some (flipLetter v),
          subCorner σ P k = k := by
        intro k hk
        rcases List.mem_cons.1 hk with rfl | hk
        · rfl
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hk
          have := mem_sub.1 (hP.flip_mem v (hP.perm.mem_iff.1 hv))
          exact subCorner_of_mem hn this.1 this.2
      have hnd : (none :: (word (sub σ P)).map fun v => some (flipLetter v)).Nodup :=
        List.nodup_cons.2 ⟨by simp, (hP.perm.nodup_iff.2 hP.nodup).map
          ((Option.some_injective _).comp flipLetter_injective)⟩
      refine hnd.imp_of_mem fun {k k'} hk hk' hne x hx hx' => hne ?_
      rw [← hs k hk, ← hs k' hk', ← subCorner_of_mem_gap hn hx, ← subCorner_of_mem_gap hn hx']
  · refine (mem_free (σ := σ) (P := P)).2 ?_
    simp only [compress, remainder, List.mem_append, List.mem_flatMap] at h
    rcases h with h | ⟨v, -, h⟩ <;> exact mem_gap h
  · replace h := (mem_free (σ := σ) (P := P)).1 h
    obtain ⟨A, hA⟩ := exists_compress_eq_append_cons hn hP h.1 h.2
    simp [hA]

/-- **The compression has one face, and its word is the word without the chosen chords.** -/
theorem IsFace.compress (h : IsFace σ w) (hP : IsFace (sub σ P) (word (sub σ P))) :
    IsFace (compress σ P) (free w P) := by
  have hn := h.nodup
  have hL := compress_perm hn hP
  have hLn : (ChordPattern.compress σ P).Nodup := hL.nodup_iff.2 (hn.filter _)
  refine ⟨hLn, fun l hl => ?_, (h.perm.filter _).trans hL.symm, ?_⟩
  · obtain ⟨hlσ, hlP⟩ := mem_free.1 (hL.mem_iff.1 hl)
    exact hL.mem_iff.2 (mem_free.2 ⟨h.flip_mem l hlσ, hlP⟩)
  obtain ⟨k, hp, hk⟩ := h.path
  suffices key : ∀ (u : List (α × Bool)) (j : Option (α × Bool)), IsPath σ j u k →
      ∀ m, nextEnd (ChordPattern.compress σ P) m = (remainder σ P j).head? →
        ∃ m', IsPath (ChordPattern.compress σ P) m (free u P) m' ∧
          nextEnd (ChordPattern.compress σ P) m' = none from key w none hp none rfl
  intro u
  induction u with
  | nil =>
    intro j hj m hm
    cases (show j = k from hj)
    exact ⟨m, rfl, by simpa [remainder_eq_nil hP hn hk] using hm⟩
  | cons v u ih =>
    intro j ⟨hv, hu⟩ m hm
    by_cases hvP : v.1 ∈ P
    · rw [show free (v :: u) P = free u P by simp [free, hvP]]
      exact ih _ hu m (by rw [hm, remainder_step_mem hP hn hv hvP])
    · rw [show free (v :: u) P = v :: free u P by simp [free, hvP]]
      have hvm : nextEnd (ChordPattern.compress σ P) (some (flipLetter v)) =
          (remainder σ P (some (flipLetter v))).head? := by
        obtain ⟨A, hA⟩ := exists_compress_eq_append_cons hn hP
          (h.flip_mem v (mem_of_nextEnd hv)) (show (flipLetter v).1 ∉ P from hvP)
        rw [hA, nextEnd_append (nodup_split (hA ▸ hLn)).1]
      obtain ⟨m', hm', hm''⟩ := ih _ hu _ hvm
      exact ⟨m', ⟨by simp [hm, remainder_step_free hn hv hvP], hm'⟩, hm''⟩

end FreeGroup.ChordPattern
