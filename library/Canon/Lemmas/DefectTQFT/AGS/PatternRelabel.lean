/-
Relabelling of chord patterns, and the list of the patterns with a given number of chords.
-/
import Canon.Lemmas.DefectTQFT.AGS.HandleTuples
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Relabelling of chord patterns

An injective choice of an end for every chord of one alphabet carries the walk, the word, the
compression and its elements over. Up to relabelling there are finitely many patterns with a
given number of chords, and these can be listed.

## Main definitions

* `FreeGroup.ChordPattern.relabel`: the map of ends given by ends of the chords.
* `FreeGroup.ChordPattern.patterns`: the patterns with a given number of chords.

## Main results

* `FreeGroup.ChordPattern.exists_relabel`: every pattern is a relabelling of a listed one.
* `FreeGroup.ChordPattern.compress_map`, `letterValue_compressMarking_map`: naturality.
-/

namespace FreeGroup.ChordPattern

variable {α β : Type*}

/-- The map of ends given by an end of every chord. -/
def relabel (a : β → α × Bool) (l : β × Bool) : α × Bool :=
  if l.2 then a l.1 else flipLetter (a l.1)

theorem relabel_flipLetter (a : β → α × Bool) (l : β × Bool) :
    relabel a (flipLetter l) = flipLetter (relabel a l) := by
  rcases l with ⟨x, _ | _⟩ <;> simp [relabel, flipLetter]

theorem fst_relabel (a : β → α × Bool) (l : β × Bool) : (relabel a l).1 = (a l.1).1 := by
  rcases l with ⟨x, _ | _⟩ <;> rfl

theorem idxOf_map_of_injective [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {r : β → α}
    (hr : Function.Injective r) (l : β) (σ : List β) : (σ.map r).idxOf (r l) = σ.idxOf l := by
  induction σ with
  | nil => rfl
  | cons x σ ih =>
    by_cases h : x = l
    · simp [h]
    · have h₁ : (x == l) = false := beq_false_of_ne h
      have h₂ : (r x == r l) = false := beq_false_of_ne (hr.ne h)
      simp [List.idxOf_cons, h₁, h₂, ih]

theorem insertIdx_length_append (A B : List α) (x : α) :
    (A ++ B).insertIdx A.length x = A ++ x :: B := by
  induction A with
  | nil => simp
  | cons a A ih => simp [ih]

variable {a : β → α × Bool} (ha : Function.Injective fun i => (a i).1)
include ha

theorem relabel_injective : Function.Injective (relabel a) := by
  rintro ⟨x, b⟩ ⟨y, c⟩ h
  obtain rfl : x = y := ha (by simpa [fst_relabel] using congrArg Prod.fst h)
  cases b <;> cases c <;>
    simp [relabel, ne_flipLetter] at h ⊢

variable [DecidableEq α] [DecidableEq β] {σ : List (β × Bool)} {P : List β}

theorem nextEnd_map (k : Option (β × Bool)) :
    nextEnd (σ.map (relabel a)) (k.map (relabel a)) = (nextEnd σ k).map (relabel a) := by
  cases k with
  | none => simp [nextEnd]
  | some l => simp [nextEnd, idxOf_map_of_injective (relabel_injective ha)]

theorem readFrom_map (n : ℕ) (k : Option (β × Bool)) :
    readFrom (σ.map (relabel a)) n (k.map (relabel a)) = (readFrom σ n k).map (relabel a) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [readFrom, readFrom, nextEnd_map ha]
    cases nextEnd σ k with
    | none => rfl
    | some v => simp [← ih, relabel_flipLetter]

theorem word_map : word (σ.map (relabel a)) = (word σ).map (relabel a) := by
  rw [word, word, List.length_map]
  exact readFrom_map ha _ none

theorem IsPath.map {u : List (β × Bool)} {k k' : Option (β × Bool)} (h : IsPath σ k u k') :
    IsPath (σ.map (relabel a)) (k.map (relabel a)) (u.map (relabel a)) (k'.map (relabel a)) := by
  induction u generalizing k with
  | nil => exact congrArg _ h
  | cons v u ih =>
    refine ⟨by rw [nextEnd_map ha, h.1]; rfl, ?_⟩
    rw [← relabel_flipLetter]
    exact ih h.2

theorem IsFace.map {w : List (β × Bool)} (h : IsFace σ w) :
    IsFace (σ.map (relabel a)) (w.map (relabel a)) := by
  refine ⟨h.nodup.map (relabel_injective ha), fun l hl => ?_, h.perm.map _, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
    rw [← relabel_flipLetter]
    exact List.mem_map.2 ⟨_, h.flip_mem x hx, rfl⟩
  · obtain ⟨k, hp, hk⟩ := h.path
    exact ⟨_, hp.map ha, by rw [nextEnd_map ha, hk]; rfl⟩

theorem sub_map : sub (σ.map (relabel a)) (P.map fun i => (a i).1) = (sub σ P).map (relabel a) := by
  rw [sub, sub, List.filter_map]
  refine congrArg _ (List.filter_congr fun l _ => ?_)
  simp [fst_relabel, ha.eq_iff]

theorem crosses_map {p q : β × Bool} :
    Crosses (σ.map (relabel a)) (relabel a p) (relabel a q) ↔ Crosses σ p q := by
  rw [Crosses, Crosses,
    show [(relabel a p).1, (relabel a q).1] = [p.1, q.1].map (fun i => (a i).1) by
      simp [fst_relabel],
    sub_map ha]
  simp only [← relabel_flipLetter]
  exact ⟨fun h => (relabel_injective ha).list_map (by simpa using h), fun h => by simp [h]⟩

theorem subCorner_map (k : Option (β × Bool)) :
    subCorner (σ.map (relabel a)) (P.map fun i => (a i).1) (k.map (relabel a)) =
      (subCorner σ P k).map (relabel a) := by
  have : before (σ.map (relabel a)) (k.map (relabel a)) = (before σ k).map (relabel a) := by
    cases k <;> simp [before, idxOf_map_of_injective (relabel_injective ha), List.map_take]
  rw [subCorner, subCorner, this, sub_map ha, List.getLast?_map]

theorem rest_map (k : Option (β × Bool)) :
    rest (σ.map (relabel a)) (P.map fun i => (a i).1) (k.map (relabel a)) =
      (rest σ P k).map (relabel a) := by
  cases k with
  | none => simp [rest, sub_map ha, word_map ha]
  | some p =>
    simp only [Option.map_some, rest, sub_map ha, word_map ha, List.dropWhile_map, ← List.map_tail]
    refine congrArg _ (congrArg _ (congrArg (List.dropWhile · _) (funext fun x => ?_)))
    simp [← relabel_flipLetter, (relabel_injective ha).eq_iff]

theorem gap_map (k : Option (β × Bool)) :
    gap (σ.map (relabel a)) (P.map fun i => (a i).1) (k.map (relabel a)) =
      (gap σ P k).map (relabel a) := by
  have : after (σ.map (relabel a)) (k.map (relabel a)) = (after σ k).map (relabel a) := by
    cases k <;> simp [after, idxOf_map_of_injective (relabel_injective ha), List.map_drop]
  rw [gap, gap, this, List.takeWhile_map]
  refine congrArg _ (congrArg (List.takeWhile · _)
    (funext fun l => decide_eq_decide.2 (not_congr ?_)))
  simp [fst_relabel, ha.eq_iff]

/-- The compression of a relabelled pattern. -/
theorem compress_map :
    compress (σ.map (relabel a)) (P.map fun i => (a i).1) = (compress σ P).map (relabel a) := by
  rw [compress, compress, remainder, remainder,
    show (none : Option (α × Bool)) = (none : Option (β × Bool)).map (relabel a) from rfl,
    gap_map ha, subCorner_map ha, rest_map ha, List.map_append, List.map_flatMap, List.flatMap_map]
  simp only [← relabel_flipLetter, ← Option.map_some, gap_map ha]

variable {G : Type*} [Group G] (f : α → G)

omit ha [DecidableEq α] [DecidableEq β] in
theorem letterValue_relabel (l : β × Bool) :
    letterValue f (relabel a l) = letterValue (fun i => letterValue f (a i)) l := by
  rcases l with ⟨x, _ | _⟩
  · exact letterValue_flipLetter f (a x)
  · rfl

omit ha [DecidableEq α] [DecidableEq β] in
theorem wordValue_relabel (w : List (β × Bool)) :
    wordValue f (w.map (relabel a)) = wordValue (fun i => letterValue f (a i)) w := by
  induction w with
  | nil => rfl
  | cons l w ih => simp [ih, letterValue_relabel]

/-- The elements of the compression of a relabelled pattern. -/
theorem letterValue_compressMarking_map {l : β × Bool} (hl : l.1 ∉ P) :
    letterValue (compressMarking (σ.map (relabel a)) (P.map fun i => (a i).1) f) (relabel a l) =
      letterValue (compressMarking σ P fun i => letterValue f (a i)) l := by
  have hl' : (relabel a l).1 ∉ P.map fun i => (a i).1 := by
    simpa [fst_relabel, ha.eq_iff] using hl
  rw [letterValue_compressMarking _ _ hl', letterValue_compressMarking _ _ hl,
    ← relabel_flipLetter, ← Option.map_some, ← Option.map_some, subCorner_map ha, subCorner_map ha,
    potential, potential, rest_map ha, rest_map ha]
  simp only [letterValue_relabel, wordValue_relabel, potential]

omit ha

/-- The patterns with `m` chords, numbered in the order of their first ends. -/
def patterns : (m : ℕ) → List (List (Fin m × Bool))
  | 0 => [[]]
  | m + 1 => (patterns m).flatMap fun τ =>
      (List.range (τ.length + 1)).map fun j =>
        (0, true) :: (τ.map fun l => (l.1.succ, l.2)).insertIdx j (0, false)

omit [DecidableEq α] [DecidableEq β] in
/-- **Every pattern is a relabelling of a listed one.** -/
theorem exists_relabel : ∀ {m : ℕ} {σ : List (α × Bool)}, σ.Nodup →
    (∀ l ∈ σ, flipLetter l ∈ σ) → σ.length = 2 * m →
    ∃ τ ∈ patterns m, ∃ a : Fin m → α × Bool,
      Function.Injective (fun i => (a i).1) ∧ (∀ i, a i ∈ σ) ∧ σ = τ.map (relabel a)
  | 0, σ, _, _, hlen => ⟨[], by simp [patterns], Fin.elim0, fun i => i.elim0, fun i => i.elim0,
      List.length_eq_zero_iff.1 hlen⟩
  | m + 1, [], _, _, hlen => by simp at hlen
  | m + 1, t :: U, hn, hf, hlen => by
    rw [List.nodup_cons] at hn
    have ht : flipLetter t ∈ U :=
      (List.mem_cons.1 (hf t List.mem_cons_self)).resolve_left (flipLetter_ne t)
    obtain ⟨U₁, U₂, rfl⟩ := List.append_of_mem ht
    obtain ⟨hU₁, hU₂⟩ := nodup_split hn.2
    have hne : ∀ l ∈ U₁ ++ U₂, l.1 ≠ t.1 := by
      intro l hl e
      have hl' : l ∈ U₁ ++ flipLetter t :: U₂ := by
        simp only [List.mem_append, List.mem_cons] at hl ⊢
        tauto
      rcases fst_eq_fst_iff.1 e with rfl | rfl
      · exact hn.1 hl'
      · exact (List.mem_append.1 hl).elim hU₁ hU₂
    obtain ⟨τ, hτ, a, hinj, haU, e⟩ := exists_relabel (σ := U₁ ++ U₂) (m := m)
      (hn.2.sublist (List.Sublist.append_left (List.sublist_cons_self _ _) _)) (fun l hl => by
        have := hf l (by simp only [List.mem_append, List.mem_cons] at hl ⊢; tauto)
        have h₁ : flipLetter l ≠ t := fun e => hne l hl (e ▸ rfl)
        have h₂ : flipLetter l ≠ flipLetter t := fun e => hne l hl (flipLetter_injective e ▸ rfl)
        simpa [h₁, h₂] using this) (by simp at hlen ⊢; omega)
    obtain ⟨τ₁, τ₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 e.symm
    have hs : ∀ l : Fin m × Bool,
        relabel (Fin.cons t a : Fin (m + 1) → α × Bool) (l.1.succ, l.2) = relabel a l := fun l => by
      simp [relabel]
    refine ⟨(0, true) :: ((τ₁.map fun l => (l.1.succ, l.2)) ++ (0, false) ::
      τ₂.map fun l => (l.1.succ, l.2)), ?_, Fin.cons t a, ?_, ?_, ?_⟩
    · refine List.mem_flatMap.2 ⟨_, hτ, List.mem_map.2 ⟨τ₁.length, by simp, ?_⟩⟩
      rw [List.map_append,
        show τ₁.length = (τ₁.map fun l => (l.1.succ, l.2)).length by simp,
        insertIdx_length_append]
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => rfl
        | succ j => simp at hij; exact absurd hij.symm (hne _ (haU j))
      | succ i =>
        induction j using Fin.cases with
        | zero => simp at hij; exact absurd hij (hne _ (haU i))
        | succ j => simp at hij; exact congrArg Fin.succ (hinj hij)
    · intro i
      induction i using Fin.cases with
      | zero => simp
      | succ i =>
        rw [Fin.cons_succ]
        have := haU i
        simp only [List.mem_append, List.mem_cons] at this ⊢
        tauto
    · simp [relabel, List.map_map, Function.comp_def]
      rfl

end FreeGroup.ChordPattern
