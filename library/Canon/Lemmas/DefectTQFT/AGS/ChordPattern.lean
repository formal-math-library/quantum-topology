/-
Chord patterns with one face and the slide of an end over its neighbour.
-/
import Canon.Lemmas.GroupTheory.FreeGroup.Letter
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic

/-!
# Chord patterns with one face

The ends of the chords of a rose, the letters, are listed in their order from the cilium. The
corners are the spaces before, between and after the ends: `none` is the first, `some l` the one
after the end `l`. From a corner one reads the next end and goes on at the corner after its
inverse. The pattern has one face when this walk reads every end before it leaves at the last
corner; the letters read form its word.

An end that stands before a neighbour can slide along the chord of the neighbour to the other
side. With the element of the moved chord corrected by that of the neighbour the word keeps its
value.

## Main definitions

* `FreeGroup.ChordPattern.nextEnd`, `IsPath`, `IsFace`: the walk.
* `FreeGroup.ChordPattern.letterValue`, `wordValue`: values in a group.
* `FreeGroup.ChordPattern.slide`, `slideMarking`: the slide.

## Main results

* `FreeGroup.ChordPattern.IsFace.slide`: a slide keeps one face and the value of the word.
* `FreeGroup.ChordPattern.IsFace.mirror`: the pattern in the opposite order has the reversed word.
-/

namespace FreeGroup.ChordPattern

variable {α : Type*}

/-- The value of a letter. -/
def letterValue {G : Type*} [Group G] (f : α → G) (l : α × Bool) : G :=
  if l.2 then f l.1 else (f l.1)⁻¹

/-- The value of a word. -/
def wordValue {G : Type*} [Group G] (f : α → G) (w : List (α × Bool)) : G :=
  (w.map (letterValue f)).prod

section Value

variable {G : Type*} [Group G] {f f' : α → G}

@[simp] theorem letterValue_flipLetter (f : α → G) (l : α × Bool) :
    letterValue f (flipLetter l) = (letterValue f l)⁻¹ := by
  rcases l with ⟨x, _ | _⟩ <;> simp [letterValue, flipLetter]

@[simp] theorem wordValue_nil (f : α → G) : wordValue f [] = 1 :=
  rfl

@[simp] theorem wordValue_cons (f : α → G) (l : α × Bool) (w : List (α × Bool)) :
    wordValue f (l :: w) = letterValue f l * wordValue f w := by
  simp [wordValue]

@[simp] theorem wordValue_append (f : α → G) (u w : List (α × Bool)) :
    wordValue f (u ++ w) = wordValue f u * wordValue f w := by
  simp [wordValue]

theorem letterValue_congr {l : α × Bool} (h : f l.1 = f' l.1) :
    letterValue f l = letterValue f' l := by
  rw [letterValue, letterValue, h]

theorem wordValue_congr {w : List (α × Bool)} (h : ∀ l ∈ w, f l.1 = f' l.1) :
    wordValue f w = wordValue f' w :=
  congrArg List.prod (List.map_congr_left fun l hl => letterValue_congr (h l hl))

variable [DecidableEq α]

/-- The marking with the value `v` at the letter `l`. -/
def setValue (f : α → G) (l : α × Bool) (v : G) : α → G :=
  Function.update f l.1 (if l.2 then v else v⁻¹)

@[simp] theorem letterValue_setValue_self (f : α → G) (l : α × Bool) (v : G) :
    letterValue (setValue f l v) l = v := by
  rcases l with ⟨x, _ | _⟩ <;> simp [letterValue, setValue]

theorem setValue_of_ne {l : α × Bool} (v : G) {x : α} (h : x ≠ l.1) : setValue f l v x = f x :=
  Function.update_of_ne h _ _

theorem letterValue_setValue_of_ne {l m : α × Bool} (v : G) (h : m.1 ≠ l.1) :
    letterValue (setValue f l v) m = letterValue f m :=
  letterValue_congr (setValue_of_ne v h)

end Value

variable [DecidableEq α]

/-- The end after a corner. -/
def nextEnd (σ : List (α × Bool)) : Option (α × Bool) → Option (α × Bool)
  | none => σ.head?
  | some l => σ[σ.idxOf l + 1]?

/-- The walk from a corner reads a word and arrives at a corner. -/
def IsPath (σ : List (α × Bool)) :
    Option (α × Bool) → List (α × Bool) → Option (α × Bool) → Prop
  | k, [], k' => k = k'
  | k, v :: w, k' => nextEnd σ k = some v ∧ IsPath σ (some (flipLetter v)) w k'

/-- The pattern `σ` has one face, with the word `w`. -/
structure IsFace (σ w : List (α × Bool)) : Prop where
  /-- Every end occurs once. -/
  nodup : σ.Nodup
  /-- Both ends of every chord occur. -/
  flip_mem : ∀ l ∈ σ, flipLetter l ∈ σ
  /-- All ends are read. -/
  perm : w.Perm σ
  /-- The walk reads the word and leaves. -/
  path : ∃ k, IsPath σ none w k ∧ nextEnd σ k = none

variable {σ w : List (α × Bool)}

theorem IsPath.append {u v : List (α × Bool)} {k m k' : Option (α × Bool)}
    (hu : IsPath σ k u m) (hv : IsPath σ m v k') : IsPath σ k (u ++ v) k' := by
  induction u generalizing k with
  | nil => cases (show k = m from hu); exact hv
  | cons a u ih => exact ⟨hu.1, ih hu.2⟩

theorem isPath_append_iff {u v : List (α × Bool)} {k k' : Option (α × Bool)} :
    IsPath σ k (u ++ v) k' ↔ ∃ m, IsPath σ k u m ∧ IsPath σ m v k' := by
  refine ⟨fun h => ?_, fun ⟨m, hu, hv⟩ => hu.append hv⟩
  induction u generalizing k with
  | nil => exact ⟨k, rfl, h⟩
  | cons a u ih =>
    obtain ⟨m, hu, hv⟩ := ih h.2
    exact ⟨m, ⟨h.1, hu⟩, hv⟩

theorem IsPath.unique {u v : List (α × Bool)} {k m k' : Option (α × Bool)}
    (hu : IsPath σ k u m) (hm : nextEnd σ m = none) (hv : IsPath σ k v k')
    (hk' : nextEnd σ k' = none) : u = v ∧ m = k' := by
  induction u generalizing k v with
  | nil =>
    cases (show k = m from hu)
    rcases v with _ | ⟨b, v⟩
    · exact ⟨rfl, hv⟩
    · exact absurd (hm ▸ hv.1) (by simp)
  | cons a u ih =>
    rcases v with _ | ⟨b, v⟩
    · cases (show k = k' from hv)
      exact absurd (hk' ▸ hu.1) (by simp)
    · obtain rfl : a = b := Option.some.inj (hu.1.symm.trans hv.1)
      obtain ⟨rfl, rfl⟩ := ih hu.2 hv.2
      exact ⟨rfl, rfl⟩

/-- The word of a pattern is unique. -/
theorem IsFace.word_unique {w' : List (α × Bool)} (h : IsFace σ w) (h' : IsFace σ w') : w = w' := by
  obtain ⟨k, hk, hn⟩ := h.path
  obtain ⟨k', hk', hn'⟩ := h'.path
  exact (hk.unique hn hk' hn').1

omit [DecidableEq α] in
theorem nodup_split {A B : List (α × Bool)} {l : α × Bool} (h : (A ++ l :: B).Nodup) :
    l ∉ A ∧ l ∉ B := by
  rw [List.nodup_append] at h
  exact ⟨fun hA => h.2.2 l hA l List.mem_cons_self rfl, (List.nodup_cons.1 h.2.1).1⟩

theorem nextEnd_append {A B : List (α × Bool)} {l : α × Bool} (h : l ∉ A) :
    nextEnd (A ++ l :: B) (some l) = B.head? := by
  simp only [nextEnd, List.idxOf_append_of_notMem h, List.idxOf_cons_self, Nat.add_zero]
  rw [List.getElem?_append_right (by omega)]
  simp [List.head?_eq_getElem?]

theorem nextEnd_of_not_mem {l : α × Bool} (h : l ∉ σ) : nextEnd σ (some l) = none := by
  simp [nextEnd, List.idxOf_of_notMem h]

theorem nextEnd_eq_some_iff (hn : σ.Nodup) {l x : α × Bool} :
    nextEnd σ (some l) = some x ↔ ∃ A B, σ = A ++ l :: x :: B := by
  constructor
  · intro h
    by_cases hl : l ∈ σ
    · obtain ⟨A, B, rfl⟩ := List.append_of_mem hl
      rw [nextEnd_append (nodup_split hn).1, List.head?_eq_some_iff] at h
      obtain ⟨B', rfl⟩ := h
      exact ⟨A, B', rfl⟩
    · simp [nextEnd_of_not_mem hl] at h
  · rintro ⟨A, B, rfl⟩
    rw [nextEnd_append (nodup_split hn).1]
    rfl

theorem nextEnd_none_eq_some_iff {x : α × Bool} :
    nextEnd σ none = some x ↔ ∃ B, σ = x :: B := by
  simp [nextEnd, List.head?_eq_some_iff]

theorem mem_of_nextEnd {k : Option (α × Bool)} {x : α × Bool} (h : nextEnd σ k = some x) :
    x ∈ σ := by
  cases k with
  | none => exact List.mem_of_mem_head? h
  | some l => exact List.mem_of_getElem? h

/-- Different corners read different ends. -/
theorem nextEnd_injective (hn : σ.Nodup) {k k' : Option (α × Bool)} {x : α × Bool}
    (h : nextEnd σ k = some x) (h' : nextEnd σ k' = some x) : k = k' := by
  have key : ∀ {l : α × Bool}, nextEnd σ (some l) = some x →
      ∃ A B, σ = A ++ x :: B ∧ A.getLast? = some l := fun {l} hl => by
    obtain ⟨A, B, rfl⟩ := (nextEnd_eq_some_iff hn).1 hl
    exact ⟨A ++ [l], B, by simp, by simp⟩
  have key₀ : nextEnd σ none = some x → ∃ A B, σ = A ++ x :: B ∧ A.getLast? = none :=
    fun hl => by
      obtain ⟨B, rfl⟩ := nextEnd_none_eq_some_iff.1 hl
      exact ⟨[], B, rfl, rfl⟩
  have uniq : ∀ {A B A' B' : List (α × Bool)}, σ = A ++ x :: B → σ = A' ++ x :: B' → A = A' := by
    intro A B A' B' e e'
    subst e
    have h₁ := (nodup_split hn).1
    have h₂ := (nodup_split (e' ▸ hn)).1
    have i := congrArg (List.idxOf x) e'
    rw [List.idxOf_append_of_notMem h₁, List.idxOf_append_of_notMem h₂,
      List.idxOf_cons_self] at i
    exact List.append_inj_left e' (by simpa using i)
  obtain ⟨A, B, e, hA⟩ : ∃ A B, σ = A ++ x :: B ∧ A.getLast? = k := by
    cases k with
    | none => exact key₀ h
    | some l => exact key h
  obtain ⟨A', B', e', hA'⟩ : ∃ A B, σ = A ++ x :: B ∧ A.getLast? = k' := by
    cases k' with
    | none => exact key₀ h'
    | some l => exact key h'
  rw [← hA, ← hA', uniq e e']

/-- The pattern after the end `l` has slid along the chord of `s`, which follows it. -/
def slide (σ : List (α × Bool)) (l s : α × Bool) : List (α × Bool) :=
  (σ.erase l).flatMap fun x => if x = flipLetter s then [x, l] else [x]

/-- The word after the slide: `s` is read just before `l`. -/
def slideWord (w : List (α × Bool)) (l s : α × Bool) : List (α × Bool) :=
  (w.erase s).flatMap fun x => if x = l then [s, x] else [x]

/-- The elements after the slide of `l` over `s`. -/
def slideMarking {G : Type*} [Group G] (f : α → G) (l s : α × Bool) : α → G :=
  setValue f l ((letterValue f s)⁻¹ * letterValue f l)

omit [DecidableEq α] in
theorem exists_split_of_mem {u : List (α × Bool)} {a : α × Bool} (h : a ∈ u) (hn : u.Nodup) :
    ∃ A B, u = A ++ a :: B ∧ a ∉ A ∧ a ∉ B := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem h
  exact ⟨A, B, rfl, (nodup_split hn).1, (nodup_split hn).2⟩

theorem flatMap_insert_of_not_mem {u : List (α × Bool)} {a : α × Bool}
    {F : α × Bool → List (α × Bool)} (h : a ∉ u) :
    (u.flatMap fun x => if x = a then F x else [x]) = u := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [List.mem_cons, not_or] at h
    simp [Ne.symm h.1, ih h.2]

/-- The slide as a removal and an insertion. -/
theorem slide_eq (hn : σ.Nodup) {l s : α × Bool} {A B : List (α × Bool)}
    (e : σ.erase l = A ++ flipLetter s :: B) : slide σ l s = A ++ flipLetter s :: l :: B := by
  have := nodup_split (e ▸ hn.erase l)
  simp [slide, e, List.flatMap_append, flatMap_insert_of_not_mem this.1,
    flatMap_insert_of_not_mem this.2]

section Slide

variable {l s : α × Bool}

theorem slide_perm (h : IsFace σ w) (hls : nextEnd σ (some l) = some s) (hs : s.1 ≠ l.1) :
    (slide σ l s).Perm σ := by
  have hl : l ∈ σ := by
    by_contra hl
    simp [nextEnd_of_not_mem hl] at hls
  have hs' : flipLetter s ∈ σ.erase l :=
    (List.mem_erase_of_ne (a := flipLetter s) (ne_of_apply_ne Prod.fst hs)).2
      (h.flip_mem s (mem_of_nextEnd hls))
  obtain ⟨A, B, e⟩ := List.append_of_mem hs'
  rw [slide_eq h.nodup e]
  refine List.Perm.trans ?_ (List.perm_cons_erase hl).symm
  rw [e]
  simpa using List.perm_middle (l₁ := A ++ [flipLetter s]) (a := l) (l₂ := B)

/-- The corners after a slide, away from the three that change. -/
theorem nextEnd_slide (h : IsFace σ w) (hls : nextEnd σ (some l) = some s) (hs : s.1 ≠ l.1) :
    (∀ k, k ≠ some (flipLetter s) → k ≠ some l → nextEnd σ k ≠ some l →
      nextEnd (slide σ l s) k = nextEnd σ k) ∧
    nextEnd (slide σ l s) (some (flipLetter s)) = some l ∧
    (nextEnd σ (some (flipLetter s)) ≠ some l →
      nextEnd (slide σ l s) (some l) = nextEnd σ (some (flipLetter s)) ∧
      ∀ k, nextEnd σ k = some l → nextEnd (slide σ l s) k = some s) := by
  obtain ⟨A, B, rfl⟩ := (nextEnd_eq_some_iff h.nodup).1 hls
  have hn := h.nodup
  obtain ⟨hlA, hlB⟩ := nodup_split hn
  have hn' : (slide (A ++ l :: s :: B) l s).Nodup :=
    (slide_perm h hls hs).nodup_iff.2 hn
  have hsl : flipLetter s ≠ l := fun e => hs (congrArg Prod.fst e :)
  have he : (A ++ l :: s :: B).erase l = A ++ s :: B := by
    rw [List.erase_append_right _ hlA, List.erase_cons_head]
  have hmem : flipLetter s ∈ A ++ s :: B := by
    simpa [hsl] using h.flip_mem s (by simp)
  rcases List.mem_append.1 hmem with hA | hB
  · obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hA
    have e : slide ((A₁ ++ flipLetter s :: A₂) ++ l :: s :: B) l s =
        A₁ ++ flipLetter s :: l :: (A₂ ++ s :: B) :=
      slide_eq hn (by rw [he]; simp)
    rw [e] at hn' ⊢
    simp only [List.append_assoc, List.cons_append] at hn ⊢
    refine ⟨fun k hk hkl hkp => ?_, (nextEnd_eq_some_iff hn').2 ⟨_, _, rfl⟩, fun hne => ?_⟩
    · cases k with
      | none => cases A₁ <;> rfl
      | some x =>
        simp only [ne_eq, Option.some.injEq] at hk hkl
        by_cases hxA : x ∈ A₁
        · obtain ⟨P, Q, rfl⟩ := List.append_of_mem hxA
          simp only [List.append_assoc, List.cons_append] at hn hn' ⊢
          rw [nextEnd_append (nodup_split hn').1, nextEnd_append (nodup_split hn).1]
          cases Q <;> rfl
        by_cases hxB : x ∈ s :: B
        · obtain ⟨P, Q, hPQ⟩ := List.append_of_mem hxB
          rw [hPQ] at hn hn' ⊢
          rw [show A₁ ++ flipLetter s :: l :: (A₂ ++ (P ++ x :: Q)) =
              (A₁ ++ flipLetter s :: l :: (A₂ ++ P)) ++ x :: Q by simp,
            show A₁ ++ flipLetter s :: (A₂ ++ l :: (P ++ x :: Q)) =
              (A₁ ++ flipLetter s :: (A₂ ++ l :: P)) ++ x :: Q by simp] at *
          rw [nextEnd_append (nodup_split hn').1, nextEnd_append (nodup_split hn).1]
        by_cases hxA₂ : x ∈ A₂
        · obtain ⟨P, Q, rfl⟩ := List.append_of_mem hxA₂
          cases Q with
          | nil =>
            exact absurd ((nextEnd_eq_some_iff hn).2
              ⟨A₁ ++ flipLetter s :: P, s :: B, by simp⟩) hkp
          | cons q Q =>
            rw [(nextEnd_eq_some_iff hn' (x := q)).2
                ⟨A₁ ++ flipLetter s :: l :: P, Q ++ s :: B, by simp⟩,
              (nextEnd_eq_some_iff hn (x := q)).2
                ⟨A₁ ++ flipLetter s :: P, Q ++ l :: s :: B, by simp⟩]
        rw [nextEnd_of_not_mem, nextEnd_of_not_mem] <;>
          simp only [List.mem_append, List.mem_cons] at * <;> tauto
    · cases A₂ with
      | nil => exact absurd ((nextEnd_eq_some_iff hn).2 ⟨A₁, s :: B, rfl⟩) hne
      | cons q A₂ =>
        refine ⟨?_, fun k hk => ?_⟩
        · rw [(nextEnd_eq_some_iff hn' (x := q)).2 ⟨A₁ ++ [flipLetter s], A₂ ++ s :: B, by simp⟩,
            (nextEnd_eq_some_iff hn (x := q)).2 ⟨A₁, A₂ ++ l :: s :: B, rfl⟩]
        · obtain ⟨A₃, r, hr⟩ := (List.eq_nil_or_concat' (q :: A₂)).resolve_left (by simp)
          have hr' : ∀ C, q :: (A₂ ++ C) = A₃ ++ r :: C := fun C => by
            rw [← List.cons_append, hr]
            simp
          rw [nextEnd_injective hn hk ((nextEnd_eq_some_iff hn (l := r)).2
            ⟨A₁ ++ flipLetter s :: A₃, s :: B, by simp [hr']⟩)]
          exact (nextEnd_eq_some_iff hn').2
            ⟨A₁ ++ flipLetter s :: l :: A₃, B, by simp [hr']⟩
  · obtain ⟨B₁, B₂, rfl⟩ : ∃ B₁ B₂, B = B₁ ++ flipLetter s :: B₂ :=
      List.append_of_mem ((List.mem_cons.1 hB).resolve_left (flipLetter_ne s))
    have e : slide (A ++ l :: s :: (B₁ ++ flipLetter s :: B₂)) l s =
        (A ++ s :: B₁) ++ flipLetter s :: l :: B₂ :=
      slide_eq hn (by rw [he]; simp)
    rw [e] at hn' ⊢
    simp only [List.append_assoc, List.cons_append] at hn' ⊢
    refine ⟨fun k hk hkl hkp => ?_,
      (nextEnd_eq_some_iff hn').2 ⟨A ++ s :: B₁, B₂, by simp⟩, fun _ => ⟨?_, fun k hk => ?_⟩⟩
    · cases k with
      | none =>
        cases A with
        | nil => exact absurd rfl hkp
        | cons a A => rfl
      | some x =>
        simp only [ne_eq, Option.some.injEq] at hk hkl
        by_cases hxA : x ∈ A
        · obtain ⟨P, Q, rfl⟩ := List.append_of_mem hxA
          cases Q with
          | nil => exact absurd ((nextEnd_eq_some_iff hn).2
              ⟨P, s :: (B₁ ++ flipLetter s :: B₂), by simp⟩) hkp
          | cons q Q =>
            rw [(nextEnd_eq_some_iff hn' (x := q)).2
                ⟨P, Q ++ s :: (B₁ ++ flipLetter s :: l :: B₂), by simp⟩,
              (nextEnd_eq_some_iff hn (x := q)).2
                ⟨P, Q ++ l :: s :: (B₁ ++ flipLetter s :: B₂), by simp⟩]
        by_cases hxB : x ∈ s :: B₁
        · obtain ⟨P, Q, hPQ⟩ := List.append_of_mem hxB
          rw [show A ++ s :: (B₁ ++ flipLetter s :: l :: B₂) =
              (A ++ P) ++ x :: (Q ++ flipLetter s :: l :: B₂) by
                rw [← List.cons_append, hPQ]; simp] at hn' ⊢
          rw [show A ++ l :: s :: (B₁ ++ flipLetter s :: B₂) =
              (A ++ l :: P) ++ x :: (Q ++ flipLetter s :: B₂) by
                rw [← List.cons_append, hPQ]; simp] at hn ⊢
          rw [nextEnd_append (nodup_split hn').1, nextEnd_append (nodup_split hn).1]
          cases Q <;> rfl
        by_cases hxB₂ : x ∈ B₂
        · obtain ⟨P, Q, rfl⟩ := List.append_of_mem hxB₂
          rw [show A ++ s :: (B₁ ++ flipLetter s :: l :: (P ++ x :: Q)) =
              (A ++ s :: (B₁ ++ flipLetter s :: l :: P)) ++ x :: Q by simp] at hn' ⊢
          rw [show A ++ l :: s :: (B₁ ++ flipLetter s :: (P ++ x :: Q)) =
              (A ++ l :: s :: (B₁ ++ flipLetter s :: P)) ++ x :: Q by simp] at hn ⊢
          rw [nextEnd_append (nodup_split hn').1, nextEnd_append (nodup_split hn).1]
        rw [nextEnd_of_not_mem, nextEnd_of_not_mem] <;>
          simp only [List.mem_append, List.mem_cons] at * <;> tauto
    · rw [show A ++ s :: (B₁ ++ flipLetter s :: l :: B₂) =
          (A ++ s :: (B₁ ++ [flipLetter s])) ++ l :: B₂ by simp] at hn' ⊢
      rw [show A ++ l :: s :: (B₁ ++ flipLetter s :: B₂) =
          (A ++ l :: s :: B₁) ++ flipLetter s :: B₂ by simp] at hn ⊢
      rw [nextEnd_append (nodup_split hn').1, nextEnd_append (nodup_split hn).1]
    · rcases A.eq_nil_or_concat' with rfl | ⟨A', a, rfl⟩
      · rw [nextEnd_injective hn hk (k' := none) rfl]
        rfl
      · rw [nextEnd_injective hn hk ((nextEnd_eq_some_iff hn (l := a)).2
          ⟨A', s :: (B₁ ++ flipLetter s :: B₂), by simp⟩)]
        exact (nextEnd_eq_some_iff hn').2 ⟨A', B₁ ++ flipLetter s :: l :: B₂, by simp⟩

/-- **A slide keeps one face and the value of the word.** -/
theorem IsFace.slide {G : Type*} [Group G] (h : IsFace σ w) (f : α → G)
    (hls : nextEnd σ (some l) = some s) (hs : s.1 ≠ l.1) :
    IsFace (slide σ l s) (slideWord w l s) ∧
      wordValue (slideMarking f l s) (slideWord w l s) = wordValue f w := by
  have hn := h.nodup
  have hσ := slide_perm h hls hs
  have hn' : (ChordPattern.slide σ l s).Nodup := hσ.nodup_iff.2 hn
  obtain ⟨H₁, H₂, H₃⟩ := nextEnd_slide h hls hs
  have hwn : w.Nodup := h.perm.nodup_iff.2 hn
  have hl : l ∈ σ := by
    by_contra hl
    simp [nextEnd_of_not_mem hl] at hls
  obtain ⟨k, hp, hk⟩ := h.path
  -- `s` is read just after the inverse of `l`
  obtain ⟨P, Q, hPQ, hlP, hlQ⟩ :=
    exists_split_of_mem (h.perm.mem_iff.2 (h.flip_mem l hl)) hwn
  subst hPQ
  obtain ⟨m, hP, hm, hQ⟩ := isPath_append_iff.1 hp
  rw [flipLetter_flipLetter] at hQ
  obtain ⟨Q, rfl⟩ : ∃ Q', Q = s :: Q' := by
    rcases Q with _ | ⟨q, Q⟩
    · cases (show some l = k from hQ)
      simp [hls] at hk
    · exact ⟨Q, by rw [Option.some.inj (hQ.1.symm.trans hls)]⟩
  obtain ⟨-, hQ⟩ := hQ
  -- a path that reads neither `l` nor `s` is kept
  have keep : ∀ (u : List (α × Bool)) (j j' : Option (α × Bool)), IsPath σ j u j' →
      l ∉ u → s ∉ u → flipLetter l ∉ u → j ≠ some (flipLetter s) → j ≠ some l →
      IsPath (ChordPattern.slide σ l s) j u j' := by
    intro u
    induction u with
    | nil => exact fun j j' hu _ _ _ _ _ => hu
    | cons v u ih =>
      intro j j' hu hlu hsu hlu' hj hj'
      simp only [List.mem_cons, not_or] at hlu hsu hlu'
      refine ⟨?_, ih _ _ hu.2 hlu.2 hsu.2 hlu'.2
        (fun e => hsu.1 (flipLetter_injective (Option.some.inj e)).symm)
        fun e => hlu'.1 (by rw [← Option.some.inj e, flipLetter_flipLetter])⟩
      rw [H₁ j hj hj' fun e => hlu.1 (Option.some.inj (hu.1.symm.trans e)).symm]
      exact hu.1
  -- the end of such a path is none of the changed corners
  have end_ne : ∀ (u : List (α × Bool)) (j j' : Option (α × Bool)), IsPath σ j u j' →
      s ∉ u → flipLetter l ∉ u → j ≠ some (flipLetter s) → j ≠ some l →
      j' ≠ some (flipLetter s) ∧ j' ≠ some l := by
    intro u
    induction u with
    | nil =>
      exact fun j j' hu _ _ hj hj' => ⟨(show j = j' from hu) ▸ hj, (show j = j' from hu) ▸ hj'⟩
    | cons v u ih =>
      intro j j' hu hsu hlu' hj hj'
      simp only [List.mem_cons, not_or] at hsu hlu'
      exact ih _ _ hu.2 hsu.2 hlu'.2
        (fun e => hsu.1 (flipLetter_injective (Option.some.inj e)).symm)
        fun e => hlu'.1 (by rw [← Option.some.inj e, flipLetter_flipLetter])
  rw [List.nodup_append, List.nodup_cons, List.nodup_cons] at hwn
  obtain ⟨hnP, ⟨hlsQ, hsQ, hnQ⟩, hdisj⟩ := hwn
  simp only [List.mem_cons, not_or] at hlsQ
  have hsP : s ∉ P := fun e => hdisj s e s (by simp) rfl
  have hfl : flipLetter l ≠ s := fun e => hs (congrArg Prod.fst e :).symm
  have hlw : l ∈ P ++ flipLetter l :: s :: Q := h.perm.mem_iff.2 hl
  simp only [List.mem_append, List.mem_cons, ne_flipLetter, false_or] at hlw
  have hval : ∀ (u : List (α × Bool)), l ∉ u → flipLetter l ∉ u →
      wordValue (slideMarking f l s) u = wordValue f u := by
    intro u h₁ h₂
    refine wordValue_congr fun x hx => setValue_of_ne _ fun e => ?_
    rcases x with ⟨a, b⟩
    rcases l with ⟨c, d⟩
    obtain rfl : a = c := e
    cases b <;> cases d <;> first | exact h₁ hx | exact h₂ hx
  have hvl : letterValue (slideMarking f l s) l = (letterValue f s)⁻¹ * letterValue f l :=
    letterValue_setValue_self _ _ _
  have hvs : letterValue (slideMarking f l s) s = letterValue f s :=
    letterValue_setValue_of_ne _ hs
  rcases hlw with hlw | hlw | hlw
  · -- `l` is read before its inverse
    obtain ⟨P₁, P₂, rfl⟩ := List.append_of_mem hlw
    obtain ⟨hlP₁, hlP₂⟩ := nodup_split hnP
    simp only [List.mem_append, List.mem_cons, not_or] at hlP hsP
    obtain ⟨m₁, hP₁, hml, hP₂⟩ := isPath_append_iff.1 hP
    have hmne := end_ne _ _ _ hP₁ hsP.1 hlP.1 (by simp) (by simp)
    have hne : nextEnd σ (some (flipLetter s)) ≠ some l := fun e =>
      hmne.1 (nextEnd_injective hn hml e)
    have hlQ₂ : l ∉ Q := fun e => hdisj l (by simp) l (by simp [e]) rfl
    have h₂ne := end_ne _ _ _ hP₂ hsP.2.2 hlP.2.2
      (fun e => hs (by rw [← flipLetter_injective (Option.some.inj e)]))
      (fun e => flipLetter_ne l (Option.some.inj e))
    have hw' : slideWord ((P₁ ++ l :: P₂) ++ flipLetter l :: s :: Q) l s =
        P₁ ++ s :: l :: (P₂ ++ flipLetter l :: Q) := by
      rw [slideWord, List.erase_append_right _ (by simpa using hsP),
        List.erase_cons_tail (by simpa using hfl), List.erase_cons_head]
      simp [List.flatMap_append, flatMap_insert_of_not_mem hlP₁, flatMap_insert_of_not_mem hlP₂,
        flatMap_insert_of_not_mem hlQ₂]
    rw [hw']
    refine ⟨⟨hn', fun x hx => hσ.mem_iff.2
      (h.flip_mem x (hσ.mem_iff.1 hx)), ?_, ?_⟩, ?_⟩
    · refine List.Perm.trans ?_ (h.perm.trans hσ.symm)
      rw [List.perm_iff_count]
      intro a
      simp [List.count_append, List.count_cons]
      omega
    · have hP₁' := keep _ _ _ hP₁ hlP₁ hsP.1 hlP.1 (by simp) (by simp)
      have hP₂' := keep _ _ _ hP₂ hlP₂ hsP.2.2 hlP.2.2
        (fun e => hs (by rw [← flipLetter_injective (Option.some.inj e)]))
        (fun e => flipLetter_ne l (Option.some.inj e))
      have hml' : nextEnd (ChordPattern.slide σ l s) m = some (flipLetter l) := by
        rw [H₁ m h₂ne.1 h₂ne.2 fun e => flipLetter_ne l (Option.some.inj (hm.symm.trans e))]
        exact hm
      have hQ' : ∃ k', IsPath (ChordPattern.slide σ l s) (some l) Q k' ∧
          nextEnd (ChordPattern.slide σ l s) k' = none := by
        rcases Q with _ | ⟨q, Q⟩
        · cases (show some (flipLetter s) = k from hQ)
          exact ⟨some l, rfl, ((H₃ hne).1).trans hk⟩
        · simp only [List.mem_cons, not_or] at hlQ₂ hlsQ hsQ
          have hq₁ : some (flipLetter q) ≠ some (flipLetter s) :=
            fun e => hsQ.1 (flipLetter_injective (Option.some.inj e)).symm
          have hq₂ : some (flipLetter q) ≠ some l :=
            fun e => hlsQ.2.1 (by rw [← Option.some.inj e, flipLetter_flipLetter])
          have := end_ne _ _ _ hQ.2 hsQ.2 hlsQ.2.2 hq₁ hq₂
          refine ⟨k, ⟨((H₃ hne).1).trans hQ.1,
            keep _ _ _ hQ.2 hlQ₂.2 hsQ.2 hlsQ.2.2 hq₁ hq₂⟩, ?_⟩
          rw [H₁ k this.1 this.2 (by simp [hk])]
          exact hk
      obtain ⟨k', hQ', hk'⟩ := hQ'
      exact ⟨k', hP₁'.append ⟨(H₃ hne).2 _ hml, H₂, hP₂'.append ⟨hml', by
        rw [flipLetter_flipLetter]; exact hQ'⟩⟩, hk'⟩
    · simp only [wordValue_append, wordValue_cons, letterValue_flipLetter, hvl, hvs,
        hval P₁ hlP₁ hlP.1, hval P₂ hlP₂ hlP.2.2, hval Q hlQ₂ hlsQ.2]
      group
  · exact absurd (congrArg Prod.fst hlw).symm hs
  · -- `l` is read after its inverse
    obtain ⟨Q₁, Q₂, rfl⟩ := List.append_of_mem hlw
    obtain ⟨hlQ₁, hlQ₂⟩ := nodup_split hnQ
    simp only [List.mem_append, List.mem_cons, not_or] at hlsQ hsQ
    have hlP' : l ∉ P := fun e => hdisj l e l (by simp) rfl
    obtain ⟨m₁, hQ₁, hml, hQ₂⟩ := isPath_append_iff.1 hQ
    have hPne := end_ne _ _ _ hP hsP hlP (by simp) (by simp)
    have hP' := keep _ _ _ hP hlP' hsP hlP (by simp) (by simp)
    have hml' : nextEnd (ChordPattern.slide σ l s) m = some (flipLetter l) := by
      rw [H₁ m hPne.1 hPne.2 fun e => flipLetter_ne l (Option.some.inj (hm.symm.trans e))]
      exact hm
    have hQ₂ne := end_ne _ _ _ hQ₂ hsQ.2.2 hlsQ.2.2.2
      (fun e => hs (by rw [← flipLetter_injective (Option.some.inj e)]))
      (fun e => flipLetter_ne l (Option.some.inj e))
    have hQ₂' := keep _ _ _ hQ₂ hlQ₂ hsQ.2.2 hlsQ.2.2.2
      (fun e => hs (by rw [← flipLetter_injective (Option.some.inj e)]))
      (fun e => flipLetter_ne l (Option.some.inj e))
    have hw' : slideWord (P ++ flipLetter l :: s :: (Q₁ ++ l :: Q₂)) l s =
        P ++ flipLetter l :: (Q₁ ++ s :: l :: Q₂) := by
      rw [slideWord, List.erase_append_right _ hsP,
        List.erase_cons_tail (by simpa using hfl), List.erase_cons_head]
      simp [List.flatMap_append, flatMap_insert_of_not_mem hlP', flatMap_insert_of_not_mem hlQ₁,
        flatMap_insert_of_not_mem hlQ₂]
    rw [hw']
    refine ⟨⟨hn', fun x hx => hσ.mem_iff.2
      (h.flip_mem x (hσ.mem_iff.1 hx)), ?_, k, ?_, ?_⟩, ?_⟩
    · refine List.Perm.trans ?_ (h.perm.trans hσ.symm)
      rw [List.perm_iff_count]
      intro a
      simp [List.count_append, List.count_cons]
      omega
    · refine hP'.append ⟨hml', ?_⟩
      rw [flipLetter_flipLetter]
      rcases Q₁ with _ | ⟨q, Q₁⟩
      · cases (show some (flipLetter s) = m₁ from hQ₁)
        -- the slide does not move anything
        have hid : ChordPattern.slide σ l s = σ := by
          obtain ⟨A, B, e⟩ := (nextEnd_eq_some_iff hn).1 hml
          subst e
          have hlA : l ∉ A := fun hA =>
            (nodup_split (A := A ++ [flipLetter s]) (by simpa using hn)).1
            (by simp [hA])
          refine slide_eq hn ?_
          rw [List.erase_append_right _ hlA, List.erase_cons_tail
              (by simpa using (ne_of_apply_ne Prod.fst hs : flipLetter s ≠ l)),
            List.erase_cons_head]
        exact ⟨by rw [hid]; exact hls, H₂, hQ₂'⟩
      · simp only [List.mem_cons, not_or] at hsQ hlsQ hlQ₁
        have hne : nextEnd σ (some (flipLetter s)) ≠ some l := fun e =>
          hlQ₁.1 (Option.some.inj (e.symm.trans hQ₁.1))
        have hq₁ : some (flipLetter q) ≠ some (flipLetter s) :=
          fun e => hsQ.1.1 (flipLetter_injective (Option.some.inj e)).symm
        have hq₂ : some (flipLetter q) ≠ some l :=
          fun e => hlsQ.2.1.1 (by rw [← Option.some.inj e, flipLetter_flipLetter])
        exact ⟨((H₃ hne).1).trans hQ₁.1,
          (keep _ _ _ hQ₁.2 hlQ₁.2 hsQ.1.2 hlsQ.2.1.2 hq₁ hq₂).append
            ⟨(H₃ hne).2 _ hml, H₂, hQ₂'⟩⟩
    · rw [H₁ k hQ₂ne.1 hQ₂ne.2 (by simp [hk])]
      exact hk
    · simp only [wordValue_append, wordValue_cons, letterValue_flipLetter, hvl, hvs,
        hval P hlP' hlP, hval Q₁ hlQ₁ hlsQ.2.1, hval Q₂ hlQ₂ hlsQ.2.2.2]
      group

end Slide

/-- A corner is read backwards in the opposite order. -/
theorem nextEnd_reverse (hn : σ.Nodup) {k x : Option (α × Bool)} (hk : ∀ l ∈ k, l ∈ σ)
    (h : nextEnd σ k = x) : nextEnd σ.reverse x = k := by
  subst h
  cases k with
  | none =>
    rcases σ with _ | ⟨a, σ⟩
    · rfl
    · simp only [nextEnd, List.head?_cons, List.reverse_cons]
      exact nextEnd_append (A := σ.reverse) (B := []) (by simpa using (List.nodup_cons.1 hn).1)
  | some l =>
    obtain ⟨A, B, rfl⟩ := List.append_of_mem (hk l rfl)
    rw [nextEnd_append (nodup_split hn).1]
    have hn' := List.nodup_reverse.2 hn
    rcases B with _ | ⟨b, B⟩
    · simp [nextEnd]
    · refine (nextEnd_eq_some_iff hn').2 ⟨B.reverse, A.reverse, by simp⟩

/-- **The pattern in the opposite order has the reversed word.** -/
theorem IsFace.mirror (h : IsFace σ w) :
    IsFace σ.reverse (w.map flipLetter).reverse := by
  refine ⟨List.nodup_reverse.2 h.nodup, fun l hl => by
    simpa using h.flip_mem l (by simpa using hl), ?_, ?_⟩
  · refine (List.reverse_perm _).trans ((h.perm.map _).trans ?_ |>.trans (List.reverse_perm σ).symm)
    exact (List.perm_ext_iff_of_nodup (h.nodup.map flipLetter_injective) h.nodup).2 fun x =>
      ⟨fun hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact h.flip_mem y hy,
        fun hx => List.mem_map.2 ⟨_, h.flip_mem x hx, flipLetter_flipLetter x⟩⟩
  · obtain ⟨k, hp, hk⟩ := h.path
    have key : ∀ (u : List (α × Bool)) (j j' : Option (α × Bool)), (∀ l ∈ j, l ∈ σ) →
        IsPath σ j u j' → IsPath σ.reverse (nextEnd σ j') (u.map flipLetter).reverse (nextEnd σ j) ∧
          ∀ l ∈ j', l ∈ σ := by
      intro u
      induction u with
      | nil => exact fun j j' hj e => by cases (show j = j' from e); exact ⟨rfl, hj⟩
      | cons v u ih =>
        intro j j' hj ⟨hv, hu⟩
        have hvm : flipLetter v ∈ σ := h.flip_mem v (mem_of_nextEnd hv)
        obtain ⟨h₁, h₂⟩ := ih _ _ (fun l hl => (Option.some.inj hl) ▸ hvm) hu
        refine ⟨?_, h₂⟩
        simp only [List.map_cons, List.reverse_cons]
        refine h₁.append ⟨nextEnd_reverse h.nodup (fun l hl => (Option.some.inj hl) ▸ hvm) rfl, ?_⟩
        rw [flipLetter_flipLetter, hv]
        rfl
    obtain ⟨h₁, -⟩ := key w none k (by simp) hp
    rw [hk] at h₁
    exact ⟨_, h₁, nextEnd_reverse h.nodup (by simp) rfl⟩

end FreeGroup.ChordPattern
