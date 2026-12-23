/-
Finite facts about chord patterns with at most four chords.
-/
import Canon.Lemmas.DefectTQFT.AGS.PatternRelabel
import Mathlib.Data.Nat.Bitwise

/-!
# Finite facts about small chord patterns

Up to relabelling there are 105 patterns with four chords, and 21 of them have one face. For each
of these an explicit sequence of moves connects the handle tuples of any two crossing pairs. The
other facts say when small patterns have one face.

## Main results

* `FreeGroup.ChordPattern.mem_crossingPairs_iff`: the crossing pairs of a pattern are listed.
* `FreeGroup.ChordPattern.not_isFace_three`: three chords with a crossing do not have one face.
* `FreeGroup.ChordPattern.isFace_of_joined`: a joining chord gives one face.
* `FreeGroup.ChordPattern.isFace_of_disjoint`: two crossing pairs that do not cross each other.
* `FreeGroup.ChordPattern.exists_crosses_avoiding`: a crossing pair avoids any given chord.
* `FreeGroup.ChordPattern.similar_pairTuple`: the tuples of two pairs of four chords.
-/

namespace FreeGroup.ChordPattern

section Crossing

variable {α : Type*} [DecidableEq α] {σ : List (α × Bool)} {p q : α × Bool}

/-- The crossing pairs of a pattern: `q` lies between the two ends of the chord of `p`, and the other
end of its chord after them. -/
def crossingPairs : List (α × Bool) → List ((α × Bool) × (α × Bool))
  | [] => []
  | p :: t =>
    ((t.takeWhile (· != flipLetter p)).filter fun q =>
      (t.dropWhile (· != flipLetter p)).contains (flipLetter q)).map (fun q => (p, q)) ++
        crossingPairs t

theorem takeWhile_dropWhile_bne {x : α × Bool} : ∀ {L : List (α × Bool)}, x ∉ L →
    ∀ R : List (α × Bool), (L ++ x :: R).takeWhile (· != x) = L ∧
      (L ++ x :: R).dropWhile (· != x) = x :: R
  | [], _, R => by simp
  | y :: L, h, R => by
    obtain ⟨h₁, h₂⟩ := takeWhile_dropWhile_bne (List.not_mem_of_not_mem_cons h) R
    have hy : y ≠ x := fun e => h (e ▸ List.mem_cons_self)
    simp [hy, h₁, h₂]

theorem mem_crossingPairs_append (A : List (α × Bool)) {π : (α × Bool) × (α × Bool)}
    (h : π ∈ crossingPairs σ) : π ∈ crossingPairs (A ++ σ) := by
  induction A with
  | nil => exact h
  | cons a A ih => exact List.mem_append_right _ ih

/-- A listed pair consists of ends in the order of a crossing. -/
theorem exists_split_of_mem_crossingPairs (h : (p, q) ∈ crossingPairs σ) (hn : σ.Nodup) :
    ∃ A B C D E, σ = A ++ p :: (B ++ q :: (C ++ flipLetter p :: (D ++ flipLetter q :: E))) := by
  induction σ with
  | nil => simp [crossingPairs] at h
  | cons a t ih =>
    rw [List.nodup_cons] at hn
    rcases List.mem_append.1 h with h | h
    · obtain ⟨q, hq, e⟩ := List.mem_map.1 h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      obtain ⟨hq, hc⟩ := List.mem_filter.1 hq
      rw [List.contains_iff_mem] at hc
      have hpt : flipLetter a ∈ t := by
        by_contra hpt
        have : t.dropWhile (· != flipLetter a) = [] := List.dropWhile_eq_nil_iff.2 fun x hx =>
          bne_iff_ne.2 fun e => hpt (e ▸ hx)
        simp [this] at hc
      obtain ⟨L, R, rfl⟩ := List.append_of_mem hpt
      have hL : flipLetter a ∉ L := fun hx =>
        (List.nodup_append.1 hn.2).2.2 _ hx _ List.mem_cons_self rfl
      obtain ⟨h₁, h₂⟩ := takeWhile_dropWhile_bne hL R
      rw [h₁] at hq
      rw [h₂] at hc
      obtain ⟨B, C, rfl⟩ := List.append_of_mem hq
      have hqa : flipLetter q ≠ flipLetter a := fun e => hn.1 (by
        rw [← flipLetter_injective e]
        simp)
      obtain ⟨D, E, rfl⟩ := List.append_of_mem ((List.mem_cons.1 hc).resolve_left hqa)
      exact ⟨[], B, C, D, E, by simp⟩
    · obtain ⟨A, B, C, D, E, e⟩ := ih h hn.2
      exact ⟨a :: A, B, C, D, E, by rw [e]; rfl⟩

/-- **The crossing pairs are listed.** -/
theorem mem_crossingPairs_iff (hn : σ.Nodup) : (p, q) ∈ crossingPairs σ ↔ Crosses σ p q := by
  constructor
  · intro h
    obtain ⟨A, B, C, D, E, rfl⟩ := exists_split_of_mem_crossingPairs h hn
    have key : ∀ S : List (α × Bool), p ∉ S → q ∉ S → flipLetter p ∉ S → flipLetter q ∉ S →
        S.filter (fun l => decide (l.1 ∈ [p.1, q.1])) = [] := fun S h₁ h₂ h₃ h₄ =>
      List.filter_eq_nil_iff.2 fun x hx hx' => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq,
          fst_eq_fst_iff] at hx'
        rcases hx' with (rfl | rfl) | rfl | rfl <;> contradiction
    have n₁ := nodup_split hn
    have n₂ := nodup_split (A := A ++ p :: B) (by simpa using hn)
    have n₃ := nodup_split (A := A ++ p :: (B ++ q :: C)) (by simpa using hn)
    have n₄ := nodup_split (A := A ++ p :: (B ++ q :: (C ++ flipLetter p :: D))) (B := E)
      (by simpa using hn)
    simp only [List.mem_append, List.mem_cons, not_or] at n₁ n₂ n₃ n₄
    have hf (l : α × Bool) : (flipLetter l).1 = l.1 := rfl
    simp only [Crosses, sub, List.filter_append, List.filter_cons]
    rw [key A, key B, key C, key D, key E] <;> simp [hf, n₁, n₂, n₃, n₄]
  · intro h
    have h' := h
    simp only [Crosses, sub, List.filter_eq_cons_iff] at h'
    obtain ⟨A, _, rfl, -, -, B, _, rfl, -, -, C, _, rfl, -, -, D, E, rfl, -⟩ := h'
    have hL := (nodup_split (A := A ++ p :: (B ++ q :: C)) (by simpa using hn)).1
    obtain ⟨h₁, h₂⟩ := takeWhile_dropWhile_bne (x := flipLetter p) (L := B ++ q :: C)
      (fun hx => hL (by simp_all)) (D ++ flipLetter q :: E)
    refine mem_crossingPairs_append A (List.mem_append_left _
      (List.mem_map.2 ⟨q, List.mem_filter.2 ⟨?_, ?_⟩, rfl⟩))
    · rw [← List.cons_append, ← List.append_assoc, h₁]
      simp
    · rw [← List.cons_append, ← List.append_assoc, h₂]
      simp

end Crossing

/-- Three chords, two of which cross, do not have one face. -/
theorem not_isFace_three : ∀ τ ∈ patterns 3, crossingPairs τ ≠ [] →
    ¬(word τ).Perm τ := by
  decide +kernel

/-- The check of the patterns with four chords.  With one face, a crossing pair avoids any given
chord.  Otherwise no chord joins the walks of the three others when two of these cross, and of two
crossing pairs with four different chords some chord of one crosses a chord of the other. -/
private theorem check_patterns_four : ∀ τ ∈ patterns 4,
    if (word τ).Perm τ then ∀ x : Fin 4, ∃ π ∈ crossingPairs τ, x ∉ [π.1.1, π.2.1]
    else
      (∀ i : Fin 4, let P := (List.finRange 4).filter fun j => decide (j ≠ i)
        crossingPairs (sub τ P) ≠ [] →
          (subCorner τ P (some (i, true)) ∈ outerCorners (sub τ P) ↔
            subCorner τ P (some (i, false)) ∈ outerCorners (sub τ P))) ∧
      let C := (crossingPairs τ).map fun π => [π.1.1, π.2.1]
      ∀ P ∈ C, ∀ P' ∈ C, (P ++ P').Nodup →
        C.any (fun η => η.any (fun x => decide (x ∈ P)) && η.any fun x => decide (x ∈ P')) =
          true := by
  decide +kernel

/-- A chord that joins the walks of three others, two of which cross, gives one face. -/
theorem isFace_of_joined : ∀ τ ∈ patterns 4, ∀ e ∈ τ,
    crossingPairs (sub τ ((List.finRange 4).filter fun i => decide (i ≠ e.1))) ≠ [] →
    ¬(subCorner τ ((List.finRange 4).filter fun i => decide (i ≠ e.1)) (some e) ∈
        outerCorners (sub τ ((List.finRange 4).filter fun i => decide (i ≠ e.1))) ↔
      subCorner τ ((List.finRange 4).filter fun i => decide (i ≠ e.1)) (some (flipLetter e)) ∈
        outerCorners (sub τ ((List.finRange 4).filter fun i => decide (i ≠ e.1)))) →
    (word τ).Perm τ := by
  rintro τ hτ ⟨i, b⟩ _ hne hjoin
  by_contra hw
  have h := check_patterns_four τ hτ
  rw [if_neg hw] at h
  have h := h.1 i hne
  cases b with
  | true => exact hjoin h
  | false => exact hjoin h.symm

/-- Two crossing pairs of which no chord of one crosses a chord of the other have one face. -/
theorem isFace_of_disjoint : ∀ τ ∈ patterns 4, ∀ π ∈ crossingPairs τ, ∀ π' ∈ crossingPairs τ,
    [π.1.1, π.2.1, π'.1.1, π'.2.1].Nodup →
    (∀ η ∈ crossingPairs τ,
      ¬((η.1.1 ∈ [π.1.1, π.2.1] ∧ η.2.1 ∈ [π'.1.1, π'.2.1]) ∨
        (η.2.1 ∈ [π.1.1, π.2.1] ∧ η.1.1 ∈ [π'.1.1, π'.2.1]))) →
    (word τ).Perm τ := by
  intro τ hτ π hπ π' hπ' hnd hη
  by_contra hw
  have h := check_patterns_four τ hτ
  rw [if_neg hw] at h
  have h := h.2 _ (List.mem_map_of_mem hπ) _ (List.mem_map_of_mem hπ') hnd
  obtain ⟨P, hP, h⟩ := List.any_eq_true.1 h
  obtain ⟨η, hmem, rfl⟩ := List.mem_map.1 hP
  refine hη η hmem ?_
  have hdis : ∀ x ∈ [π.1.1, π.2.1], x ∉ [π'.1.1, π'.2.1] := fun x hx hx' =>
    List.disjoint_of_nodup_append (l₁ := [π.1.1, π.2.1]) hnd hx hx'
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨x, hx, hxP⟩, y, hy, hyP⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  exacts [absurd hyP (hdis _ hxP), .inl ⟨hxP, hyP⟩, .inr ⟨hxP, hyP⟩, absurd hyP (hdis _ hxP)]

/-- In four chords with one face some crossing pair avoids any given chord. -/
theorem exists_crosses_avoiding : ∀ τ ∈ patterns 4, (word τ).Perm τ → ∀ x : Fin 4,
    ∃ π ∈ crossingPairs τ, x ∉ [π.1.1, π.2.1] := fun τ hτ hw => by
  have h := check_patterns_four τ hτ
  rwa [if_pos hw] at h

section Tuples

variable {α : Type*} [DecidableEq α] {G : Type*} [Group G]

/-- A crossing pair and the first two ends of the compression along it. -/
def pairTuple (σ : List (α × Bool)) (f : α → G) (π : (α × Bool) × (α × Bool)) :
    (G × G) × (G × G) :=
  let L := compress σ [π.1.1, π.2.1]
  let h := compressMarking σ [π.1.1, π.2.1] f
  ((letterValue f π.1, letterValue f π.2),
    (letterValue h ((L[0]?).getD π.1), letterValue h ((L[1]?).getD π.2)))

end Tuples

/-- One of the moves on two handles, or its inverse, from a product and inverses. -/
def step {X : Type*} (mul : X → X → X) (inv : X → X) : ℕ → (X × X) × (X × X) → (X × X) × (X × X)
  | 0, ((a, b), t) => ((a, mul a b), t)
  | 1, ((a, b), t) => ((a, mul (inv a) b), t)
  | 2, (s, (c, d)) => (s, (c, mul c d))
  | 3, (s, (c, d)) => (s, (c, mul (inv c) d))
  | 4, ((a, b), t) => ((mul a (inv b), b), t)
  | 5, ((a, b), t) => ((mul a b, b), t)
  | 6, (s, (c, d)) => (s, (mul c (inv d), d))
  | 7, (s, (c, d)) => (s, (mul c d, d))
  | 8, ((a, b), (c, d)) =>
      let x := mul b c
      ((mul a (inv x), mul (mul x b) (inv x)), (mul (mul x c) (inv x), mul x d))
  | 9, ((a, b), (c, d)) =>
      let x := mul b c
      ((mul a x, mul (mul (inv x) b) x), (mul (mul (inv x) c) x, mul (inv x) d))
  | _, x => x

theorem similar_step {G : Type*} [Group G] (n : ℕ) (x : (G × G) × (G × G)) :
    Similar [x.1, x.2] [(step (· * ·) (·⁻¹) n x).1, (step (· * ·) (·⁻¹) n x).2] := by
  obtain ⟨⟨a, b⟩, c, d⟩ := x
  match n with
  | 0 => exact .rel _ _ (.twistA [] [(c, d)] a b)
  | 1 => exact .symm _ _ (.rel _ _ (by simpa [step] using Move.twistA [] [(c, d)] a (a⁻¹ * b)))
  | 2 => exact .rel _ _ (.twistA [(a, b)] [] c d)
  | 3 => exact .symm _ _ (.rel _ _ (by simpa [step] using Move.twistA [(a, b)] [] c (c⁻¹ * d)))
  | 4 => exact .rel _ _ (.twistB [] [(c, d)] a b)
  | 5 => exact .symm _ _ (.rel _ _ (by simpa [step] using Move.twistB [] [(c, d)] (a * b) b))
  | 6 => exact .rel _ _ (.twistB [(a, b)] [] c d)
  | 7 => exact .symm _ _ (.rel _ _ (by simpa [step] using Move.twistB [(a, b)] [] (c * d) d))
  | 8 => exact .rel _ _ (.chain [] [] a b c d)
  | 9 =>
    refine .symm _ _ (.rel _ _ ?_)
    simpa [step, mul_assoc] using
      Move.chain [] [] (a * (b * c)) ((b * c)⁻¹ * b * (b * c)) ((b * c)⁻¹ * c * (b * c))
        ((b * c)⁻¹ * d)
  | _ + 10 => exact .refl _

/-! ### Words

For the check of the table, elements of the free group on four letters are written as words in
numbers: `2 i + 1` stands for the letter `i` and `2 i` for its inverse. -/

/-- The letter with a number. -/
def letterOf (n : ℕ) : FreeGroup (Fin 4) := mk [(Fin.ofNat 4 (n / 2), n % 2 == 1)]

/-- The element with a word. -/
def ofWord (w : List ℕ) : FreeGroup (Fin 4) := (w.map letterOf).prod

/-- The reduced word of an element. -/
def wordOf (x : FreeGroup (Fin 4)) : List ℕ := x.toWord.map fun l => 2 * l.1 + l.2.toNat

/-- A letter in front of a reduced word. -/
def consWord (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: t => if y = x ^^^ 1 then t else x :: y :: t

/-- The product of two reduced words. -/
def mulWord (u v : List ℕ) : List ℕ := u.foldr consWord v

/-- The inverse word. -/
def invWord (u : List ℕ) : List ℕ := (u.map (· ^^^ 1)).reverse

theorem letterOf_xor_one (n : ℕ) : letterOf (n ^^^ 1) = (letterOf n)⁻¹ := by
  have h : (n ^^^ 1) / 2 = n / 2 ∧ ((n ^^^ 1) % 2 == 1) = !(n % 2 == 1) := by
    rcases Nat.even_or_odd n with h | h
    · rw [Nat.xor_one_of_even h]
      obtain ⟨m, rfl⟩ := h
      constructor
      · omega
      · simp [show (m + m + 1) % 2 = 1 by omega, show (m + m) % 2 = 0 by omega]
    · rw [Nat.xor_one_of_odd h]
      obtain ⟨m, rfl⟩ := h
      constructor
      · omega
      · simp [show (2 * m + 1) % 2 = 1 by omega]
  rw [letterOf, h.1, h.2]
  rfl

theorem ofWord_wordOf (x : FreeGroup (Fin 4)) : ofWord (wordOf x) = x := by
  have h : ∀ w : List (Fin 4 × Bool),
      ((w.map fun l => 2 * l.1.1 + l.2.toNat).map letterOf).prod = mk w := fun w => by
    induction w with
    | nil => rfl
    | cons l w ih =>
      have hl : letterOf (2 * l.1.1 + l.2.toNat) = mk [l] := by
        rcases l with ⟨i, _ | _⟩ <;> fin_cases i <;> rfl
      rw [List.map_cons, List.map_cons, List.prod_cons, ih, hl, mul_mk]
      rfl
  rw [ofWord, wordOf, h, mk_toWord]

theorem ofWord_consWord (x : ℕ) (w : List ℕ) :
    ofWord (consWord x w) = letterOf x * ofWord w := by
  cases w with
  | nil => simp [consWord, ofWord]
  | cons y t =>
    by_cases h : y = x ^^^ 1
    · simp [consWord, ofWord, h, letterOf_xor_one]
    · simp [consWord, ofWord, h]

theorem ofWord_mulWord (u v : List ℕ) : ofWord (mulWord u v) = ofWord u * ofWord v := by
  induction u with
  | nil => simp [mulWord, ofWord]
  | cons x u ih =>
    rw [mulWord, List.foldr_cons, ofWord_consWord, ← mulWord, ih, ← mul_assoc]
    simp [ofWord]

theorem ofWord_invWord (u : List ℕ) : ofWord (invWord u) = (ofWord u)⁻¹ := by
  simp [ofWord, invWord, List.prod_inv_reverse, letterOf_xor_one, Function.comp_def]

/-- Four elements from their words. -/
def ofWords (x : (List ℕ × List ℕ) × (List ℕ × List ℕ)) :
    (FreeGroup (Fin 4) × FreeGroup (Fin 4)) × (FreeGroup (Fin 4) × FreeGroup (Fin 4)) :=
  ((ofWord x.1.1, ofWord x.1.2), (ofWord x.2.1, ofWord x.2.2))

/-- The words of four elements. -/
def wordsOf (x : (FreeGroup (Fin 4) × FreeGroup (Fin 4)) × (FreeGroup (Fin 4) × FreeGroup (Fin 4))) :
    (List ℕ × List ℕ) × (List ℕ × List ℕ) :=
  ((wordOf x.1.1, wordOf x.1.2), (wordOf x.2.1, wordOf x.2.2))

/-- A sequence of moves on words. -/
def run (x : (List ℕ × List ℕ) × (List ℕ × List ℕ)) (c : List ℕ) :
    (List ℕ × List ℕ) × (List ℕ × List ℕ) :=
  c.foldl (fun y n => step mulWord invWord n y) x

theorem similar_run (c : List ℕ) (x : (List ℕ × List ℕ) × (List ℕ × List ℕ)) :
    Similar [(ofWords x).1, (ofWords x).2] [(ofWords (run x c)).1, (ofWords (run x c)).2] := by
  induction c generalizing x with
  | nil => exact .refl _
  | cons n c ih =>
    have h : ofWords (step mulWord invWord n x) = step (· * ·) (·⁻¹) n (ofWords x) := by
      obtain ⟨⟨a, b⟩, c, d⟩ := x
      match n with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
        simp only [step, ofWords, ofWord_mulWord, ofWord_invWord]
      | _ + 10 => rfl
    exact (h ▸ similar_step n (ofWords x)).trans _ _ _ (ih _)

/-- For every pattern with four chords and one face, the moves that lead from the tuple of its
first crossing pair to those of all of them. -/
def moveTable : List (List (List ℕ)) := [
  [[], [3, 7, 8, 6, 2, 7, 5, 5, 1, 9, 7, 5, 1, 9, 0, 4, 0]],
  [[], [1, 5, 1, 3, 8, 0, 4], [1, 5, 5, 3, 7, 1, 9, 0, 4]],
  [[], [6, 2, 9, 7, 1, 9, 3, 7, 5, 1, 9, 0, 4, 0, 0]],
  [[], [1, 5, 5, 1, 9, 2, 0, 4], [1, 5, 1, 1, 5, 9, 7, 1, 9, 2, 6, 0, 4, 0]],
  [[], [5, 1, 2, 9, 0, 4], [1, 5, 5, 1, 9, 2, 0, 4, 0], [5, 1, 9, 7, 5, 5, 1, 9, 2, 0, 4, 0]],
  [[], [5, 3, 7, 1, 9, 0, 4], [1, 5, 5, 8, 1, 9, 0, 4, 0, 0], [4, 1, 5, 5, 3, 7, 1, 9, 2, 0, 4]],
  [[], [1, 5, 8, 6, 0, 8, 2, 5, 1, 9, 7, 0, 4, 0, 0], [1, 5, 5, 2, 8, 1, 9, 0, 4, 0, 0]],
  [[], [1, 1, 5, 1, 1, 9, 0, 4, 0], [1, 3, 7, 5, 5, 1, 9, 2, 0, 4],
    [5, 5, 1, 3, 9, 7, 5, 5, 1, 9, 2, 6, 0, 4, 0, 0]],
  [[], [5, 1, 9, 0, 4], [5, 3, 7, 1, 9, 2, 0, 4], [1, 5, 5, 1, 9, 0, 4, 0],
    [4, 1, 5, 5, 3, 7, 1, 9, 2, 0, 4], [5, 1, 3, 9, 7, 5, 5, 1, 9, 2, 0, 4, 0, 0]],
  [[], [1, 8, 6, 2, 7, 5, 5, 1, 9, 7, 0, 4, 0, 0], [1, 5, 8, 5, 1, 9, 0, 4, 0, 0],
    [1, 3, 7, 8, 5, 5, 1, 9, 2, 0, 4, 0, 0]],
  [[], [1, 5, 3, 7, 5, 1, 9, 0, 4], [5, 1, 7, 3, 8, 6, 5, 1, 9, 7, 5, 1, 9, 2, 6, 0, 4, 0]],
  [[], [5, 3, 7, 1, 9, 0, 4], [1, 3, 7, 5, 5, 1, 9, 0, 4, 0],
    [1, 5, 1, 7, 3, 9, 7, 0, 8, 5, 1, 9, 2, 0, 4, 0]],
  [[], [1, 5, 1, 1, 8, 5, 0, 6, 2, 8, 6, 0, 8, 5, 1, 9, 2, 0, 4, 0, 0]],
  [[], [1, 5, 1, 3, 7, 3, 8, 6, 2, 0, 4], [1, 1, 5, 1, 5, 7, 8, 3, 6, 1, 9, 2, 2, 4, 0]],
  [[], [1, 5, 1, 3, 8, 0, 6, 2, 4], [5, 1, 3, 7, 8, 6, 2, 0, 4, 1],
    [1, 1, 5, 1, 5, 3, 8, 1, 6, 2, 9, 2, 0, 4, 0, 0]],
  [[], [1, 5, 1, 8, 0, 6, 2, 4], [1, 1, 5, 1, 8, 0, 6, 8, 2, 5, 1, 9, 2, 0, 4, 0, 0]],
  [[], [1, 7, 3, 8, 6, 2, 5, 5, 1, 9, 7, 5, 1, 9, 2, 0, 4]],
  [[], [1, 5, 1, 8, 0, 6, 2, 4], [1, 5, 5, 3, 7, 8, 1, 9, 0, 4, 0, 0]],
  [[], [5, 1, 3, 7, 9, 2, 6, 2, 0, 4], [4, 1, 5, 5, 3, 7, 1, 9, 2, 0, 4],
    [1, 1, 5, 1, 1, 9, 0, 4, 0]],
  [[], [1, 5, 5, 3, 7, 8, 1, 9, 0, 4, 0, 0], [1, 3, 7, 3, 8, 6, 5, 5, 1, 9, 2, 7, 0, 4, 0]],
  [[], [5, 1, 3, 7, 9, 6, 2, 0, 4], [5, 1, 8, 0, 4, 1], [1, 3, 7, 5, 5, 1, 9, 0, 4, 0]]]

/-- The patterns with four chords and one face. -/
def facesFour : List (List (Fin 4 × Bool)) :=
  (patterns 4).filter fun τ => decide ((word τ).Perm τ)

/-- The moves of the table lead from the first crossing pair to each. -/
theorem moveTable_correct :
    (facesFour.map fun τ => (crossingPairs τ).map fun π => wordsOf (pairTuple τ FreeGroup.of π)) =
      (facesFour.zip moveTable).map fun e => e.2.map (run (((crossingPairs e.1).map fun π =>
        wordsOf (pairTuple e.1 FreeGroup.of π)).headD (([], []), ([], [])))) := by
  decide +kernel

/-- **The tuples of two crossing pairs of four chords with one face are similar.** -/
theorem similar_pairTuple {τ : List (Fin 4 × Bool)} (hτ : τ ∈ patterns 4) (hw : (word τ).Perm τ)
    {π π' : (Fin 4 × Bool) × (Fin 4 × Bool)} (hπ : π ∈ crossingPairs τ)
    (hπ' : π' ∈ crossingPairs τ) :
    Similar [(pairTuple τ FreeGroup.of π).1, (pairTuple τ FreeGroup.of π).2]
      [(pairTuple τ FreeGroup.of π').1, (pairTuple τ FreeGroup.of π').2] := by
  have aux : ∀ {X Y Z : Type} (F : X → Y) (H : X × Z → Y) (l : List X) (t : List Z),
      l.map F = (l.zip t).map H → ∀ x ∈ l, ∃ z, F x = H (x, z) := by
    intro X Y Z F H l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro t h x hx
      cases t with
      | nil => simp at h
      | cons z t =>
        simp only [List.zip_cons_cons, List.map_cons, List.cons.injEq] at h
        rcases List.mem_cons.1 hx with rfl | hx
        exacts [⟨z, h.1⟩, ih t h.2 x hx]
  obtain ⟨cs, hcs⟩ := aux _ _ _ _ moveTable_correct τ
    (List.mem_filter.2 ⟨hτ, decide_eq_true hw⟩)
  set x₀ := ((crossingPairs τ).map fun π => wordsOf (pairTuple τ FreeGroup.of π)).headD
    (([], []), ([], []))
  have key : ∀ η ∈ crossingPairs τ, Similar [(ofWords x₀).1, (ofWords x₀).2]
      [(pairTuple τ FreeGroup.of η).1, (pairTuple τ FreeGroup.of η).2] := by
    intro η hη
    obtain ⟨c, -, hc⟩ := List.mem_map.1 (hcs ▸ List.mem_map_of_mem hη)
    have h := similar_run c x₀
    rw [hc] at h
    simpa only [ofWords, wordsOf, ofWord_wordOf] using h
  exact ((key π hπ).symm _ _).trans _ _ _ (key π' hπ')

end FreeGroup.ChordPattern
