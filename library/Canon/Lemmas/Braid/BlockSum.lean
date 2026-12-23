/-
Block sums of braid words: two words placed side by side with one strand in common.
-/
import Canon.Lemmas.Braid.ArtinDihedral

/-!
# Block sums of braid words

The block sum of a braid word `w₁` on `m + 1` strands and a braid word `w₂` on `n + 1` strands is
the word on `m + n + 1` strands that performs `w₁` on the strands `0, …, m` and `w₂` on the
strands `m, …, m + n`: the two words share the strand `m`, and the closure of the block sum is a
connected sum of the closures of the two words along the components of this strand.

This file defines the block sum and describes the tuples that it fixes under the Artin action:
a tuple is fixed by the block sum exactly when its two blocks are fixed by the two words.

* `Braid.shiftLetter`, `Braid.tupleBlock`: a letter moved to the right, and a block of a tuple.
* `Braid.blockSum w₁ w₂`: the block sum.
* `Braid.prod_ofFn_artinTuple`: the Artin action of a word keeps the product of the entries of
  a tuple.
* `Braid.artinTuple_blockSum_eq_self_iff`: the tuples fixed by a block sum.
* `Braid.fixedBlockSumEquiv`: the tuples fixed by a block sum are the pairs of fixed tuples of
  the two words that agree on the common strand.
-/

namespace Braid

variable {G : Type*} [Group G]

/-- The letter of a word on `N` strands that crosses the strands `s + i` and `s + i + 1`, made
from a letter `a` of a word on `n` strands that crosses the strands `i` and `i + 1`; the sign
of the letter is kept. -/
def shiftLetter (s : ℕ) {n N : ℕ} (h : s + n ≤ N) (a : Fin (n - 1) × Bool) : Fin (N - 1) × Bool :=
  (⟨s + a.1.val, by have := a.1.isLt; omega⟩, a.2)

/-- The block of the entries `s, …, s + n - 1` of a tuple with `N` entries. -/
def tupleBlock (s : ℕ) {n N : ℕ} (h : s + n ≤ N) (f : Fin N → G) : Fin n → G :=
  fun k => f ⟨s + k.val, by have := k.isLt; omega⟩

/-- The block sum of a word `w₁` on `m + 1` strands and a word `w₂` on `n + 1` strands: the word
on `m + n + 1` strands made of the letters of `w₁`, on the strands `0, …, m`, followed by the
letters of `w₂` moved `m` places to the right, on the strands `m, …, m + n`.  The two blocks
have the strand `m` in common. -/
def blockSum {m n : ℕ} (w₁ : List (Fin (m + 1 - 1) × Bool)) (w₂ : List (Fin (n + 1 - 1) × Bool)) :
    List (Fin (m + n + 1 - 1) × Bool) :=
  w₁.map (shiftLetter 0 (by omega)) ++ w₂.map (shiftLetter m (by omega))

/-- A concatenation of words acts on tuples by the second word first. -/
theorem artinTuple_append {n : ℕ} (u v : List (Fin (n - 1) × Bool)) (f : Fin n → G) :
    artinTuple (u ++ v) f = artinTuple u (artinTuple v f) := by
  induction u with
  | nil => simp
  | cons a u ih => rw [List.cons_append, artinTuple_cons, ih, ← artinTuple_cons]

section Shift

variable {s n N : ℕ} (h : s + n ≤ N)

/-- A moved letter acts on the block of a tuple as the letter acts on the block. -/
theorem tupleBlock_artinTuple_shiftLetter (a : Fin (n - 1) × Bool) (f : Fin N → G) :
    tupleBlock s h (artinTuple [shiftLetter s h a] f) = artinTuple [a] (tupleBlock s h f) := by
  obtain ⟨i, b⟩ := a
  have hi := i.isLt
  funext k
  have hk := k.isLt
  cases b
  · change artinTuple [((⟨s + i.val, by omega⟩ : Fin (N - 1)), false)] f ⟨s + k.val, by omega⟩ = _
    rw [artinTuple_false, artinTuple_false]
    simp only [Burau.lo, Burau.hi, tupleBlock, Fin.ext_iff]
    by_cases h1 : k.val = i.val
    · rw [if_pos (by omega), if_pos h1]
      rfl
    · by_cases h2 : k.val = i.val + 1
      · rw [if_neg (by omega), if_pos (by omega), if_neg h1, if_pos h2]
        rfl
      · rw [if_neg (by omega), if_neg (by omega), if_neg h1, if_neg h2]
  · change artinTuple [((⟨s + i.val, by omega⟩ : Fin (N - 1)), true)] f ⟨s + k.val, by omega⟩ = _
    rw [artinTuple_true, artinTuple_true]
    simp only [Burau.lo, Burau.hi, tupleBlock, Fin.ext_iff]
    by_cases h1 : k.val = i.val
    · rw [if_pos (by omega), if_pos h1]
      rfl
    · by_cases h2 : k.val = i.val + 1
      · rw [if_neg (by omega), if_pos (by omega), if_neg h1, if_pos h2]
      · rw [if_neg (by omega), if_neg (by omega), if_neg h1, if_neg h2]

/-- A moved letter does not change the entries of a tuple outside its block. -/
theorem artinTuple_shiftLetter_of_notMem (a : Fin (n - 1) × Bool) (f : Fin N → G) (j : Fin N)
    (hj : j.val < s ∨ s + n ≤ j.val) : artinTuple [shiftLetter s h a] f j = f j := by
  obtain ⟨i, b⟩ := a
  have hi := i.isLt
  cases b
  · change artinTuple [((⟨s + i.val, by omega⟩ : Fin (N - 1)), false)] f j = _
    rw [artinTuple_false]
    simp only [Burau.lo, Burau.hi, Fin.ext_iff]
    rw [if_neg (by omega), if_neg (by omega)]
  · change artinTuple [((⟨s + i.val, by omega⟩ : Fin (N - 1)), true)] f j = _
    rw [artinTuple_true]
    simp only [Burau.lo, Burau.hi, Fin.ext_iff]
    rw [if_neg (by omega), if_neg (by omega)]

/-- A moved word acts on the block of a tuple as the word acts on the block. -/
theorem tupleBlock_artinTuple_map_shiftLetter (w : List (Fin (n - 1) × Bool)) (f : Fin N → G) :
    tupleBlock s h (artinTuple (w.map (shiftLetter s h)) f) = artinTuple w (tupleBlock s h f) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, artinTuple_cons, tupleBlock_artinTuple_shiftLetter, ih, ← artinTuple_cons]

/-- A moved word does not change the entries of a tuple outside its block. -/
theorem artinTuple_map_shiftLetter_of_notMem (w : List (Fin (n - 1) × Bool)) (f : Fin N → G)
    (j : Fin N) (hj : j.val < s ∨ s + n ≤ j.val) :
    artinTuple (w.map (shiftLetter s h)) f j = f j := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, artinTuple_cons, artinTuple_shiftLetter_of_notMem h a _ j hj, ih]

end Shift

/-- Two tuples that differ only in two neighbouring entries, with the same product of these two
entries, have the same product of all entries. -/
theorem prod_ofFn_eq_of_mul_eq : ∀ {n : ℕ} (i : ℕ) (hi : i + 1 < n) (f g : Fin n → G),
    (∀ k : Fin n, k.val ≠ i → k.val ≠ i + 1 → g k = f k) →
    g ⟨i, by omega⟩ * g ⟨i + 1, hi⟩ = f ⟨i, by omega⟩ * f ⟨i + 1, hi⟩ →
    (List.ofFn g).prod = (List.ofFn f).prod
  | 0, i, hi, f, g, _, _ => absurd hi (by omega)
  | 1, i, hi, f, g, _, _ => absurd hi (by omega)
  | n + 2, 0, _, f, g, h1, h2 => by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ (f := f), List.ofFn_succ]
    simp only [List.prod_cons, ← mul_assoc]
    have h3 : (fun i : Fin n => g i.succ.succ) = fun i : Fin n => f i.succ.succ :=
      funext fun k => h1 _ (by simp) (by simp)
    rw [h3]
    exact congrArg (· * _) h2
  | n + 2, i + 1, hi, f, g, h1, h2 => by
    rw [List.ofFn_succ, List.ofFn_succ (f := f), List.prod_cons, List.prod_cons,
      h1 0 (by simp) (by simp)]
    congr 1
    exact prod_ofFn_eq_of_mul_eq i (by omega) (fun k => f k.succ) (fun k => g k.succ)
      (fun k hk hk' => h1 _ (by simpa using hk) (by simpa using hk')) h2

/-- The Artin action of a braid word keeps the product of the entries of a tuple, taken in
their order. -/
theorem prod_ofFn_artinTuple {n : ℕ} (w : List (Fin (n - 1) × Bool)) (f : Fin n → G) :
    (List.ofFn (artinTuple w f)).prod = (List.ofFn f).prod := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [artinTuple_cons, ← ih]
    obtain ⟨i, b⟩ := a
    have hi := i.isLt
    set g := artinTuple w f
    refine prod_ofFn_eq_of_mul_eq i.val (by omega) g _ (fun k hk hk' => ?_) ?_
    · cases b
      · rw [artinTuple_false, if_neg (by simp [Burau.lo, Fin.ext_iff, hk]),
          if_neg (by simp [Burau.hi, Fin.ext_iff, hk'])]
      · rw [artinTuple_true, if_neg (by simp [Burau.lo, Fin.ext_iff, hk]),
          if_neg (by simp [Burau.hi, Fin.ext_iff, hk'])]
    · have hlh := Burau.lo_ne_hi i
      cases b
      · rw [artinTuple_false, artinTuple_false]
        change (if Burau.lo i = Burau.lo i then _ else _) *
          (if Burau.hi i = Burau.lo i then _ else if Burau.hi i = Burau.hi i then _ else _) =
          g (Burau.lo i) * g (Burau.hi i)
        rw [if_pos rfl, if_neg hlh.symm, if_pos rfl]
        group
      · rw [artinTuple_true, artinTuple_true]
        change (if Burau.lo i = Burau.lo i then _ else _) *
          (if Burau.hi i = Burau.lo i then _ else if Burau.hi i = Burau.hi i then _ else _) =
          g (Burau.lo i) * g (Burau.hi i)
        rw [if_pos rfl, if_neg hlh.symm, if_pos rfl]
        group

/-- If a braid word moves no entry of a tuple except possibly the first one, it fixes the
tuple. -/
theorem artinTuple_eq_self_of_forall_ne_zero {n : ℕ} (w : List (Fin (n + 1 - 1) × Bool))
    (f : Fin (n + 1) → G) (hf : ∀ k : Fin (n + 1), k ≠ 0 → artinTuple w f k = f k) :
    artinTuple w f = f := by
  have hp := prod_ofFn_artinTuple w f
  rw [List.ofFn_succ, List.ofFn_succ (f := f), List.prod_cons, List.prod_cons] at hp
  have ht : (fun i : Fin n => artinTuple w f i.succ) = fun i : Fin n => f i.succ :=
    funext fun i => hf _ (Fin.succ_ne_zero i)
  rw [ht] at hp
  funext k
  by_cases hk : k = 0
  · rw [hk]
    exact mul_right_cancel hp
  · exact hf k hk

variable {m n : ℕ}

/-- **The tuples fixed by a block sum.**  A tuple is fixed by the block sum of two words exactly
when its block of the entries `0, …, m` is fixed by the first word and its block of the entries
`m, …, m + n` is fixed by the second word. -/
theorem artinTuple_blockSum_eq_self_iff (w₁ : List (Fin (m + 1 - 1) × Bool))
    (w₂ : List (Fin (n + 1 - 1) × Bool)) (f : Fin (m + n + 1) → G) :
    artinTuple (blockSum w₁ w₂) f = f ↔
      artinTuple w₁ (tupleBlock 0 (by omega) f) = tupleBlock 0 (by omega) f ∧
        artinTuple w₂ (tupleBlock m (by omega) f) = tupleBlock m (by omega) f := by
  have h0 : 0 + (m + 1) ≤ m + n + 1 := by omega
  have hm : m + (n + 1) ≤ m + n + 1 := by omega
  set g := artinTuple (w₂.map (shiftLetter m hm)) f with hg
  have e1 : artinTuple (blockSum w₁ w₂) f = artinTuple (w₁.map (shiftLetter 0 h0)) g :=
    artinTuple_append _ _ f
  have e2 : tupleBlock m hm g = artinTuple w₂ (tupleBlock m hm f) :=
    tupleBlock_artinTuple_map_shiftLetter hm w₂ f
  have e3 : ∀ j : Fin (m + n + 1), j.val < m → g j = f j := fun j hj =>
    artinTuple_map_shiftLetter_of_notMem hm w₂ f j (Or.inl hj)
  have e4 : tupleBlock 0 h0 (artinTuple (w₁.map (shiftLetter 0 h0)) g) =
      artinTuple w₁ (tupleBlock 0 h0 g) :=
    tupleBlock_artinTuple_map_shiftLetter h0 w₁ g
  have e5 : ∀ j : Fin (m + n + 1), m + 1 ≤ j.val →
      artinTuple (w₁.map (shiftLetter 0 h0)) g j = g j := fun j hj =>
    artinTuple_map_shiftLetter_of_notMem h0 w₁ g j (Or.inr (by omega))
  -- a tuple is determined by its two blocks
  have hblock : ∀ u v : Fin (m + n + 1) → G, (∀ j : Fin (m + n + 1), j.val < m → u j = v j) →
      tupleBlock m hm u = tupleBlock m hm v → u = v := by
    intro u v h1 h2
    funext j
    by_cases hj : j.val < m
    · exact h1 j hj
    · have := congrFun h2 ⟨j.val - m, by have := j.isLt; omega⟩
      simp only [tupleBlock] at this
      convert this using 2 <;> exact Fin.ext (by simp; omega)
  constructor
  · intro hfix
    rw [e1] at hfix
    -- the second word moves at most the first entry of its block
    have h2 : artinTuple w₂ (tupleBlock m hm f) = tupleBlock m hm f := by
      refine artinTuple_eq_self_of_forall_ne_zero w₂ _ fun k hk => ?_
      rw [← e2]
      have hk' : m + 1 ≤ m + k.val := by
        have : k.val ≠ 0 := fun h => hk (Fin.ext h)
        omega
      change g ⟨m + k.val, _⟩ = f ⟨m + k.val, _⟩
      rw [← e5 ⟨m + k.val, by have := k.isLt; omega⟩ hk', hfix]
    have hgf : g = f := hblock g f e3 (e2.trans h2)
    refine ⟨?_, h2⟩
    rw [hgf] at e4 hfix
    rw [← e4, hfix]
  · rintro ⟨h1, h2⟩
    have hgf : g = f := hblock g f e3 (e2.trans h2)
    rw [e1, hgf]
    rw [hgf] at e4 e5
    funext j
    by_cases hj : m + 1 ≤ j.val
    · exact e5 j hj
    · have := congrFun (e4.trans h1) ⟨j.val, by omega⟩
      simp only [tupleBlock] at this
      convert this using 2 <;> exact Fin.ext (by simp)

/-- The tuple with `m + n + 1` entries whose entries `0, …, m` are those of `f₁` and whose
entries `m + 1, …, m + n` are the entries `1, …, n` of `f₂`. -/
def glueTuple (f₁ : Fin (m + 1) → G) (f₂ : Fin (n + 1) → G) : Fin (m + n + 1) → G :=
  fun j => if h : j.val ≤ m then f₁ ⟨j.val, by omega⟩
    else f₂ ⟨j.val - m, by have := j.isLt; omega⟩

omit [Group G] in
/-- The first block of a glued tuple is the first tuple. -/
theorem tupleBlock_zero_glueTuple (f₁ : Fin (m + 1) → G) (f₂ : Fin (n + 1) → G) :
    tupleBlock 0 (by omega) (glueTuple f₁ f₂) = f₁ := by
  funext k
  have hk := k.isLt
  simp only [tupleBlock, glueTuple]
  rw [dif_pos (by omega)]
  exact congrArg f₁ (Fin.ext (by simp))

omit [Group G] in
/-- The second block of a glued tuple is the second tuple, if the two tuples agree on the
common entry. -/
theorem tupleBlock_glueTuple (f₁ : Fin (m + 1) → G) (f₂ : Fin (n + 1) → G)
    (h : f₁ (Fin.last m) = f₂ 0) : tupleBlock m (by omega) (glueTuple f₁ f₂) = f₂ := by
  funext k
  have hk := k.isLt
  simp only [tupleBlock, glueTuple]
  by_cases hk0 : k.val = 0
  · rw [dif_pos (by omega)]
    have e1 : (⟨m + k.val, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp [hk0])
    have e2 : k = 0 := Fin.ext hk0
    rw [e1, h, e2]
  · rw [dif_neg (by omega)]
    exact congrArg f₂ (Fin.ext (by simp))

omit [Group G] in
/-- A tuple is glued from its two blocks. -/
theorem glueTuple_tupleBlock (f : Fin (m + n + 1) → G) :
    glueTuple (tupleBlock 0 (by omega) f) (tupleBlock m (by omega) f) = f := by
  funext j
  have hj := j.isLt
  simp only [tupleBlock, glueTuple]
  split_ifs with h
  · exact congrArg f (Fin.ext (by simp))
  · exact congrArg f (Fin.ext (by simp; omega))

/-- **The fixed tuples of a block sum.**  The tuples fixed by the block sum of two words
correspond to the pairs of a tuple fixed by the first word and a tuple fixed by the second word
that agree on the common strand: the last entry of the first is the first entry of the second.
Further conditions `P₁` and `P₂` on the two blocks are carried along. -/
def fixedBlockSumEquiv (w₁ : List (Fin (m + 1 - 1) × Bool)) (w₂ : List (Fin (n + 1 - 1) × Bool))
    (P₁ : (Fin (m + 1) → G) → Prop) (P₂ : (Fin (n + 1) → G) → Prop) :
    {f : Fin (m + n + 1) → G // artinTuple (blockSum w₁ w₂) f = f ∧
        P₁ (tupleBlock 0 (by omega) f) ∧ P₂ (tupleBlock m (by omega) f)} ≃
      {p : {f₁ : Fin (m + 1) → G // artinTuple w₁ f₁ = f₁ ∧ P₁ f₁} ×
          {f₂ : Fin (n + 1) → G // artinTuple w₂ f₂ = f₂ ∧ P₂ f₂} //
        p.1.1 (Fin.last m) = p.2.1 0} where
  toFun f := ⟨(⟨tupleBlock 0 (by omega) f.1,
      ((artinTuple_blockSum_eq_self_iff w₁ w₂ f.1).1 f.2.1).1, f.2.2.1⟩,
    ⟨tupleBlock m (by omega) f.1,
      ((artinTuple_blockSum_eq_self_iff w₁ w₂ f.1).1 f.2.1).2, f.2.2.2⟩),
    congrArg f.1 (Fin.ext (by simp))⟩
  invFun p := ⟨glueTuple p.1.1.1 p.1.2.1, by
    rw [artinTuple_blockSum_eq_self_iff, tupleBlock_zero_glueTuple, tupleBlock_glueTuple _ _ p.2]
    exact ⟨⟨p.1.1.2.1, p.1.2.2.1⟩, p.1.1.2.2, p.1.2.2.2⟩⟩
  left_inv f := Subtype.ext (glueTuple_tupleBlock f.1)
  right_inv p := Subtype.ext (Prod.ext (Subtype.ext (tupleBlock_zero_glueTuple _ _))
    (Subtype.ext (tupleBlock_glueTuple _ _ p.2)))

/-- **Counting the fixed tuples of a block sum.**  In a finite group, the number of tuples
fixed by the block sum of two words, with conditions `P₁` and `P₂` on the two blocks, is the
sum over the elements `g` of the group of the number of tuples with `P₁` fixed by the first word
whose last entry is `g` times the number of tuples with `P₂` fixed by the second word whose
first entry is `g`. -/
theorem card_fixed_blockSum [Fintype G] (w₁ : List (Fin (m + 1 - 1) × Bool))
    (w₂ : List (Fin (n + 1 - 1) × Bool)) (P₁ : (Fin (m + 1) → G) → Prop)
    (P₂ : (Fin (n + 1) → G) → Prop) :
    Nat.card {f : Fin (m + n + 1) → G // artinTuple (blockSum w₁ w₂) f = f ∧
        P₁ (tupleBlock 0 (by omega) f) ∧ P₂ (tupleBlock m (by omega) f)} =
      ∑ g : G, Nat.card {f₁ : Fin (m + 1) → G //
          (artinTuple w₁ f₁ = f₁ ∧ P₁ f₁) ∧ f₁ (Fin.last m) = g} *
        Nat.card {f₂ : Fin (n + 1) → G // (artinTuple w₂ f₂ = f₂ ∧ P₂ f₂) ∧ f₂ 0 = g} := by
  classical
  rw [Nat.card_congr (fixedBlockSumEquiv w₁ w₂ P₁ P₂)]
  let e : {p : {f₁ : Fin (m + 1) → G // artinTuple w₁ f₁ = f₁ ∧ P₁ f₁} ×
          {f₂ : Fin (n + 1) → G // artinTuple w₂ f₂ = f₂ ∧ P₂ f₂} //
        p.1.1 (Fin.last m) = p.2.1 0} ≃
      Σ g : G, {f₁ : Fin (m + 1) → G // (artinTuple w₁ f₁ = f₁ ∧ P₁ f₁) ∧ f₁ (Fin.last m) = g} ×
        {f₂ : Fin (n + 1) → G // (artinTuple w₂ f₂ = f₂ ∧ P₂ f₂) ∧ f₂ 0 = g} :=
    { toFun := fun p => ⟨p.1.1.1 (Fin.last m),
        ⟨p.1.1.1, p.1.1.2, rfl⟩, ⟨p.1.2.1, p.1.2.2, p.2.symm⟩⟩
      invFun := fun q => ⟨(⟨q.2.1.1, q.2.1.2.1⟩, ⟨q.2.2.1, q.2.2.2.1⟩),
        q.2.1.2.2.trans q.2.2.2.2.symm⟩
      left_inv := fun p => rfl
      right_inv := fun q => by
        obtain ⟨g, ⟨f₁, h₁, rfl⟩, ⟨f₂, h₂, h₂'⟩⟩ := q
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  exact Finset.sum_congr rfl fun g _ => Nat.card_prod _ _

end Braid
