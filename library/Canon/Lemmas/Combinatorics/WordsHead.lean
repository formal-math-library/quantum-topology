import Canon.Lemmas.Combinatorics.EulerianWords
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators

/-!
# Changing the first letter in a sum over words with Eulerian coefficients

For a function `X` on words that satisfies the re-rooting relation, which expresses `X` of a word
beginning with the least letter `y` through its values on words beginning with another letter
`z`, the sum of `eul · X` over the arrangements of a word that begin with `y` equals the sum over
those that begin with `z`.  The proof collects the coefficient of each word beginning with `z`:
it is a sum of Eulerian coefficients over the shuffles of two words, which the shuffle identity
for the Eulerian coefficients evaluates.

## Main results

* `EulerianWords.count_shuffles_append_singleton`: shuffles of `a ++ [z]` and `v` correspond to
  divisions of a word into `a` and an initial part of `v`.
* `EulerianWords.des_cons_append_cons_of_min`: the descents of a word around its least letter.
* `EulerianWords.sum_words_head_of_sum_shuffles_eul`: changing the first letter, from the
  shuffle identity.
-/

namespace EulerianWords

variable {α : Type*}

section Splits

variable {N : Type*} [AddCommMonoid N]

/-- The sum over the divisions of a word with one more letter at the end. -/
private theorem sum_map_splits_append_singleton (l : List α) (x : α) (F : List α × List α → N) :
    ((splits (l ++ [x])).map F).sum =
      ((splits l).map fun q => F (q.1 ++ [x], q.2)).sum +
        ((splits l).map fun q => F (q.1, q.2 ++ [x])).sum := by
  induction l generalizing F with
  | nil => simp [splits]
  | cons a l ih =>
    rw [List.cons_append, splits, List.map_append, List.sum_append, List.map_map, List.map_map,
      splits, List.map_append, List.sum_append, List.map_map, List.map_map, List.map_append,
      List.sum_append, List.map_map, List.map_map]
    have h1 := ih (fun p => F (a :: p.1, p.2))
    have h2 := ih (fun p => F (p.1, a :: p.2))
    simp only [Function.comp_def] at h1 h2 ⊢
    rw [h1, h2]
    simp only [List.cons_append]
    exact add_add_add_comm _ _ _ _

/-- The sum over the divisions of a reversed word: the divisions of the word, both parts
reversed. -/
private theorem sum_map_splits_reverse (l : List α) (F : List α × List α → N) :
    ((splits l.reverse).map F).sum =
      ((splits l).map fun q => F (q.1.reverse, q.2.reverse)).sum := by
  induction l generalizing F with
  | nil => simp [splits]
  | cons a l ih =>
    rw [List.reverse_cons, sum_map_splits_append_singleton, ih, ih, splits, List.map_append,
      List.sum_append, List.map_map, List.map_map]
    simp only [Function.comp_def, List.reverse_cons]

end Splits

/-- The two parts of a division of a word together are an arrangement of the word. -/
private theorem perm_of_mem_splits {l : List α} {q : List α × List α} (hq : q ∈ splits l) :
    (q.1 ++ q.2).Perm l := by
  induction l generalizing q with
  | nil =>
    simp only [splits, List.mem_singleton] at hq
    subst hq
    exact List.Perm.refl _
  | cons x l ih =>
    rw [splits, List.mem_append, List.mem_map, List.mem_map] at hq
    rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact (ih hp).cons x
    · exact List.perm_middle.trans ((ih hp).cons x)

/-- A shuffle of two words is an arrangement of their concatenation. -/
private theorem perm_of_mem_shuffles {a b s : List α} (hs : s ∈ shuffles a b) :
    s.Perm (a ++ b) := by
  induction a generalizing b s with
  | nil =>
    rw [shuffles_nil_left, List.mem_singleton] at hs
    subst hs
    exact List.Perm.refl _
  | cons x a iha =>
    induction b generalizing s with
    | nil =>
      rw [shuffles_nil_right, List.mem_singleton] at hs
      subst hs
      rw [List.append_nil]
    | cons w b ihb =>
      rw [shuffles_cons_cons, List.mem_append, List.mem_map, List.mem_map] at hs
      rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact (iha ht).cons x
      · exact ((ihb ht).cons w).trans List.perm_middle.symm

section Count

variable [DecidableEq α]

/-- The number of times that a word with first letter `x` occurs among the words of a list that
all get the first letter `c`. -/
private theorem count_cons_map_cons (c x : α) (t : List α) (L : List (List α)) :
    (L.map (c :: ·)).count (x :: t) = if c = x then L.count t else 0 := by
  induction L with
  | nil => simp
  | cons s L ih =>
    rw [List.map_cons, List.count_cons, List.count_cons, ih]
    by_cases hc : c = x
    · subst hc
      simp
    · simp [hc]

/-- The number of ways in which a word with first letter `x` is a shuffle of two words: the
first letter comes from the first word or from the second. -/
private theorem count_cons_shuffles (x : α) (t a v : List α) :
    (shuffles a v).count (x :: t) =
      (if a.head? = some x then (shuffles a.tail v).count t else 0) +
        (if v.head? = some x then (shuffles a v.tail).count t else 0) := by
  cases a with
  | nil =>
    cases v with
    | nil => simp
    | cons w v =>
      rw [shuffles_nil_left,
        show ([w :: v] : List (List α)) = ([v] : List (List α)).map (w :: ·) from rfl,
        count_cons_map_cons]
      simp
  | cons a₀ a =>
    cases v with
    | nil =>
      rw [shuffles_nil_right,
        show ([a₀ :: a] : List (List α)) = ([a] : List (List α)).map (a₀ :: ·) from rfl,
        count_cons_map_cons]
      simp
    | cons w v =>
      rw [shuffles_cons_cons, List.count_append, count_cons_map_cons, count_cons_map_cons]
      simp

/-- The number of ways in which `g ++ z :: h` is a shuffle of `a ++ [z]` and `v`, for a letter
`z` that occurs in none of `g`, `a`, `v`: the number of divisions of `g` into `a` and a word `c`
with `c ++ h = v`. -/
theorem count_shuffles_append_singleton {z : α} (g : List α) :
    ∀ (a v h : List α), z ∉ g → z ∉ a → z ∉ v →
      (shuffles (a ++ [z]) v).count (g ++ z :: h) =
        (splits g).countP (fun q => q.1 = a ∧ q.2 ++ h = v) := by
  induction g with
  | nil =>
    intro a v h _ ha hv
    have hv' : ¬ v.head? = some z := fun e => hv (List.mem_of_mem_head? (by rw [e]; rfl))
    rw [List.nil_append, count_cons_shuffles, if_neg hv', add_zero, splits,
      List.countP_singleton]
    cases a with
    | nil =>
      rw [List.nil_append, List.head?_cons, if_pos rfl, List.tail_cons, shuffles_nil_left,
        List.count_singleton]
      by_cases hvh : v = h
      · subst hvh
        simp
      · simp [hvh, Ne.symm hvh]
    | cons x a =>
      have hx : x ≠ z := fun e => ha (e ▸ List.mem_cons_self)
      simp [hx]
  | cons x g ih =>
    intro a v h hg ha hv
    have hxz : x ≠ z := fun e => hg (e ▸ List.mem_cons_self)
    have hg' : z ∉ g := fun e => hg (List.mem_cons_of_mem _ e)
    rw [List.cons_append, count_cons_shuffles, splits, List.countP_append, List.countP_map,
      List.countP_map]
    congr 1
    · cases a with
      | nil =>
        rw [List.nil_append, List.head?_cons, if_neg (fun e => hxz (Option.some.inj e).symm)]
        exact (List.countP_eq_zero.mpr fun p _ => by simp).symm
      | cons a₀ a =>
        have ha' : z ∉ a := fun e => ha (List.mem_cons_of_mem _ e)
        rw [List.cons_append, List.head?_cons, List.tail_cons]
        by_cases h0 : a₀ = x
        · subst h0
          rw [if_pos rfl, ih a v h hg' ha' hv]
          exact List.countP_congr fun p _ => by simp
        · rw [if_neg (fun e => h0 (Option.some.inj e))]
          exact (List.countP_eq_zero.mpr fun p _ => by simp [Ne.symm h0]).symm
    · cases v with
      | nil =>
        rw [List.head?_nil, if_neg (by simp)]
        exact (List.countP_eq_zero.mpr fun p _ => by simp).symm
      | cons w v =>
        have hv' : z ∉ v := fun e => hv (List.mem_cons_of_mem _ e)
        rw [List.head?_cons, List.tail_cons]
        by_cases hw : w = x
        · subst hw
          rw [if_pos rfl, ih a v h hg' ha hv']
          exact List.countP_congr fun p _ => by simp
        · rw [if_neg (fun e => hw (Option.some.inj e))]
          exact (List.countP_eq_zero.mpr fun p _ => by simp [Ne.symm hw]).symm

end Count

section Des

variable [LinearOrder α]

/-- The descents of a concatenation: those of the first word followed by the first letter of the
second word, and those of the second word. -/
private theorem des_append_cons (s : List α) (x : α) (r : List α) :
    des (s ++ x :: r) = des (s ++ [x]) + des (x :: r) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    cases s with
    | nil => simp [des_cons_cons]
    | cons b s =>
      have h1 : des (a :: b :: s ++ x :: r) =
          (if b < a then 1 else 0) + des (b :: s ++ x :: r) := rfl
      have h2 : des (a :: b :: s ++ [x]) = (if b < a then 1 else 0) + des (b :: s ++ [x]) := rfl
      rw [h1, h2, ih, add_assoc]

/-- A letter that is at most every letter of a word adds no descent in front of the word. -/
private theorem des_cons_of_forall_le {y : α} {t : List α} (h : ∀ x ∈ t, y ≤ x) :
    des (y :: t) = des t := by
  cases t with
  | nil => rfl
  | cons x t =>
    rw [des_cons_cons, if_neg (not_lt.mpr (h x List.mem_cons_self)), zero_add]

/-- A letter smaller than every letter of a nonempty word adds one descent behind the word. -/
private theorem des_append_singleton_of_forall_lt {y : α} {s : List α} (hs : s ≠ [])
    (h : ∀ x ∈ s, y < x) : des (s ++ [y]) = des s + 1 := by
  have hl : y < s.getLast hs := h _ (List.getLast_mem hs)
  have e : s ++ [y] = s.dropLast ++ s.getLast hs :: [y] := by
    conv_lhs => rw [← List.dropLast_append_getLast hs]
    rw [List.append_assoc]
    rfl
  rw [e, des_append_cons, List.dropLast_append_getLast hs, des_cons_cons, if_pos hl]
  rfl

/-- A word without repeated letters and its reverse have, together, one descent at each pair
of neighbouring letters. -/
private theorem des_add_des_reverse {s : List α} (hs : s.Nodup) :
    des s + des s.reverse = s.length - 1 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    cases s with
    | nil => rfl
    | cons b s =>
      have hab : a ≠ b := fun e => (List.nodup_cons.mp hs).1 (e ▸ List.mem_cons_self)
      have e : (a :: b :: s).reverse = s.reverse ++ b :: [a] := by
        rw [List.reverse_cons, List.reverse_cons, List.append_assoc]
        rfl
      have e' : s.reverse ++ [b] = (b :: s).reverse := (List.reverse_cons).symm
      have ih' := ih (List.nodup_cons.mp hs).2
      rw [e, des_append_cons, e', des_cons_cons, des_cons_cons, des_singleton]
      rcases lt_or_gt_of_ne hab with h | h
      · rw [if_neg (not_lt.mpr h.le), if_pos h]
        simp only [List.length_cons] at ih' ⊢
        omega
      · rw [if_pos h, if_neg (not_lt.mpr h.le)]
        simp only [List.length_cons] at ih' ⊢
        omega

/-- The descents of a word `z u y v` without repeated letters in `z u`, whose letter `y` is
smaller than the letters before it and at most the letters after it, in terms of the descents of
the reverse of `z u` and of `v`. -/
theorem des_cons_append_cons_of_min {y z : α} {u v : List α} (hnd : (z :: u).Nodup)
    (hzu : ∀ x ∈ z :: u, y < x) (hv : ∀ x ∈ v, y ≤ x) :
    des (z :: u ++ y :: v) =
      (u.reverse ++ [z]).length - des (u.reverse ++ [z]) + des v := by
  have h1 := des_add_des_reverse hnd
  rw [List.reverse_cons] at h1
  rw [des_append_cons, des_append_singleton_of_forall_lt (List.cons_ne_nil z u) hzu,
    des_cons_of_forall_le hv]
  simp only [List.length_cons, List.length_append, List.length_reverse, List.length_nil] at h1 ⊢
  omega

end Des

section Words

variable [DecidableEq α]

/-- A sum over the arrangements of a word that begin with the letter `a` is a sum over the
arrangements of the word without `a`. -/
private theorem sum_words_filter_head {N : Type*} [AddCommMonoid N] (ℓ : List α) {a : α}
    (ha : a ∈ ℓ) (φ : List α → N) :
    ∑ W ∈ (words ℓ).filter (fun W => W.head? = some a), φ W =
      ∑ t ∈ words (ℓ.erase a), φ (a :: t) := by
  have himg : (words ℓ).filter (fun W => W.head? = some a) =
      (words (ℓ.erase a)).image (a :: ·) := by
    ext W
    simp only [Finset.mem_filter, mem_words, Finset.mem_image]
    constructor
    · rintro ⟨hW, hhead⟩
      obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hhead
      refine ⟨t, ?_, rfl⟩
      have := hW.erase a
      rwa [List.erase_cons_head] at this
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(ht.cons a).trans (List.perm_cons_erase ha).symm, rfl⟩
  rw [himg, Finset.sum_image fun _ _ _ _ h => List.tail_eq_of_cons_eq h]

end Words

section Sums

/-- A sum over a list of sums over a finite set, with the two sums exchanged. -/
private theorem sum_map_finset_sum {β ι N : Type*} [AddCommMonoid N] (L : List β) (S : Finset ι)
    (f : β → ι → N) :
    (L.map fun q => ∑ s ∈ S, f q s).sum = ∑ s ∈ S, (L.map fun q => f q s).sum := by
  induction L with
  | nil => simp
  | cons q L ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

/-- A sum over a list of a constant on the members with a property, and zero on the others. -/
private theorem sum_map_ite_const {β R : Type*} [Semiring R] (L : List β) (P : β → Prop)
    [DecidablePred P] (c : R) :
    (L.map fun q => if P q then c else 0).sum = (L.countP (fun q => P q) : R) * c := by
  induction L with
  | nil => simp
  | cons q L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
    by_cases hq : P q
    · simp [hq, add_mul, add_comm]
    · simp [hq]

/-- A sum over a list of multiples of one vector. -/
private theorem sum_map_smul_const {β R N : Type*} [Semiring R] [AddCommMonoid N] [Module R N]
    (L : List β) (c : β → R) (x : N) :
    (L.map fun q => c q • x).sum = (L.map c).sum • x := by
  induction L with
  | nil => simp
  | cons q L ih => simp only [List.map_cons, List.sum_cons, ih, add_smul]

/-- A sum over a list as a sum over a finite set that contains its members, each taken with its
multiplicity. -/
private theorem sum_map_eq_sum_count_nsmul {β N : Type*} [BEq β] [LawfulBEq β] [AddCommMonoid N]
    (L : List β) (S : Finset β) (hS : ∀ t ∈ L, t ∈ S) (f : β → N) :
    (L.map f).sum = ∑ t ∈ S, L.count t • f t := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, ih fun t ht => hS t (List.mem_cons_of_mem _ ht)]
    simp only [List.count_cons, add_smul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    rw [Finset.sum_eq_single_of_mem a (hS a List.mem_cons_self) fun t _ hta => by
      rw [if_neg (fun e => hta (eq_of_beq e).symm), zero_smul], if_pos (beq_self_eq_true a),
      one_smul]

end Sums

section Main

variable [LinearOrder α] {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]

/-- Changing the first letter, from the shuffle identity for the Eulerian coefficients: if `X`
satisfies the re-rooting relation, the sum of `eul · X` over the arrangements of `ℓ` that begin
with the least letter `y` equals the sum over those that begin with any other letter `z`. -/
theorem sum_words_head_of_sum_shuffles_eul
    (hW1 : ∀ a b : List α, (a ++ b).Nodup →
      ((shuffles a b).map fun s => eul (a.length + b.length + 1) (des s)).sum =
        (-1) ^ a.length * eul (a.length + b.length + 1) (a.length - des a + des b))
    (X : List α → M) (ℓ : List α) (hℓ : ℓ.Nodup) {y z : α} (hy : y ∈ ℓ)
    (hz : z ∈ ℓ) (hyz : y ≠ z) (hmin : ∀ x ∈ ℓ, y ≤ x)
    (hX : ∀ g h : List α, (y :: g ++ z :: h).Perm ℓ →
      X (y :: g ++ z :: h) = ((splits g.reverse).map fun p =>
        (-1 : R) ^ (p.1.length + 1) • X (z :: p.1 ++ y :: p.2.reverse ++ h)).sum) :
    ∑ W ∈ (words ℓ).filter (fun W => W.head? = some y),
        algebraMap ℚ R (eul ℓ.length (des W)) • X W =
      ∑ W ∈ (words ℓ).filter (fun W => W.head? = some z),
        algebraMap ℚ R (eul ℓ.length (des W)) • X W := by
  rw [sum_words_filter_head ℓ hy, sum_words_filter_head ℓ hz]
  -- the coefficient of `X (z :: s)` in the re-rooting of `X (y :: t)`
  let κ : List α → List α → R := fun t s =>
    (-1 : R) ^ ((s.take (s.idxOf y)).length + 1) *
      ((shuffles ((s.take (s.idxOf y)).reverse ++ [z]) (s.drop (s.idxOf y + 1))).count t : R)
  have hzs : ∀ s ∈ words (ℓ.erase z), z ∉ s := by
    intro s hs hzs
    rw [mem_words] at hs
    exact ((List.Nodup.mem_erase_iff hℓ).mp (hs.mem_iff.mp hzs)).1 rfl
  -- a word beginning with `z` is `z u y v`
  have hdec : ∀ s ∈ words (ℓ.erase z), ∃ u v : List α, s = u ++ y :: v ∧ y ∉ u ∧ y ∉ v ∧
      (z :: (u ++ y :: v)).Perm ℓ := by
    intro s hs
    rw [mem_words] at hs
    have hys : y ∈ s := hs.mem_iff.mpr ((List.mem_erase_of_ne hyz).mpr hy)
    obtain ⟨u, v, rfl⟩ := List.append_of_mem hys
    have hnd : (u ++ y :: v).Nodup := hs.nodup_iff.mpr (hℓ.erase z)
    have hnd' := List.nodup_middle.mp hnd
    exact ⟨u, v, rfl, fun e => (List.nodup_cons.mp hnd').1 (List.mem_append_left _ e),
      fun e => (List.nodup_cons.mp hnd').1 (List.mem_append_right _ e),
      (hs.cons z).trans (List.perm_cons_erase hz).symm⟩
  have hidx : ∀ u v : List α, y ∉ u →
      (u ++ y :: v).take ((u ++ y :: v).idxOf y) = u ∧
        (u ++ y :: v).drop ((u ++ y :: v).idxOf y + 1) = v := by
    intro u v hyu
    rw [List.idxOf_append_of_notMem hyu, List.idxOf_cons_self, add_zero, List.take_left,
      List.drop_length_add_append]
    exact ⟨rfl, rfl⟩
  -- Step 1: the re-rooting of each word beginning with `y`
  have hstep : ∀ t ∈ words (ℓ.erase y),
      X (y :: t) = ∑ s ∈ words (ℓ.erase z), κ t s • X (z :: s) := by
    intro t ht
    rw [mem_words] at ht
    have hzt : z ∈ t := ht.mem_iff.mpr ((List.mem_erase_of_ne hyz.symm).mpr hz)
    obtain ⟨g, h, rfl⟩ := List.append_of_mem hzt
    have hperm : (y :: g ++ z :: h).Perm ℓ :=
      (ht.cons y).trans (List.perm_cons_erase hy).symm
    have hnd : (g ++ z :: h).Nodup := ht.nodup_iff.mpr (hℓ.erase y)
    have hzg : z ∉ g := fun e =>
      (List.nodup_cons.mp (List.nodup_middle.mp hnd)).1 (List.mem_append_left _ e)
    refine (hX g h hperm).trans ?_
    rw [sum_map_splits_reverse]
    have hterm : ∀ q ∈ splits g,
        (-1 : R) ^ (q.1.reverse.length + 1) •
            X (z :: q.1.reverse ++ y :: q.2.reverse.reverse ++ h) =
          ∑ s ∈ words (ℓ.erase z),
            (if s = q.1.reverse ++ y :: (q.2 ++ h) then (-1 : R) ^ (q.1.length + 1) else 0) •
              X (z :: s) := by
      intro q hq
      have hp1 : (z :: (q.1.reverse ++ y :: (q.2 ++ h))).Perm (y :: g ++ z :: h) := by
        have e1 : (q.1.reverse ++ (q.2 ++ h)).Perm (g ++ h) := by
          rw [← List.append_assoc]
          exact (((List.reverse_perm q.1).append_right q.2).trans
            (perm_of_mem_splits hq)).append_right h
        exact ((List.perm_middle.trans (e1.cons y)).cons z).trans
          ((List.Perm.swap y z _).trans (List.perm_middle.symm.cons y))
      have hmem : q.1.reverse ++ y :: (q.2 ++ h) ∈ words (ℓ.erase z) := by
        rw [mem_words]
        have := (hp1.trans hperm).erase z
        rwa [List.erase_cons_head] at this
      rw [Finset.sum_eq_single_of_mem _ hmem (fun s _ hs => by rw [if_neg hs, zero_smul]),
        if_pos rfl, List.reverse_reverse, List.length_reverse]
      simp only [List.cons_append, List.append_assoc]
    rw [List.map_congr_left hterm, sum_map_finset_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    obtain ⟨u, v, rfl, hyu, hyv, -⟩ := hdec s hs
    have hzuv := hzs _ hs
    have hzu : z ∉ u.reverse := fun e => hzuv (List.mem_append_left _ (List.mem_reverse.mp e))
    have hzv : z ∉ v := fun e => hzuv (List.mem_append_right _ (List.mem_cons_of_mem _ e))
    rw [sum_map_smul_const]
    congr 1
    have hc : ∀ q ∈ splits g,
        (if u ++ y :: v = q.1.reverse ++ y :: (q.2 ++ h) then (-1 : R) ^ (q.1.length + 1)
          else 0) =
        if q.1 = u.reverse ∧ q.2 ++ h = v then (-1 : R) ^ (u.length + 1) else 0 := by
      intro q _
      by_cases hq : q.1 = u.reverse ∧ q.2 ++ h = v
      · have e : u ++ y :: v = q.1.reverse ++ y :: (q.2 ++ h) := by
          rw [hq.1, List.reverse_reverse, hq.2]
        rw [if_pos hq, if_pos e, hq.1, List.length_reverse]
      · have e : ¬ (u ++ y :: v = q.1.reverse ++ y :: (q.2 ++ h)) := fun e => by
          obtain ⟨h1, -, h2⟩ := (List.append_cons_inj_of_notMem hyu hyv).mp e
          exact hq ⟨by rw [h1, List.reverse_reverse], h2.symm⟩
        rw [if_neg hq, if_neg e]
    rw [List.map_congr_left hc, sum_map_ite_const,
      ← count_shuffles_append_singleton g u.reverse v h hzg hzu hzv]
    show _ = (-1 : R) ^ (((u ++ y :: v).take ((u ++ y :: v).idxOf y)).length + 1) *
      ((shuffles (((u ++ y :: v).take ((u ++ y :: v).idxOf y)).reverse ++ [z])
        ((u ++ y :: v).drop ((u ++ y :: v).idxOf y + 1))).count (g ++ z :: h) : R)
    rw [(hidx u v hyu).1, (hidx u v hyu).2, mul_comm]
  -- Step 2: the coefficient of each word beginning with `z`
  have hcoef : ∀ s ∈ words (ℓ.erase z),
      ∑ t ∈ words (ℓ.erase y), algebraMap ℚ R (eul ℓ.length (des (y :: t))) * κ t s =
        algebraMap ℚ R (eul ℓ.length (des (z :: s))) := by
    intro s hs
    obtain ⟨u, v, rfl, hyu, hyv, hperm⟩ := hdec s hs
    have hnd : (z :: (u ++ y :: v)).Nodup := hperm.nodup_iff.mpr hℓ
    have hlen : ℓ.length = (u.reverse ++ [z]).length + v.length + 1 := by
      rw [← hperm.length_eq]
      simp only [List.length_cons, List.length_append, List.length_reverse, List.length_nil]
      omega
    -- the letters of `z u v`
    have hperm' : (u.reverse ++ [z] ++ v).Perm (ℓ.erase y) := by
      have e1 : (u.reverse ++ [z] ++ v).Perm (z :: (u ++ v)) := by
        rw [List.append_assoc]
        exact (List.perm_middle).trans (((List.reverse_perm u).append_right v).cons z)
      have e2 : (y :: z :: (u ++ v)).Perm ℓ :=
        ((List.Perm.swap z y _).trans (List.perm_middle.symm.cons z)).trans hperm
      have e3 := e2.erase y
      rw [List.erase_cons_head] at e3
      exact e1.trans e3
    have hnd' : (u.reverse ++ [z] ++ v).Nodup := hperm'.nodup_iff.mpr (hℓ.erase y)
    have hS : ∀ t ∈ shuffles (u.reverse ++ [z]) v, t ∈ words (ℓ.erase y) := fun t ht =>
      mem_words.mpr ((perm_of_mem_shuffles ht).trans hperm')
    -- the sum over the words is a sum over the shuffles
    have hsum : ∑ t ∈ words (ℓ.erase y), algebraMap ℚ R (eul ℓ.length (des (y :: t))) *
          ((shuffles (u.reverse ++ [z]) v).count t : R) =
        algebraMap ℚ R (((shuffles (u.reverse ++ [z]) v).map fun t =>
          eul ℓ.length (des t)).sum) := by
      rw [map_list_sum, List.map_map]
      have hdes : ∀ t ∈ shuffles (u.reverse ++ [z]) v,
          (algebraMap ℚ R ∘ fun t => eul ℓ.length (des t)) t =
            algebraMap ℚ R (eul ℓ.length (des (y :: t))) := by
        intro t ht
        have hle : ∀ x ∈ t, y ≤ x := fun x hx =>
          hmin x (List.mem_of_mem_erase ((mem_words.mp (hS t ht)).mem_iff.mp hx))
        show algebraMap ℚ R (eul ℓ.length (des t)) = _
        rw [des_cons_of_forall_le hle]
      rw [List.map_congr_left hdes, sum_map_eq_sum_count_nsmul _ _ hS]
      exact Finset.sum_congr rfl fun t _ => by rw [nsmul_eq_mul, mul_comm]
    have hdesz : des (z :: (u ++ y :: v)) =
        (u.reverse ++ [z]).length - des (u.reverse ++ [z]) + des v := by
      have hnd1 : (z :: u).Nodup := by
        have := List.nodup_cons.mp hnd
        exact List.nodup_cons.mpr ⟨fun e => this.1 (List.mem_append_left _ e),
          (List.nodup_append.mp this.2).1⟩
      have hlt : ∀ x ∈ z :: u, y < x := by
        intro x hx
        have hxℓ : x ∈ ℓ := hperm.mem_iff.mp (by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ hx))
        refine lt_of_le_of_ne (hmin x hxℓ) ?_
        rintro rfl
        rcases List.mem_cons.mp hx with h1 | h1
        · exact hyz h1
        · exact hyu h1
      have hle : ∀ x ∈ v, y ≤ x := fun x hx => hmin x (hperm.mem_iff.mp
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hx))))
      exact des_cons_append_cons_of_min hnd1 hlt hle
    show ∑ t ∈ words (ℓ.erase y), algebraMap ℚ R (eul ℓ.length (des (y :: t))) *
      ((-1 : R) ^ (((u ++ y :: v).take ((u ++ y :: v).idxOf y)).length + 1) *
        ((shuffles (((u ++ y :: v).take ((u ++ y :: v).idxOf y)).reverse ++ [z])
          ((u ++ y :: v).drop ((u ++ y :: v).idxOf y + 1))).count t : R)) = _
    rw [(hidx u v hyu).1, (hidx u v hyu).2]
    have hrw : ∀ t ∈ words (ℓ.erase y),
        algebraMap ℚ R (eul ℓ.length (des (y :: t))) *
            ((-1 : R) ^ (u.length + 1) * ((shuffles (u.reverse ++ [z]) v).count t : R)) =
          (-1 : R) ^ (u.length + 1) * (algebraMap ℚ R (eul ℓ.length (des (y :: t))) *
            ((shuffles (u.reverse ++ [z]) v).count t : R)) := fun t _ => mul_left_comm _ _ _
    rw [Finset.sum_congr rfl hrw, ← Finset.mul_sum, hsum, hlen, hW1 _ _ hnd', ← hlen, hdesz]
    have hsign : (-1 : R) ^ (u.length + 1) = algebraMap ℚ R ((-1) ^ (u.length + 1)) := by
      rw [map_pow, map_neg, map_one]
    have hlen' : (u.reverse ++ [z]).length = u.length + 1 := by
      rw [List.length_append, List.length_reverse, List.length_singleton]
    rw [hsign, ← map_mul, hlen', ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
      one_pow, one_mul]
  calc ∑ t ∈ words (ℓ.erase y), algebraMap ℚ R (eul ℓ.length (des (y :: t))) • X (y :: t)
      = ∑ t ∈ words (ℓ.erase y), ∑ s ∈ words (ℓ.erase z),
          (algebraMap ℚ R (eul ℓ.length (des (y :: t))) * κ t s) • X (z :: s) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [hstep t ht, Finset.smul_sum]
        exact Finset.sum_congr rfl fun s _ => smul_smul _ _ _
    _ = ∑ s ∈ words (ℓ.erase z),
          (∑ t ∈ words (ℓ.erase y), algebraMap ℚ R (eul ℓ.length (des (y :: t))) * κ t s) •
            X (z :: s) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_smul.symm
    _ = ∑ s ∈ words (ℓ.erase z), algebraMap ℚ R (eul ℓ.length (des (z :: s))) • X (z :: s) :=
        Finset.sum_congr rfl fun s hs => by rw [hcoef s hs]

end Main

end EulerianWords
