import Canon.Lemmas.Combinatorics.EulerianWords
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exchanging two neighbouring letters in sums of Eulerian coefficients

Let `x < x'` be two letters of a word `ℓ` without repetitions with no letter of `ℓ` strictly
between them, and let `z` be a third letter. Exchanging `x` and `x'` permutes the arrangements
of `ℓ` that begin with `z`, and changes the number of descents of an arrangement exactly when
`x` and `x'` are consecutive in it. Such arrangements arise from the arrangements `V` of `ℓ`
without `x'` by doubling `x` to `x x'` or to `x' x`, with `des V` and `des V + 1` descents, and
the Eulerian coefficients satisfy `eul n d - eul n (d + 1) = eul (n - 1) d`.

## Main results

* `EulerianWords.eul_sub_eul_succ`: the difference of consecutive Eulerian coefficients.
* `EulerianWords.des_map_swap`: exchanging `x` and `x'` keeps the descents of a word in which
  they are not consecutive.
* `EulerianWords.sum_words_swap`: the sum of `eul · (X W - X (W with x and x' exchanged))` over
  the arrangements of `ℓ` beginning with `z` is the sum of `eul · (X (V with x x') -
  X (V with x' x))` over the arrangements `V` of `ℓ` without `x'` beginning with `z`.
-/

namespace EulerianWords

variable {α : Type*} [LinearOrder α]

/-- The difference of two consecutive Eulerian coefficients of length `m + 2` is the Eulerian
coefficient of length `m + 1`: `eul (m + 2) d - eul (m + 2) (d + 1) = eul (m + 1) d` for
`d ≤ m`. -/
theorem eul_sub_eul_succ {m d : ℕ} (h : d ≤ m) :
    eul (m + 2) d - eul (m + 2) (d + 1) = eul (m + 1) d := by
  unfold eul
  have e1 : m + 2 - 1 = m + 1 := rfl
  have e2 : m + 1 - 1 = m := rfl
  rw [e1, e2]
  have h1 : ((m : ℚ) + 1) * (m.choose d : ℚ) = ((m + 1).choose (d + 1) : ℚ) * ((d : ℚ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m d
  have h2 : (m.choose d : ℚ) * ((m : ℚ) + 1) = ((m + 1).choose d : ℚ) * ((m : ℚ) + 1 - d) := by
    have := Nat.choose_mul_succ_eq m d
    have h3 : ((m + 1 - d : ℕ) : ℚ) = (m : ℚ) + 1 - d := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [← h3]
    exact_mod_cast this
  have ha : (0 : ℚ) < m.choose d := by exact_mod_cast Nat.choose_pos h
  have hb : (0 : ℚ) < (m + 1).choose d := by exact_mod_cast Nat.choose_pos (by omega)
  have hc : (0 : ℚ) < (m + 1).choose (d + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have hd : (0 : ℚ) < (m : ℚ) + 1 - d := by
    have : (d : ℚ) ≤ m := by exact_mod_cast h
    linarith
  have hm : (0 : ℚ) < (m : ℚ) + 1 := by positivity
  have hd1 : (0 : ℚ) < (d : ℚ) + 1 := by positivity
  have hb' : ((m + 1).choose d : ℚ) = ((m : ℚ) + 1) * m.choose d / ((m : ℚ) + 1 - d) := by
    rw [eq_div_iff hd.ne']; linarith
  have hc' : ((m + 1).choose (d + 1) : ℚ) = ((m : ℚ) + 1) * m.choose d / ((d : ℚ) + 1) := by
    rw [eq_div_iff hd1.ne']; linarith
  rw [hb', hc']
  push_cast
  rw [pow_succ]
  field_simp
  ring

/-- The descents of a word are those up to a given letter together with those from that letter
on. -/
theorem des_append_cons (p : List α) (a : α) (l : List α) :
    des (p ++ a :: l) = des (p ++ [a]) + des (a :: l) := by
  induction p with
  | nil => simp
  | cons b p ih =>
    cases p with
    | nil =>
      simp only [List.cons_append, List.nil_append, des_cons_cons, des_singleton, add_zero]
    | cons c p =>
      simp only [List.cons_append] at ih ⊢
      rw [des_cons_cons, des_cons_cons, ih, add_assoc]

/-- A map of the letters that keeps the order of every two consecutive letters of a word keeps
its number of descents. -/
theorem des_map_of_infix (f : α → α) (W : List α)
    (h : ∀ a b, [a, b] <:+: W → (f b < f a ↔ b < a)) : des (W.map f) = des W := by
  induction W with
  | nil => rfl
  | cons a W ih =>
    cases W with
    | nil => rfl
    | cons b W =>
      simp only [List.map_cons] at ih ⊢
      rw [des_cons_cons, des_cons_cons,
        ih fun c d hcd => h c d (hcd.trans (List.suffix_cons a (b :: W)).isInfix)]
      have h1 := h a b ⟨[], W, rfl⟩
      simp only [h1]

/-- A word has fewer descents than letters. -/
theorem des_le_length_sub_one (l : List α) : des l ≤ l.length - 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [des_cons_cons]
      simp only [List.length_cons] at ih ⊢
      split_ifs <;> omega

/-- Exchanging two letters `x < x'` keeps the order of two letters `a` and `b`, neither of them
strictly between `x` and `x'`, unless `a` and `b` are `x` and `x'` themselves. -/
theorem swap_lt_swap_iff {x x' a b : α} (hxx' : x < x') (ha : ¬(x < a ∧ a < x'))
    (hb : ¬(x < b ∧ b < x')) (hab : ¬(a = x ∧ b = x')) (hba : ¬(a = x' ∧ b = x)) :
    Equiv.swap x x' b < Equiv.swap x x' a ↔ b < a := by
  rw [not_and_or, not_lt, not_lt] at ha hb
  by_cases hax : a = x
  · subst hax
    by_cases hbx : b = a
    · subst hbx; simp
    · by_cases hbx' : b = x'
      · exact absurd ⟨rfl, hbx'⟩ hab
      · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbx hbx']
        constructor <;> intro h <;> rcases hb with hb | hb <;> order
  · by_cases hax' : a = x'
    · subst hax'
      by_cases hbx : b = x
      · exact absurd ⟨rfl, hbx⟩ hba
      · by_cases hbx' : b = a
        · subst hbx'; simp
        · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbx hbx']
          constructor <;> intro h <;> rcases hb with hb | hb <;> order
    · rw [Equiv.swap_apply_of_ne_of_ne hax hax']
      by_cases hbx : b = x
      · subst hbx
        rw [Equiv.swap_apply_left]
        constructor <;> intro h <;> rcases ha with ha | ha <;> order
      · by_cases hbx' : b = x'
        · subst hbx'
          rw [Equiv.swap_apply_right]
          constructor <;> intro h <;> rcases ha with ha | ha <;> order
        · rw [Equiv.swap_apply_of_ne_of_ne hbx hbx']

/-- Replacing the letter `x` by the two letters `a b` in a word in which `x` occurs once. -/
theorem flatMap_pair_append_cons {x : α} {p q : List α} (hp : x ∉ p) (hq : x ∉ q) (a b : α) :
    (p ++ x :: q).flatMap (fun t => if t = x then [a, b] else [t]) = p ++ a :: b :: q := by
  have h : ∀ l : List α, x ∉ l → l.flatMap (fun t => if t = x then [a, b] else [t]) = l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons c l ih =>
      rw [List.mem_cons, not_or] at hl
      rw [List.flatMap_cons, if_neg (Ne.symm hl.1), ih hl.2]
      rfl
  rw [List.flatMap_append, List.flatMap_cons, if_pos rfl, h p hp, h q hq]
  rfl

/-- Exchanging two letters does not change a word that contains neither of them. -/
theorem map_swap_of_not_mem {x x' : α} {l : List α} (hx : x ∉ l) (hx' : x' ∉ l) :
    l.map (Equiv.swap x x') = l := by
  conv_rhs => rw [← List.map_id l]
  refine List.map_congr_left fun a ha => ?_
  have h1 : a ≠ x := fun h => hx (h ▸ ha)
  have h2 : a ≠ x' := fun h => hx' (h ▸ ha)
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  rfl

/-- Exchanging two letters of a word without repetitions rearranges the word. -/
theorem map_swap_perm {ℓ : List α} {x x' : α} (hℓ : ℓ.Nodup) (hx : x ∈ ℓ) (hx' : x' ∈ ℓ) :
    (ℓ.map (Equiv.swap x x')).Perm ℓ := by
  have hmem : ∀ b ∈ ℓ, Equiv.swap x x' b ∈ ℓ := by
    intro b hb
    by_cases h : b = x
    · subst h; rwa [Equiv.swap_apply_left]
    · by_cases h' : b = x'
      · subst h'; rwa [Equiv.swap_apply_right]
      · rwa [Equiv.swap_apply_of_ne_of_ne h h']
  rw [List.perm_ext_iff_of_nodup (hℓ.map (Equiv.swap x x').injective) hℓ]
  intro a
  rw [List.mem_map]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact hmem b hb
  · intro ha
    exact ⟨Equiv.swap x x' a, hmem a ha, Equiv.swap_apply_self x x' a⟩

/-- Exchanging two letters `x < x'` that are neighbours in value among the letters of a word
keeps its number of descents, unless `x` and `x'` are consecutive letters of the word. -/
theorem des_map_swap {x x' : α} (hxx' : x < x') {W : List α}
    (hW : ∀ t ∈ W, ¬(x < t ∧ t < x')) (h1 : ¬[x, x'] <:+: W) (h2 : ¬[x', x] <:+: W) :
    des (W.map (Equiv.swap x x')) = des W := by
  refine des_map_of_infix _ W fun a b hab => ?_
  have ha : a ∈ W := hab.subset (by simp)
  have hb : b ∈ W := hab.subset (by simp)
  exact swap_lt_swap_iff hxx' (hW a ha) (hW b hb) (fun h => h1 (h.1 ▸ h.2 ▸ hab))
    (fun h => h2 (h.1 ▸ h.2 ▸ hab))

/-- Replacing `x` by a larger letter `x'` that does not occur keeps the number of descents of a
word none of whose letters lies strictly between `x` and `x'`. -/
theorem des_map_swap_of_not_mem {x x' : α} (hxx' : x < x') {W : List α}
    (hW : ∀ t ∈ W, ¬(x < t ∧ t < x')) (h : x' ∉ W) :
    des (W.map (Equiv.swap x x')) = des W :=
  des_map_swap hxx' hW (fun h' => h (h'.subset (by simp))) (fun h' => h (h'.subset (by simp)))

/-- Inserting `x'` just after `x < x'` does not change the number of descents, when no later
letter is `x`, `x'` or strictly between them. -/
theorem des_append_cons_cons_of_lt {x x' : α} (hxx' : x < x') (p : List α) {q : List α}
    (hq : ∀ t ∈ q, ¬(x < t ∧ t < x')) (hxq : x ∉ q) (hx'q : x' ∉ q) :
    des (p ++ x :: x' :: q) = des (p ++ x :: q) := by
  rw [des_append_cons p x (x' :: q), des_append_cons p x q, des_cons_cons,
    if_neg (not_lt.2 hxx'.le), zero_add]
  have h := des_map_swap_of_not_mem hxx' (W := x :: q)
    (by
      intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact fun h => lt_irrefl _ h.1
      · exact hq t ht)
    (by simp [hxx'.ne', hx'q])
  rw [List.map_cons, Equiv.swap_apply_left, map_swap_of_not_mem hxq hx'q] at h
  rw [h]

/-- Inserting `x'` just before `x < x'` adds one descent, when no earlier letter is `x`, `x'` or
strictly between them. -/
theorem des_append_cons_cons_of_gt {x x' : α} (hxx' : x < x') {p : List α} (q : List α)
    (hp : ∀ t ∈ p, ¬(x < t ∧ t < x')) (hxp : x ∉ p) (hx'p : x' ∉ p) :
    des (p ++ x' :: x :: q) = des (p ++ x :: q) + 1 := by
  rw [des_append_cons p x' (x :: q), des_append_cons p x q, des_cons_cons, if_pos hxx']
  have h := des_map_swap_of_not_mem hxx' (W := p ++ [x])
    (by
      intro t ht
      rcases List.mem_append.1 ht with ht | ht
      · exact hp t ht
      · rw [List.mem_singleton] at ht
        subst ht
        exact fun h => lt_irrefl _ h.1)
    (by simp [hxx'.ne', hx'p])
  rw [List.map_append, map_swap_of_not_mem hxp hx'p, List.map_singleton,
    Equiv.swap_apply_left] at h
  rw [h]
  omega

/-- A sum of `e W • (X W - X (s W))` over a finite set `A` stable under an involution `s`
reduces to the points where `e` and `e ∘ s` differ: if these are the images of a finite set
`A'` under two maps `d` and `d' = s ∘ d` with a common left inverse `r`, and `c = e ∘ d - e ∘ d'`,
the sum equals the sum of `c V • (X (d V) - X (d' V))` over `A'`. -/
theorem sum_smul_sub_eq_sum_image {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (A A' : Finset ι) (s d d' r : ι → ι)
    (e c : ι → R) (X : ι → M) (hs : ∀ W ∈ A, s W ∈ A) (hss : ∀ W ∈ A, s (s W) = W)
    (hd : ∀ V ∈ A', d V ∈ A) (hsd : ∀ V ∈ A', s (d V) = d' V)
    (hrd : ∀ V ∈ A', r (d V) = V) (hrd' : ∀ V ∈ A', r (d' V) = V)
    (hdd' : ∀ V ∈ A', d V ≠ d' V)
    (he : ∀ W ∈ A, (∀ V ∈ A', d V ≠ W) → (∀ V ∈ A', d' V ≠ W) → e (s W) = e W)
    (hc : ∀ V ∈ A', e (d V) - e (d' V) = c V) :
    ∑ W ∈ A, e W • (X W - X (s W)) = ∑ V ∈ A', c V • (X (d V) - X (d' V)) := by
  classical
  have hd' : ∀ V ∈ A', d' V ∈ A := fun V hV => hsd V hV ▸ hs _ (hd V hV)
  have hsd' : ∀ V ∈ A', s (d' V) = d V := fun V hV => by rw [← hsd V hV, hss _ (hd V hV)]
  have h1 : ∑ W ∈ A, e W • X (s W) = ∑ W ∈ A, e (s W) • X W :=
    Finset.sum_nbij' s s hs hs hss hss (fun W hW => by rw [hss W hW])
  have h2 : ∑ W ∈ A, e W • (X W - X (s W)) = ∑ W ∈ A, (e W - e (s W)) • X W := by
    simp only [smul_sub, sub_smul, Finset.sum_sub_distrib, h1]
  have hsub : A'.image d ∪ A'.image d' ⊆ A := by
    intro W hW
    rcases Finset.mem_union.1 hW with h | h <;> obtain ⟨V, hV, rfl⟩ := Finset.mem_image.1 h
    exacts [hd V hV, hd' V hV]
  have hdisj : Disjoint (A'.image d) (A'.image d') := by
    rw [Finset.disjoint_left]
    intro W h h'
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨V', hV', hVV'⟩ := Finset.mem_image.1 h'
    have hV'V : V' = V := by rw [← hrd' V' hV', hVV', hrd V hV]
    subst hV'V
    exact hdd' V' hV hVV'.symm
  rw [h2, ← Finset.sum_subset hsub, Finset.sum_union hdisj, Finset.sum_image, Finset.sum_image,
    ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun V hV => ?_
    rw [hsd V hV, hsd' V hV, ← hc V hV, smul_sub, ← neg_sub (e (d V)) (e (d' V)), neg_smul]
    abel
  · intro V hV V' hV' h
    rw [← hrd' V hV, h, hrd' V' hV']
  · intro V hV V' hV' h
    rw [← hrd V hV, h, hrd V' hV']
  · intro W hW hW'
    rw [Finset.mem_union, not_or, Finset.mem_image, Finset.mem_image] at hW'
    rw [he W hW (fun V hV h => hW'.1 ⟨V, hV, h⟩) (fun V hV h => hW'.2 ⟨V, hV, h⟩), sub_self,
      zero_smul]

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]

/-- An arrangement of a word without repetitions, with the letter `x'` removed, that begins with
`z ≠ x` reads `z p x q`, where `x` and `x'` occur neither in `z p` nor in `q`. -/
theorem exists_eq_append_cons_of_perm_erase {ℓ V : List α} {x x' z : α} (hℓ : ℓ.Nodup)
    (hx : x ∈ ℓ) (hxx' : x ≠ x') (hzx : z ≠ x) (hV : V.Perm (ℓ.erase x'))
    (hVz : V.head? = some z) :
    ∃ p q, V = z :: p ++ x :: q ∧ x ∉ z :: p ∧ x ∉ q ∧ x' ∉ z :: p ∧ x' ∉ q := by
  have hVnd : V.Nodup := hV.nodup_iff.2 (hℓ.erase x')
  have hxV : x ∈ V := hV.mem_iff.2 (hℓ.mem_erase_iff.2 ⟨hxx', hx⟩)
  have hx'V : x' ∉ V := fun h => (hℓ.mem_erase_iff.1 (hV.mem_iff.1 h)).1 rfl
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hxV
  cases p with
  | nil =>
    rw [List.nil_append, List.head?_cons, Option.some_inj] at hVz
    exact absurd hVz.symm hzx
  | cons a p =>
    rw [List.cons_append, List.head?_cons, Option.some_inj] at hVz
    subst hVz
    have h1 := (List.nodup_cons.1 (List.nodup_middle.1 hVnd)).1
    rw [List.mem_append, not_or] at h1 hx'V
    exact ⟨p, q, rfl, h1.1, h1.2, hx'V.1, fun h => hx'V.2 (List.mem_cons_of_mem _ h)⟩

/-- An arrangement of a word without repetitions that begins with `z` and in which `x` and `x'`
are consecutive, in one of the two orders `a b`, arises from an arrangement of the word without
`x'` by replacing `x` by `a b`. -/
theorem exists_flatMap_eq_of_infix {ℓ W : List α} {x x' z a b : α} (hℓ : ℓ.Nodup)
    (hW : W.Perm ℓ) (hWz : W.head? = some z) (hzx : z ≠ x) (hzx' : z ≠ x')
    (hab : a = x ∧ b = x' ∨ a = x' ∧ b = x) (h : [a, b] <:+: W) :
    ∃ V : List α, V.Perm (ℓ.erase x') ∧ V.head? = some z ∧
      (V.flatMap fun t => if t = x then [a, b] else [t]) = W := by
  obtain ⟨s, t, rfl⟩ := h
  have hst : s ++ [a, b] ++ t = s ++ a :: b :: t := by
    rw [List.append_assoc]
    rfl
  rw [hst] at hW hWz ⊢
  have hWnd : (s ++ a :: b :: t).Nodup := hW.nodup_iff.2 hℓ
  have h1 := List.nodup_cons.1 (List.nodup_middle.1 hWnd)
  have h2 := List.nodup_cons.1 (List.nodup_middle.1 h1.2)
  have has : a ∉ s := fun h => h1.1 (List.mem_append_left _ h)
  have hat : a ∉ t := fun h => h1.1 (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hbs : b ∉ s := fun h => h2.1 (List.mem_append_left _ h)
  have hbt : b ∉ t := fun h => h2.1 (List.mem_append_right _ h)
  have hne : a ≠ b := fun h => h1.1 (List.mem_append_right _ (h ▸ List.mem_cons_self))
  have hxs : x ∉ s := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hxt : x ∉ t := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hx's : x' ∉ s := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  refine ⟨s ++ x :: t, ?_, ?_, flatMap_pair_append_cons hxs hxt a b⟩
  · have h3 := hW.erase x'
    rw [List.erase_append_right _ hx's] at h3
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rwa [List.erase_cons_tail (by simpa using hne), List.erase_cons_head] at h3
    · rwa [List.erase_cons_head] at h3
  · cases s with
    | nil =>
      rw [List.nil_append, List.head?_cons, Option.some_inj] at hWz
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hWz.symm hzx
      · exact absurd hWz.symm hzx'
    | cons c s => exact hWz

/-- Exchanging two letters `x < x'` that are neighbours in value: the difference of the sums
over the arrangements beginning with a third letter `z` is a sum over the arrangements of the
word without `x'`, in which `x` is doubled to `x x'` and to `x' x`. -/
theorem sum_words_swap (X : List α → M) (ℓ : List α) (hℓ : ℓ.Nodup) {x x' z : α} (hx : x ∈ ℓ)
    (hx' : x' ∈ ℓ) (hxx' : x < x') (hadj : ∀ t ∈ ℓ, ¬(x < t ∧ t < x'))
    (hzx : z ≠ x) (hzx' : z ≠ x') :
    ∑ W ∈ (words ℓ).filter (fun W => W.head? = some z),
        algebraMap ℚ R (eul ℓ.length (des W)) • (X W - X (W.map (Equiv.swap x x'))) =
      ∑ V ∈ (words (ℓ.erase x')).filter (fun V => V.head? = some z),
        algebraMap ℚ R (eul (ℓ.length - 1) (des V)) •
          (X (V.flatMap fun t => if t = x then [x, x'] else [t]) -
            X (V.flatMap fun t => if t = x then [x', x] else [t])) := by
  have hne : x ≠ x' := hxx'.ne
  have key : ∀ V ∈ (words (ℓ.erase x')).filter (fun V => V.head? = some z),
      ∃ p q, V = z :: p ++ x :: q ∧ x ∉ z :: p ∧ x ∉ q ∧ x' ∉ z :: p ∧ x' ∉ q ∧
        (∀ t ∈ z :: p, ¬(x < t ∧ t < x')) ∧ (∀ t ∈ q, ¬(x < t ∧ t < x')) ∧
        (z :: p ++ x :: q).Perm (ℓ.erase x') := by
    intro V hV
    rw [Finset.mem_filter, mem_words] at hV
    obtain ⟨p, q, rfl, h1, h2, h3, h4⟩ :=
      exists_eq_append_cons_of_perm_erase hℓ hx hne hzx hV.1 hV.2
    have h5 : ∀ t ∈ z :: p ++ x :: q, ¬(x < t ∧ t < x') := fun t ht =>
      hadj t (List.mem_of_mem_erase (hV.1.mem_iff.1 ht))
    exact ⟨p, q, rfl, h1, h2, h3, h4, fun t ht => h5 t (List.mem_append_left _ ht),
      fun t ht => h5 t (List.mem_append_right _ (List.mem_cons_of_mem _ ht)), hV.1⟩
  refine sum_smul_sub_eq_sum_image _ _ (List.map (Equiv.swap x x'))
    (fun V => V.flatMap fun t => if t = x then [x, x'] else [t])
    (fun V => V.flatMap fun t => if t = x then [x', x] else [t]) (fun W => W.erase x')
    (fun W => algebraMap ℚ R (eul ℓ.length (des W)))
    (fun V => algebraMap ℚ R (eul (ℓ.length - 1) (des V))) X ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro W hW
    rw [Finset.mem_filter, mem_words] at hW ⊢
    refine ⟨(hW.1.map _).trans (map_swap_perm hℓ hx hx'), ?_⟩
    rw [List.head?_map, hW.2, Option.map_some, Equiv.swap_apply_of_ne_of_ne hzx hzx']
  · intro W _
    rw [List.map_map]
    conv_rhs => rw [← List.map_id W]
    exact List.map_congr_left fun a _ => Equiv.swap_apply_self x x' a
  · intro V hV
    obtain ⟨p, q, rfl, hxp, hxq, hx'p, hx'q, -, -, hperm⟩ := key V hV
    rw [Finset.mem_filter, mem_words]
    simp only [flatMap_pair_append_cons hxp hxq]
    refine ⟨?_, rfl⟩
    have h1 : (z :: p ++ x :: x' :: q).Perm (x' :: (z :: p ++ x :: q)) := by
      have h2 := List.perm_middle (l₁ := z :: p ++ [x]) (a := x') (l₂ := q)
      simpa using h2
    exact (h1.trans (hperm.cons x')).trans (List.perm_cons_erase hx').symm
  · intro V hV
    obtain ⟨p, q, rfl, hxp, hxq, hx'p, hx'q, -, -, -⟩ := key V hV
    simp only [flatMap_pair_append_cons hxp hxq]
    rw [List.map_append, map_swap_of_not_mem hxp hx'p, List.map_cons, List.map_cons,
      map_swap_of_not_mem hxq hx'q, Equiv.swap_apply_left, Equiv.swap_apply_right]
  · intro V hV
    obtain ⟨p, q, rfl, hxp, hxq, hx'p, hx'q, -, -, -⟩ := key V hV
    simp only [flatMap_pair_append_cons hxp hxq]
    rw [List.erase_append_right _ hx'p, List.erase_cons_tail (by simpa using hne),
      List.erase_cons_head]
  · intro V hV
    obtain ⟨p, q, rfl, hxp, hxq, hx'p, hx'q, -, -, -⟩ := key V hV
    simp only [flatMap_pair_append_cons hxp hxq]
    rw [List.erase_append_right _ hx'p, List.erase_cons_head]
  · intro V hV
    obtain ⟨p, q, rfl, hxp, hxq, hx'p, hx'q, -, -, -⟩ := key V hV
    simp only [flatMap_pair_append_cons hxp hxq]
    intro h
    exact hne (List.cons.inj (List.append_cancel_left h)).1
  · intro W hW h1 h2
    rw [Finset.mem_filter, mem_words] at hW
    have hWadj : ∀ t ∈ W, ¬(x < t ∧ t < x') := fun t ht => hadj t (hW.1.mem_iff.1 ht)
    have hA' : ∀ V : List α, V.Perm (ℓ.erase x') → V.head? = some z →
        V ∈ (words (ℓ.erase x')).filter (fun V => V.head? = some z) := fun V hV hVz => by
      rw [Finset.mem_filter, mem_words]
      exact ⟨hV, hVz⟩
    rw [des_map_swap hxx' hWadj]
    · intro h
      obtain ⟨V, hV, hVz, hVW⟩ :=
        exists_flatMap_eq_of_infix hℓ hW.1 hW.2 hzx hzx' (Or.inl ⟨rfl, rfl⟩) h
      exact h1 V (hA' V hV hVz) hVW
    · intro h
      obtain ⟨V, hV, hVz, hVW⟩ :=
        exists_flatMap_eq_of_infix hℓ hW.1 hW.2 hzx hzx' (Or.inr ⟨rfl, rfl⟩) h
      exact h2 V (hA' V hV hVz) hVW
  · intro V hV
    obtain ⟨p, q, rfl, hxp, hxq, hx'p, hx'q, hp, hq, hperm⟩ := key V hV
    simp only [flatMap_pair_append_cons hxp hxq]
    rw [des_append_cons_cons_of_lt hxx' _ hq hxq hx'q,
      des_append_cons_cons_of_gt hxx' _ hp hxp hx'p]
    have hlen := hperm.length_eq
    rw [List.length_erase_of_mem hx'] at hlen
    have hpos : 0 < ℓ.length := List.length_pos_of_mem hx'
    have hdes := des_le_length_sub_one (z :: p ++ x :: q)
    have h2 : 2 ≤ (z :: p ++ x :: q).length := by
      simp only [List.length_append, List.length_cons]
      omega
    obtain ⟨m, hm, hdm⟩ : ∃ m, ℓ.length = m + 2 ∧ des (z :: p ++ x :: q) ≤ m :=
      ⟨(z :: p ++ x :: q).length - 1, by omega, by omega⟩
    rw [hm, ← map_sub, eul_sub_eul_succ hdm]
    rfl

end EulerianWords
