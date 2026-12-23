/-
Finitely many nodes on a line, paired from below.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pieces of a line

An even number of nodes on a line bound pieces: the lowest two, the next two and so on. A weight
mod 2 on the nodes is the same at the two nodes of each piece exactly when the sums of the weights
below a node vanish wherever the number of nodes below is even.

## Main definitions

* `SmithConjecture.Exchange.rankBelow`, `SmithConjecture.Exchange.pairUp`: pieces.

## Main results

* `SmithConjecture.Exchange.sum_below_node`, `SmithConjecture.Exchange.pairUp_invariant_iff`:
  weights.
* `SmithConjecture.Exchange.sum_abs_pairUp`: the total length of the pieces.
-/

open Finset

noncomputable section

namespace SmithConjecture.Exchange

variable {α : Type*} {N : Finset α} {key : α → ℝ} {n m : α} {a : ℝ}

/-- The number of nodes below a height. -/
def rankBelow (N : Finset α) (key : α → ℝ) (a : ℝ) : ℕ := {m ∈ N | key m < a}.card

/-- The other node of the piece of a node. -/
def pairUp (N : Finset α) (key : α → ℝ) (n : α) : α :=
  if h : ∃ m ∈ N, rankBelow N key (key m) =
      if Even (rankBelow N key (key n)) then rankBelow N key (key n) + 1
      else rankBelow N key (key n) - 1
  then h.choose else n

/-- Ranks are below the number of nodes. -/
theorem rankBelow_lt (hn : n ∈ N) : rankBelow N key (key n) < N.card :=
  Finset.card_lt_card (Finset.filter_ssubset.2 ⟨n, hn, lt_irrefl _⟩)

/-- The number below is monotone. -/
theorem rankBelow_mono {b : ℝ} (h : a ≤ b) : rankBelow N key a ≤ rankBelow N key b :=
  Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ hm => hm.trans_le h)

/-- A node is below exactly when its rank is. -/
theorem lt_iff_rankBelow_lt (hn : n ∈ N) :
    key n < a ↔ rankBelow N key (key n) < rankBelow N key a := by
  refine ⟨fun h => Finset.card_lt_card (Finset.ssubset_iff_of_subset
    (Finset.monotone_filter_right _ fun _ _ hm => hm.trans h) |>.2
      ⟨n, Finset.mem_filter.2 ⟨hn, h⟩, fun hm => (Finset.mem_filter.1 hm).2.false⟩), fun h => ?_⟩
  by_contra hle
  exact h.not_ge (rankBelow_mono (not_lt.1 hle))

/-- Nodes have different ranks. -/
theorem rankBelow_injOn (hkey : Set.InjOn key N) :
    Set.InjOn (fun n => rankBelow N key (key n)) N := fun x hx y hy h => by
  rcases lt_trichotomy (key x) (key y) with hl | hl | hl
  · exact absurd h ((lt_iff_rankBelow_lt hx).1 hl).ne
  · exact hkey hx hy hl
  · exact absurd h ((lt_iff_rankBelow_lt hy).1 hl).ne'

/-- Every rank is taken. -/
theorem exists_rankBelow_eq (hkey : Set.InjOn key N) {r : ℕ} (hr : r < N.card) :
    ∃ n ∈ N, rankBelow N key (key n) = r := by
  classical
  have h : N.image (fun n => rankBelow N key (key n)) = Finset.range N.card :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.2 fun n hn => Finset.mem_range.2 (rankBelow_lt hn))
      (by rw [Finset.card_range, Finset.card_image_of_injOn (rankBelow_injOn hkey)])
  have hmem := Finset.mem_range.2 hr
  rw [← h] at hmem
  simpa using hmem

/-- The other node: its rank is the neighbour in the piece. -/
theorem pairUp_spec (hkey : Set.InjOn key N) (heven : Even N.card) (hn : n ∈ N) :
    pairUp N key n ∈ N ∧ rankBelow N key (key (pairUp N key n)) =
      if Even (rankBelow N key (key n)) then rankBelow N key (key n) + 1
      else rankBelow N key (key n) - 1 := by
  have hlt := rankBelow_lt (key := key) hn
  have h : ∃ m ∈ N, rankBelow N key (key m) =
      if Even (rankBelow N key (key n)) then rankBelow N key (key n) + 1
      else rankBelow N key (key n) - 1 := exists_rankBelow_eq hkey (by
    split_ifs with he
    · obtain ⟨j, hj⟩ := heven
      obtain ⟨i, hi⟩ := he
      omega
    · omega)
  rw [pairUp, dif_pos h]
  exact h.choose_spec

/-- Pairing is an involution without fixed points. -/
theorem pairUp_pairUp (hkey : Set.InjOn key N) (heven : Even N.card) (hn : n ∈ N) :
    pairUp N key (pairUp N key n) = n ∧ pairUp N key n ≠ n := by
  obtain ⟨hm, hr⟩ := pairUp_spec hkey heven hn
  obtain ⟨hm', hr'⟩ := pairUp_spec hkey heven hm
  refine ⟨rankBelow_injOn hkey hm' hn ?_, fun e => ?_⟩
  · dsimp only
    rw [hr', hr]
    by_cases he : Even (rankBelow N key (key n))
    · simp [he, Nat.even_add_one]
    · obtain ⟨i, hi⟩ := Nat.not_even_iff_odd.1 he
      have : Even (rankBelow N key (key n) - 1) := ⟨i, by omega⟩
      simp only [if_neg he, if_pos this]
      omega
  · rw [e] at hr
    split_ifs at hr with he
    · omega
    · obtain ⟨i, hi⟩ := Nat.not_even_iff_odd.1 he
      omega

/-- The lower node of a piece has even rank, and the height of any point strictly inside the
piece has odd rank and is no node. -/
theorem between_spec (hkey : Set.InjOn key N) (heven : Even N.card) (hn : n ∈ N)
    (h : a ∈ Set.Ioo (key n) (key (pairUp N key n))) :
    rankBelow N key a = rankBelow N key (key n) + 1 ∧ Even (rankBelow N key (key n)) ∧
      ∀ x ∈ N, key x ≠ a := by
  obtain ⟨hm, hr⟩ := pairUp_spec hkey heven hn
  have h₁ := (lt_iff_rankBelow_lt hn).1 h.1
  have h₂ := rankBelow_mono (N := N) (key := key) h.2.le
  have he : Even (rankBelow N key (key n)) := by
    by_contra he
    rw [if_neg he] at hr
    omega
  rw [if_pos he] at hr
  refine ⟨by omega, he, fun x hx e => ?_⟩
  subst e
  have := (lt_iff_rankBelow_lt hx).1 h.2
  omega

/-- Weights below an even number of nodes cancel, for weights equal on pieces. -/
theorem sum_below (hkey : Set.InjOn key N) (heven : Even N.card) (W : α → ZMod 2)
    (hW : ∀ x ∈ N, W (pairUp N key x) = W x) :
    ∀ b, Even b → ∑ x ∈ N with rankBelow N key (key x) < b, W x = 0 := by
  intro b hb
  refine Finset.sum_involution (fun x _ => pairUp N key x) (fun x hx => ?_) (fun x hx _ => ?_)
    (fun x hx => ?_) fun x hx => ?_
  · rw [hW x (Finset.mem_filter.1 hx).1]
    exact CharTwo.add_self_eq_zero _
  · exact (pairUp_pairUp hkey heven (Finset.mem_filter.1 hx).1).2
  · obtain ⟨hx, hlt⟩ := Finset.mem_filter.1 hx
    obtain ⟨hm, hr⟩ := pairUp_spec hkey heven hx
    refine Finset.mem_filter.2 ⟨hm, ?_⟩
    rw [hr]
    split_ifs with he
    · obtain ⟨i, hi⟩ := hb
      obtain ⟨j, hj⟩ := he
      omega
    · omega
  · exact (pairUp_pairUp hkey heven (Finset.mem_filter.1 hx).1).1

/-- The weights below a height at an even rank cancel. -/
theorem sum_below_even (hkey : Set.InjOn key N) (heven : Even N.card) (W : α → ZMod 2)
    (hW : ∀ x ∈ N, W (pairUp N key x) = W x) (ha : Even (rankBelow N key a)) :
    ∑ x ∈ N with key x < a, W x = 0 := by
  rw [Finset.filter_congr fun x hx => lt_iff_rankBelow_lt hx]
  exact sum_below hkey heven W hW _ ha

/-- All weights cancel. -/
theorem sum_all (hkey : Set.InjOn key N) (heven : Even N.card) (W : α → ZMod 2)
    (hW : ∀ x ∈ N, W (pairUp N key x) = W x) : ∑ x ∈ N, W x = 0 := by
  have h := sum_below hkey heven W hW _ heven
  rwa [Finset.filter_true_of_mem fun x hx => rankBelow_lt hx] at h

/-- The weights below a node: nothing at a lower node, its own weight at an upper one. -/
theorem sum_below_node (hkey : Set.InjOn key N) (heven : Even N.card) (W : α → ZMod 2)
    (hW : ∀ x ∈ N, W (pairUp N key x) = W x) (hn : n ∈ N) :
    ∑ x ∈ N with key x < key n, W x = if Even (rankBelow N key (key n)) then 0 else W n := by
  classical
  by_cases he : Even (rankBelow N key (key n))
  · rw [if_pos he, sum_below_even hkey heven W hW he]
  rw [if_neg he]
  obtain ⟨hm, hr⟩ := pairUp_spec hkey heven hn
  rw [if_neg he] at hr
  obtain ⟨i, hi⟩ := Nat.not_even_iff_odd.1 he
  have hlt : key (pairUp N key n) < key n := (lt_iff_rankBelow_lt hm).2 (by omega)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.2 ⟨hm, hlt⟩), hW n hn]
  refine add_eq_left.2 ?_
  rw [← sum_below hkey heven W hW (2 * i) ⟨i, by omega⟩]
  refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
  simp only [Finset.mem_erase, Finset.mem_filter]
  constructor
  · rintro ⟨hne, hx, hxn⟩
    refine ⟨hx, ?_⟩
    have h₁ := (lt_iff_rankBelow_lt hx).1 hxn
    have h₂ : rankBelow N key (key x) ≠ rankBelow N key (key (pairUp N key n)) := fun e =>
      hne (rankBelow_injOn hkey hx hm e)
    omega
  · rintro ⟨hx, hlt'⟩
    exact ⟨fun e => by subst e; omega, hx, (lt_iff_rankBelow_lt hx).2 (by omega)⟩

/-- **Weights equal on pieces** are those whose sums below even ranks vanish. -/
theorem pairUp_invariant_iff (hkey : Set.InjOn key N) (heven : Even N.card) (W : α → ZMod 2) :
    (∀ x ∈ N, W (pairUp N key x) = W x) ↔
      ((∀ x ∈ N, Even (rankBelow N key (key x)) → ∑ y ∈ N with key y < key x, W y = 0) ∧
        ∑ y ∈ N, W y = 0) := by
  refine ⟨fun h => ⟨fun x _ he => sum_below_even hkey heven W h he, sum_all hkey heven W h⟩,
    fun ⟨hW, htot⟩ => ?_⟩
  classical
  -- it is enough to treat lower nodes
  suffices low : ∀ x ∈ N, Even (rankBelow N key (key x)) → W (pairUp N key x) = W x by
    intro x hx
    by_cases he : Even (rankBelow N key (key x))
    · exact low x hx he
    · obtain ⟨hm, hr⟩ := pairUp_spec hkey heven hx
      rw [if_neg he] at hr
      obtain ⟨i, hi⟩ := Nat.not_even_iff_odd.1 he
      have h' := low _ hm ⟨i, by omega⟩
      rw [(pairUp_pairUp hkey heven hx).1] at h'
      exact h'.symm
  intro x hx he
  obtain ⟨hm, hr⟩ := pairUp_spec hkey heven hx
  rw [if_pos he] at hr
  set p := pairUp N key x
  have hupto : ∑ y ∈ N with rankBelow N key (key y) < rankBelow N key (key x) + 2, W y = 0 := by
    rcases (show rankBelow N key (key x) + 2 ≤ N.card by
        obtain ⟨i, hi⟩ := he
        obtain ⟨j, hj⟩ := heven
        have := rankBelow_lt (key := key) hx
        omega).lt_or_eq with hlt | heq
    · obtain ⟨y, hy, hy'⟩ := exists_rankBelow_eq hkey hlt
      rw [← hW y hy (hy' ▸ he.add (by decide)),
        Finset.filter_congr fun z hz => lt_iff_rankBelow_lt hz, hy']
    · rw [heq, Finset.filter_true_of_mem fun y hy => rankBelow_lt hy]
      exact htot
  have hxp : x ≠ p := fun e => by rw [← e] at hr; omega
  have hbelow := hW x hx he
  have hsplit : {y ∈ N | rankBelow N key (key y) < rankBelow N key (key x) + 2} =
      insert x (insert p {y ∈ N | key y < key x}) := by
    ext y
    simp only [Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro ⟨hy, hlt⟩
      by_cases hyx : y = x
      · exact Or.inl hyx
      by_cases hyp : y = p
      · exact Or.inr (Or.inl hyp)
      refine Or.inr (Or.inr ⟨hy, (lt_iff_rankBelow_lt hy).2 ?_⟩)
      have h₁ : rankBelow N key (key y) ≠ rankBelow N key (key x) := fun e =>
        hyx (rankBelow_injOn hkey hy hx e)
      have h₂ : rankBelow N key (key y) ≠ rankBelow N key (key p) := fun e =>
        hyp (rankBelow_injOn hkey hy hm e)
      omega
    · rintro (rfl | rfl | ⟨hy, hlt⟩)
      · exact ⟨hx, by omega⟩
      · exact ⟨hm, by omega⟩
      · exact ⟨hy, by have := (lt_iff_rankBelow_lt hy).1 hlt; omega⟩
  have hpx : p ∉ {y ∈ N | key y < key x} := fun h => by
    have := (lt_iff_rankBelow_lt hm).1 (Finset.mem_filter.1 h).2
    omega
  rw [hsplit, Finset.sum_insert (by simp [hxp]), Finset.sum_insert hpx, hbelow, add_zero] at hupto
  exact (CharTwo.add_eq_zero.1 hupto).symm

/-- **The total length of the pieces**, each counted from both its nodes. -/
theorem sum_abs_pairUp (hkey : Set.InjOn key N) (heven : Even N.card) :
    ∑ x ∈ N, |key (pairUp N key x) - key x| =
      2 * ∑ x ∈ N, if Even (rankBelow N key (key x)) then -key x else key x := by
  set σ := fun x => if Even (rankBelow N key (key x)) then -key x else key x
  have hterm : ∀ x ∈ N, |key (pairUp N key x) - key x| = σ x + σ (pairUp N key x) := by
    intro x hx
    obtain ⟨hm, hr⟩ := pairUp_spec hkey heven hx
    simp only [σ, hr]
    by_cases he : Even (rankBelow N key (key x))
    · rw [if_pos he] at hr
      have hl : key x < key (pairUp N key x) := (lt_iff_rankBelow_lt hx).2 (by omega)
      simp only [he, if_true, Nat.even_add_one, not_true, if_false]
      rw [abs_of_pos (by linarith)]
      ring
    · rw [if_neg he] at hr
      obtain ⟨i, hi⟩ := Nat.not_even_iff_odd.1 he
      have hl : key (pairUp N key x) < key x := (lt_iff_rankBelow_lt hm).2 (by omega)
      simp only [he, if_false, show Even (rankBelow N key (key x) - 1) from ⟨i, by omega⟩, if_true]
      rw [abs_of_neg (by linarith)]
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, two_mul]
  congr 1
  exact Finset.sum_nbij' (pairUp N key) (pairUp N key)
    (fun x hx => (pairUp_spec hkey heven hx).1) (fun x hx => (pairUp_spec hkey heven hx).1)
    (fun x hx => (pairUp_pairUp hkey heven hx).1) (fun x hx => (pairUp_pairUp hkey heven hx).1)
    fun x hx => rfl

end SmithConjecture.Exchange
