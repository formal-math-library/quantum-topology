/-
Sums of elements given by lists of data in a window.
-/
import Canon.Lemmas.BorderedKnot.Duality.DD.CrossingRules
import Canon.Lemmas.BorderedKnot.Invariance.Trident.Model
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Values of lists of terms

A list of terms of a window stands for the sum of the elements between two states that they give.
Crossings act on such sums, they multiply and differentiate term by term, and a list in which every
term occurs an even number of times stands for zero.  States of a slice can be prescribed in a
window, so sums over generators are sums over their data in the window.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.TridentWindow.extend_crossed`, `BorderedKnot.TridentWindow.extend_crossedPair`: a
  crossing on the values of lists.
* `BorderedKnot.TridentWindow.outValue_mul`, `BorderedKnot.TridentWindow.differential_outValue`:
  products and differentials.
* `BorderedKnot.TridentWindow.outValue_eq_zero_of_isEven`: even lists.
* `BorderedKnot.TridentWindow.exists_patch`: states with prescribed bits.
-/

namespace BorderedKnot.TridentWindow

open DDWindow SliceState SliceAlgebra

variable {m k o w c : ℕ} {S : Finset ℕ} {x y z : IdemState m k}

/-- The lists of terms that are pure between two states of a slice. -/
abbrev IsPureList (o w : ℕ) (S : Finset ℕ) (x y : IdemState m k) (l : Terms) : Prop :=
  ∀ t ∈ l, isPure w (upAt o w S) (bitsAt o w x.1) (bitsAt o w y.1) t.1 t.2 = true

/-- The value of a list of pure terms. -/
theorem outValue_of_isPureList {l : Terms} (hl : IsPureList o w S x y l) :
    outValue (o := o) (w := w) x y S l = (l.map fun r => place o w x y r.1 r.2).sum := by
  rw [outValue, List.filter_eq_self.2 hl]

/-- Filtering the pure terms does not change the value. -/
theorem outValue_filter (x y : IdemState m k) (S : Finset ℕ) (l : Terms) :
    outValue (o := o) (w := w) x y S
        (l.filter fun t => isPure w (upAt o w S) (bitsAt o w x.1) (bitsAt o w y.1) t.1 t.2) =
      outValue (o := o) (w := w) x y S l := by
  rw [outValue, outValue, List.filter_filter]
  simp

/-- The value of a list that is a concatenation of pieces. -/
theorem outValue_flatMap {α : Type*} (x y : IdemState m k) (S : Finset ℕ) (l : List α)
    (f : α → Terms) :
    outValue (o := o) (w := w) x y S (l.flatMap f) =
      (l.map fun a => outValue (o := o) (w := w) x y S (f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, outValue_append, ih, List.map_cons, List.sum_cons]

/-- A list in which every term occurs an even number of times stands for zero. -/
theorem outValue_eq_zero_of_isEven {l : Terms} (hl : IsPureList o w S x y l)
    (he : isEven l = true) : outValue (o := o) (w := w) x y S l = 0 := by
  rw [outValue_of_isPureList hl, Finset.sum_list_map_count]
  refine Finset.sum_eq_zero fun t ht => ?_
  have := List.all_eq_true.1 he t (List.mem_toFinset.1 ht)
  simp only [decide_eq_true_eq] at this
  obtain ⟨j, hj⟩ : Even (l.count t) := by
    rw [Nat.even_iff]
    convert this using 2
  trans (j + j) • place o w x y t.1 t.2
  · congr 1
    rw [← hj]
    simp only [List.count]
    exact List.countP_congr fun a _ => by simp
  · rw [add_nsmul, ZModModule.add_self]

/-- Sums over all generators are sums over the data they have in a window. -/
theorem sum_eq_sum_data {α β M : Type*} [Fintype α] [AddCommMonoid M] (f : α → β) (l : List β)
    (hl : l.Nodup) (F : α → M) (G : β → M) (hinj : ∀ a a', F a ≠ 0 → F a' ≠ 0 → f a = f a' → a = a')
    (hmem : ∀ a, F a ≠ 0 → f a ∈ l) (hval : ∀ a, F a ≠ 0 → F a = G (f a))
    (hzero : ∀ b ∈ l, G b ≠ 0 → ∃ a, f a = b ∧ F a = G b) :
    ∑ a, F a = (l.map G).sum := by
  classical
  rw [← List.sum_toFinset G hl]
  refine Finset.sum_bij_ne_zero (fun a _ _ => f a) (fun a _ ha => List.mem_toFinset.2 (hmem a ha))
    (fun a _ ha a' _ ha' e => hinj a a' ha ha' e) (fun b hb hne => ?_) fun a _ ha => hval a ha
  obtain ⟨a, hab, ha⟩ := hzero b (List.mem_toFinset.1 hb) hne
  exact ⟨a, Finset.mem_univ _, ha ▸ hne, hab⟩

/-- Two states that agree outside a window and have equal bits there are equal. -/
theorem eq_of_bitsAt {u v : Finset ℕ} (h : SameOutside o w u v)
    (hb : bitsAt o w u = bitsAt o w v) : u = v := by
  ext a
  by_cases ha : a < o ∨ o + w < a
  · exact h a ha
  obtain ⟨b, rfl⟩ : ∃ b, a = o + b := ⟨a - o, by omega⟩
  have := congrArg (fun l => bit l b) hb
  simp only [bit_bitsAt, show b ≤ w by omega, true_and, decide_eq_decide] at this
  exact this

/-- States with prescribed bits in a window. -/
theorem exists_patch (x : IdemState m k) (hw : o + w ≤ m) {b : List Bool} (hb : b.length = w + 1)
    (hc : count w (bitsAt o w x.1) 0 = count w b 0) :
    ∃ u : IdemState m k, SameOutside o w x.1 u.1 ∧ bitsAt o w u.1 = b := by
  classical
  set v : Finset ℕ := x.1.filter (fun a => a < o ∨ o + w < a) ∪
    (Finset.Icc o (o + w)).filter (fun a => bit b (a - o) = true) with hv
  have hsame : SameOutside o w x.1 v := fun a ha => by
    simp only [hv, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · exact fun h => Or.inl ⟨h, ha⟩
    · rintro (h | h)
      · exact h.1
      · omega
  have hbits : bitsAt o w v = b := by
    refine List.ext_getElem (by simp [bitsAt, hb]) fun n hn hn' => ?_
    have hn'' : n ≤ w := by omega
    simp [bitsAt, hv, bit, List.getD_eq_getElem?_getD, hn', show decide (w < n) = false by simpa,
      show decide (n ≤ w) = true by simpa]
  have hcard : v.card = k := by
    have e : ∀ u : Finset ℕ, u.card = (u.filter fun a => a < o ∨ o + w < a).card +
        count w (bitsAt o w u) 0 := fun u => by
      rw [count_bitsAt, ← Finset.card_filter_add_card_filter_not (s := u)
        (fun a => a < o ∨ o + w < a)]
      congr 2
      refine Finset.filter_congr fun a _ => ?_
      omega
    have hx := x.card
    rw [e] at hx
    rw [e, hbits, ← hc]
    have : v.filter (fun a => a < o ∨ o + w < a) = x.1.filter fun a => a < o ∨ o + w < a := by
      ext a
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨(hsame a h.2).2 h.1, h.2⟩, fun h => ⟨(hsame a h.2).1 h.1, h.2⟩⟩
    rw [this]
    exact hx
  refine ⟨⟨v, Finset.mem_powersetCard.2 ⟨fun a ha => Finset.mem_range.2 ?_, hcard⟩⟩, hsame, hbits⟩
  simp only [hv, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc] at ha
  rcases ha with ha | ha
  · have := x.le a ha.1
    omega
  · omega

/-- A pure element of a list of pure terms. -/
theorem exists_pure_of_isPure (h : SameOutside o w x.1 y.1) (hw : o + w ≤ m) {T : List ℕ}
    {J : List Bool} (hp : isPure w (upAt o w S) (bitsAt o w x.1) (bitsAt o w y.1) T J = true) :
    ∃ a : PureElement m k S, place o w x y T J = basisElem a ∧ a.left = x ∧ a.right = y ∧
      HasData o w a T J := by
  obtain ⟨-, a, ha, hl, hr, hT, hJ⟩ := place_ne_zero h hw hp
  exact ⟨a, ha, hl, hr, hT, hJ⟩

section Crossing

variable (hc : 1 ≤ c) (hcw : c + 1 ≤ w) (hw : o + w ≤ m)
include hc hcw hw

/-- A crossing on the value of a list of pure terms. -/
theorem extend_crossed (p : Bool) (X Y : CrossingState m k (o + c))
    (hXY : SameOutside o w X.upper.1 Y.upper.1) {l : Terms}
    (hl : IsPureList o w S X.upper Y.upper l) :
    extend (fun a => (crossingOf p m k S (o + c)).op (by cases p <;> exact X) [a]
        (by cases p <;> exact Y)) (outValue (o := o) (w := w) X.upper Y.upper S l) =
      outValue (o := o) (w := w) X.lower Y.lower _ (l.flatMap fun t =>
        if p then oneInput w c X.corner Y.corner t.1 t.2
        else oneInput w c Y.corner X.corner t.1 t.2) := by
  induction l with
  | nil => simp [outValue]
  | cons t l ih =>
    have ht := hl t (List.mem_cons_self ..)
    have hl' : IsPureList o w S X.upper Y.upper l := fun u hu => hl u (List.mem_cons_of_mem _ hu)
    rw [List.flatMap_cons, outValue_append, ← ih hl', outValue_of_isPureList hl,
      outValue_of_isPureList hl', List.map_cons, List.sum_cons, map_add]
    obtain ⟨a, ha, hla, hra, hd⟩ := exists_pure_of_isPure hXY hw ht
    rw [ha, extend_basisElem, crossingOf_op_one S hc hcw hw p X Y hXY hla hra hd]

/-- A crossing on the values of two consecutive lists of pure terms. -/
theorem extend_crossedPair (p : Bool) (X Y : CrossingState m k (o + c))
    (hXY : SameOutside o w X.upper.1 Y.upper.1) (z : IdemState m k)
    (hXz : SameOutside o w X.upper.1 z.1) {l l' : Terms}
    (hl : IsPureList o w S X.upper z l) (hl' : IsPureList o w S z Y.upper l') :
    extend (fun a => extend (fun a' => (crossingOf p m k S (o + c)).op (by cases p <;> exact X)
        [a, a'] (by cases p <;> exact Y)) (outValue (o := o) (w := w) z Y.upper S l'))
        (outValue (o := o) (w := w) X.upper z S l) =
      outValue (o := o) (w := w) X.lower Y.lower _ (l.flatMap fun t => l'.flatMap fun t' =>
        if p then twoInputs w c X.corner Y.corner t.1 t.2 t'.1 t'.2
        else twoInputs w c Y.corner X.corner t'.1 t'.2 t.1 t.2) := by
  have hzY : SameOutside o w z.1 Y.upper.1 := fun a ha => (hXz a ha).symm.trans (hXY a ha)
  induction l with
  | nil => simp [outValue]
  | cons t l ih =>
    have ht := hl t (List.mem_cons_self ..)
    have hlt : IsPureList o w S X.upper z l := fun u hu => hl u (List.mem_cons_of_mem _ hu)
    rw [List.flatMap_cons, outValue_append, ← ih hlt, outValue_of_isPureList hl,
      outValue_of_isPureList hlt, List.map_cons, List.sum_cons, map_add]
    refine congrArg (· + _) ?_
    obtain ⟨a, ha, hla, hra, hd⟩ := exists_pure_of_isPure hXz hw ht
    rw [ha, extend_basisElem, outValue_flatMap, outValue_of_isPureList hl', map_list_sum,
      List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t' ht' => ?_)
    obtain ⟨a', ha', hla', hra', hd'⟩ := exists_pure_of_isPure hzY hw (hl' t' ht')
    rw [Function.comp_apply, ha', extend_basisElem,
      crossingOf_op_two S hc hcw hw p X Y hXY hla (hra.trans hla'.symm) hra' hd hd']

end Crossing

/-- Values multiply term by term. -/
theorem outValue_mul (hw : o + w ≤ m) (hxy : SameOutside o w x.1 y.1)
    (hyz : SameOutside o w y.1 z.1) {l l' : Terms} (hl : IsPureList o w S x y l)
    (hl' : IsPureList o w S y z l') :
    outValue (o := o) (w := w) x y S l * outValue (o := o) (w := w) y z S l' =
      outValue (o := o) (w := w) x z S (l.flatMap fun t => l'.flatMap fun t' =>
        if disjointGens w t.2 t'.2 then [(addWt w t.1 t'.1, unionGens w t.2 t'.2)] else []) := by
  have hxz : SameOutside o w x.1 z.1 := fun a ha => (hxy a ha).trans (hyz a ha)
  rw [outValue_of_isPureList hl, outValue_of_isPureList hl', outValue_flatMap,
    ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  rw [outValue_flatMap, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t' ht' => ?_)
  obtain ⟨hd, -⟩ := place_ne_zero hxy hw (hl t ht)
  obtain ⟨hd', -⟩ := place_ne_zero hyz hw (hl' t' ht')
  rw [place_mul_place hd hd']
  by_cases hj : disjointGens w t.2 t'.2 = true
  · rw [if_pos hj, if_pos hj]
    have hsum : IsData S x z (spreadWt o w (addWt w t.1 t'.1))
        (spreadGens o w (unionGens w t.2 t'.2)) := by
      rw [spreadGens_unionGens, funext (spreadWt_addWt t.1 t'.1)]
      exact hd.add hd'
    by_cases hp : isPure w (upAt o w S) (bitsAt o w x.1) (bitsAt o w z.1)
        (addWt w t.1 t'.1) (unionGens w t.2 t'.2) = true
    · simp [outValue, hp]
    · rw [place_eq_zero hxz hw hsum (Bool.eq_false_iff.2 hp)]
      simp [outValue, hp]
  · simp [hj, outValue]

/-- Values differentiate term by term. -/
theorem differential_outValue (hw : o + w ≤ m) (hxy : SameOutside o w x.1 y.1) {l : Terms}
    (hl : IsPureList o w S x y l) :
    differential (outValue (o := o) (w := w) x y S l) =
      outValue (o := o) (w := w) x y S (l.flatMap fun t => (List.range w).flatMap fun r =>
        if genAt t.2 (r + 1) then
          [(t.1, (List.range w).map fun j => decide (j ≠ r) && genAt t.2 (j + 1))]
        else []) := by
  classical
  rw [outValue_of_isPureList hl, map_list_sum, List.map_map, outValue_flatMap]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  obtain ⟨hd, -⟩ := place_ne_zero hxy hw (hl t ht)
  rw [Function.comp_apply, place, hd.differential_elemOf, outValue_flatMap]
  have himage : spreadGens o w t.2 =
      ((Finset.range w).filter fun s => genAt t.2 (s + 1)).image (o + · + 1) := by
    ext a
    simp only [mem_spreadGens, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨a - o - 1, ⟨by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩, by omega⟩
    · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
      exact ⟨by omega, by omega, by rwa [show o + s + 1 - o = s + 1 by omega]⟩
  rw [himage, Finset.sum_image (fun a _ b _ e => by simpa using e), Finset.sum_filter,
    ← himage, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  rw [List.mem_range] at hr
  split_ifs with hg
  swap
  · rfl
  have herase : spreadGens o w ((List.range w).map fun j => decide (j ≠ r) && genAt t.2 (j + 1)) =
      (spreadGens o w t.2).erase (o + r + 1) := by
    ext a
    simp only [Finset.mem_erase, mem_spreadGens]
    by_cases ha : o < a ∧ a ≤ o + w
    · rw [genAt_map_range _ (by omega) (by omega), Nat.sub_add_cancel (by omega)]
      simp only [ha.1, ha.2, true_and, Bool.and_eq_true, decide_eq_true_eq]
      exact and_congr_left' (by omega)
    · exact ⟨fun e => absurd ⟨e.1, e.2.1⟩ ha, fun e => absurd ⟨e.2.1, e.2.2.1⟩ ha⟩
  have he : IsData S x y (spreadWt o w t.1) ((spreadGens o w t.2).erase (o + r + 1)) :=
    ⟨fun a => le_trans (by
      gcongr
      split_ifs with e1 e2 <;> first | omega | exact absurd (Finset.mem_of_mem_erase e1) e2)
      (hd.min_le a), hd.parity, hd.support, (Finset.erase_subset _ _).trans hd.gens_subset⟩
  rw [← herase] at he ⊢
  set J := (List.range w).map fun j => decide (j ≠ r) && genAt t.2 (j + 1)
  by_cases hp : isPure w (upAt o w S) (bitsAt o w x.1) (bitsAt o w y.1) t.1 J = true
  · simp [outValue, hp, place]
  · rw [← place, place_eq_zero hxy hw he (Bool.eq_false_iff.2 hp)]
    simp [outValue, hp]

end BorderedKnot.TridentWindow
