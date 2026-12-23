/-
The alternating cochain of signed labels.
-/
import Canon.Lemmas.Analysis.OddCompactField.Chain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

/-!
# The alternating cochain

A multiset of signed labels is alternating from the sign `b` when its indices are distinct and,
read in increasing order of the index, the signs alternate starting with `b`.  If no two labels of
a nonempty multiset are opposite, the number of ways of deleting one label to leave a multiset
alternating from `b` is, modulo two, the number of signs from which the multiset itself
alternates.  This is the combinatorial form of Tucker's and Fan's lemmas.
-/

open Finsupp

noncomputable section

namespace OddCompactField

variable {ι : Type*} [LinearOrder ι]

/-- The signs of the labels, in increasing order of the index, alternate starting with `b`. -/
def IsAlternating (b : Bool) (S : Finset (ι × Bool)) : Prop :=
  ∀ p ∈ S, p.2 = if Even (S.filter fun q => q.1 < p.1).card then b else !b

open Classical in
/-- One if the indices are distinct and the signs alternate starting with `b`, zero otherwise. -/
def altValue (b : Bool) (m : Multiset (ι × Bool)) : ZMod 2 :=
  if (m.map Prod.fst).Nodup ∧ IsAlternating b m.toFinset then 1 else 0

/-- The alternating value of an empty multiset is one. -/
theorem altValue_zero (b : Bool) : altValue (ι := ι) b 0 = 1 := by
  simp [altValue, IsAlternating]

/-- Alternation after adding a label of largest index. -/
theorem isAlternating_insert {b : Bool} {T : Finset (ι × Bool)} {p : ι × Bool}
    (hp : ∀ q ∈ T, q.1 < p.1) :
    IsAlternating b (insert p T) ↔
      IsAlternating b T ∧ p.2 = if Even T.card then b else !b := by
  classical
  have hpT : p ∉ T := fun h => lt_irrefl _ (hp p h)
  have hrank : ∀ q ∈ T, ((insert p T).filter fun r => r.1 < q.1) = T.filter fun r => r.1 < q.1 :=
    fun q hq => by rw [Finset.filter_insert, if_neg (not_lt.2 (hp q hq).le)]
  have htop : ((insert p T).filter fun r => r.1 < p.1) = T := by
    rw [Finset.filter_insert, if_neg (lt_irrefl _), Finset.filter_eq_self.2 hp]
  constructor
  · intro h
    refine ⟨fun q hq => ?_, ?_⟩
    · rw [h q (Finset.mem_insert_of_mem hq), hrank q hq]
    · rw [h p (Finset.mem_insert_self _ _), htop]
  · rintro ⟨h, htop'⟩ q hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · rw [htop, htop']
    · rw [hrank q hq, h q hq]

open Classical in
/-- The two signs from which a finite set with distinct indices can alternate account, modulo two,
for all ways of deleting one label to leave a set alternating from `b`. -/
theorem sum_isAlternating_erase (b : Bool) (S : Finset (ι × Bool))
    (hinj : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q) (hne : S.Nonempty) :
    ∑ p ∈ S, (if IsAlternating b (S.erase p) then (1 : ZMod 2) else 0) =
      (if IsAlternating b S then 1 else 0) + (if IsAlternating (!b) S then 1 else 0) := by
  induction S using Finset.strongInduction with
  | _ S ih => ?_
  obtain ⟨p, hp, hmax⟩ := S.exists_max_image Prod.fst hne
  obtain ⟨T, hpT, rfl⟩ : ∃ T, p ∉ T ∧ S = insert p T :=
    ⟨S.erase p, Finset.notMem_erase p S, (Finset.insert_erase hp).symm⟩
  have hlt : ∀ q ∈ T, q.1 < p.1 := fun q hq =>
    lt_of_le_of_ne (hmax q (Finset.mem_insert_of_mem hq)) fun h =>
      hpT (hinj q (Finset.mem_insert_of_mem hq) p hp h ▸ hq)
  rw [Finset.sum_insert hpT, Finset.erase_insert hpT, isAlternating_insert hlt,
    isAlternating_insert hlt]
  have hrest : ∀ q ∈ T, (if IsAlternating b ((insert p T).erase q) then (1 : ZMod 2) else 0) =
      if p.2 = (if Even T.card then !b else b) then
        (if IsAlternating b (T.erase q) then 1 else 0) else 0 := by
    intro q hq
    have hpq : p ≠ q := fun h => lt_irrefl _ (h ▸ hlt q hq : q.1 < q.1)
    rw [Finset.erase_insert_of_ne hpq,
      isAlternating_insert fun r hr => hlt r (Finset.mem_of_mem_erase hr)]
    have hcard : T.card = (T.erase q).card + 1 := (Finset.card_erase_add_one hq).symm
    rw [hcard]
    rcases Nat.even_or_odd (T.erase q).card with he | ho
    · simp only [he, if_true, Nat.even_add_one, not_true_eq_false, if_false]
      by_cases h : p.2 = b <;> simp [h]
    · simp only [Nat.not_even_iff_odd.2 ho, if_false, Nat.even_add_one, not_false_eq_true, if_true]
      by_cases h : p.2 = !b <;> simp [h]
  rw [Finset.sum_congr rfl hrest]
  by_cases hTne : T.Nonempty
  · have ih' := ih T (Finset.ssubset_insert hpT)
      (fun x hx y hy => hinj x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)) hTne
    by_cases hev : Even T.card <;> cases hb : b <;> cases hp2 : p.2 <;>
      simp [hev, hb] at ih' ⊢ <;> try rw [ih']
    all_goals
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · rw [Finset.not_nonempty_iff_eq_empty] at hTne
    cases b <;> cases hp2 : p.2 <;> simp [hTne, IsAlternating]

/-- Deleting labels one at a time: the alternating values of the deletions sum to those of the
whole, when no two labels are opposite. -/
theorem sum_altValue_erase (b : Bool) {m : Multiset (ι × Bool)}
    (hm : ∀ p ∈ m, ∀ q ∈ m, p.1 = q.1 → p = q) (hne : m ≠ 0) :
    (m.map fun a => altValue b (m.erase a)).sum = altValue b m + altValue (!b) m := by
  classical
  by_cases hnd : (m.map Prod.fst).Nodup
  · have hmn : m.Nodup := Multiset.Nodup.of_map _ hnd
    obtain ⟨S, rfl⟩ : ∃ S : Finset (ι × Bool), S.val = m := ⟨⟨m, hmn⟩, rfl⟩
    have hrw : ∀ a, altValue b (S.val.erase a) =
        if IsAlternating b (S.erase a) then 1 else 0 := fun a => by
      rw [altValue, ← Finset.erase_val, Finset.val_toFinset]
      have : ((S.erase a).val.map Prod.fst).Nodup :=
        Multiset.nodup_of_le (Multiset.map_le_map (Multiset.erase_le a S.val)) hnd
      simp only [this, true_and]
    rw [Multiset.map_congr rfl fun a _ => hrw a]
    simp only [altValue, hnd, true_and, Finset.val_toFinset]
    exact sum_isAlternating_erase b S hm (Finset.nonempty_iff_ne_empty.2 fun h => hne (by simp [h]))
  · obtain ⟨a, r, rfl⟩ : ∃ a r, m = a ::ₘ a ::ₘ r := by
      obtain ⟨a, ha⟩ : ∃ a, 2 ≤ m.count a := by
        by_contra h
        simp only [not_exists, not_le] at h
        have hmn : m.Nodup := Multiset.nodup_iff_count_le_one.2 fun a => Nat.lt_succ_iff.1 (h a)
        exact hnd (hmn.map_on hm)
      have h1 : a ∈ m := Multiset.count_pos.1 (by omega)
      obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem h1
      rw [Multiset.count_cons_self] at ha
      obtain ⟨r', rfl⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.1 (show 0 < r.count a by
        omega))
      exact ⟨a, r', rfl⟩
    have hdup : ∀ c x, altValue c (a ::ₘ a ::ₘ x) = 0 := fun c x => by simp [altValue]
    rw [hdup, hdup, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
      Multiset.erase_cons_head, ← add_assoc, CharTwo.add_self_eq_zero, zero_add, add_zero]
    refine Multiset.sum_eq_zero fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    by_cases hya : y = a
    · subst hya
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hy
      rw [Multiset.erase_cons_head]
      exact hdup b t
    · rw [Multiset.erase_cons_tail _ (Ne.symm hya), Multiset.erase_cons_tail _ (Ne.symm hya)]
      exact hdup b _

/-- The sum of a function of the multisets of entries over the boundary of a list. -/
theorem linearCombination_bdryList {V : Type*} [DecidableEq V] (g : Multiset V → ZMod 2)
    (l : List V) :
    linearCombination (ZMod 2) (fun l' : List V => g (l' : Multiset V)) (bdryList l) =
      ((l : Multiset V).map fun a => g ((l : Multiset V).erase a)).sum := by
  induction l generalizing g with
  | nil => simp [bdryList]
  | cons a l ih =>
    have hcone : ∀ X : Chain V,
        linearCombination (ZMod 2) (fun l' : List V => g (l' : Multiset V)) (cone a X) =
        linearCombination (ZMod 2) (fun l' : List V => g (a ::ₘ (l' : Multiset V))) X := fun X => by
      induction X using Finsupp.induction_linear with
      | zero => simp
      | add X Y hX hY => simp only [map_add, hX, hY]
      | single l c => simp
    rw [bdryList, map_add, linearCombination_single, one_smul, hcone,
      ih (fun x => g (a ::ₘ x)), ← Multiset.cons_coe, Multiset.map_cons, Multiset.sum_cons,
      Multiset.erase_cons_head]
    congr 2
    refine Multiset.map_congr rfl fun x hx => ?_
    by_cases hxa : x = a
    · subst hxa
      rw [Multiset.erase_cons_head, Multiset.cons_erase hx]
    · rw [Multiset.erase_cons_tail _ (Ne.symm hxa)]

end OddCompactField
