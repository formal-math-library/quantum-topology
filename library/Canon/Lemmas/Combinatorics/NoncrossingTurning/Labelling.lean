/-
Noncrossing partitions and their labellings by least representatives.
-/
import Canon.Lemmas.Combinatorics.NoncrossingRank
import Canon.Lemmas.Combinatorics.NoncrossingTurning.Table
import Mathlib.Data.Finset.Max

/-!
# Labellings by least representatives

Every noncrossing partition has one of the listed labellings, a labelling that passes the test
represents a partition, and the rank is read off the labelling.

## Main results

* `NoncrossingPartition.Turning.exists_represents`: the list is complete.
* `NoncrossingPartition.Turning.exists_of_isLabelling`: a passing labelling gives a partition.
* `NoncrossingPartition.Turning.rankOf_eq`: the rank.
-/

open Finset

namespace NoncrossingPartition.Turning

variable {n : ℕ}

/-- The labelling gives the partition by least representatives. -/
structure Represents (l : List ℕ) (p : NoncrossingPartition n) : Prop where
  lab_le : ∀ x : Fin n, lab l x ≤ x
  lab_lab : ∀ x : Fin n, lab l (lab l x) = lab l x
  iff : ∀ x y : Fin n, lab l x = lab l y ↔ p.1 x y

/-- One labelling represents one partition. -/
theorem Represents.unique {l : List ℕ} {p q : NoncrossingPartition n} (hp : Represents l p)
    (hq : Represents l q) : p = q :=
  Subtype.ext <| Setoid.ext fun x y => (hp.iff x y).symm.trans (hq.iff x y)

open Classical in
/-- The least point of the block. -/
noncomputable def leastRep (p : NoncrossingPartition n) (x : ℕ) : ℕ :=
  if h : x < n then
    ((Finset.univ.filter fun z => p.1 ⟨x, h⟩ z).min'
      ⟨⟨x, h⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, p.1.refl _⟩⟩).val
  else 0

theorem leastRep_spec (p : NoncrossingPartition n) :
    (∀ x : Fin n, leastRep p x ≤ x) ∧
      (∀ x : Fin n, ∃ z : Fin n, z.val = leastRep p x ∧ p.1 x z) ∧
        ∀ x y : Fin n, leastRep p x = leastRep p y ↔ p.1 x y := by
  classical
  have hle : ∀ x : Fin n, leastRep p x ≤ x := fun x => by
    rw [leastRep, dif_pos x.2]
    exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, p.1.refl x⟩)
  have hmem : ∀ x : Fin n, ∃ z : Fin n, z.val = leastRep p x ∧ p.1 x z := fun x => by
    rw [leastRep, dif_pos x.2]
    exact ⟨_, rfl, (Finset.mem_filter.1 (Finset.min'_mem _ _)).2⟩
  refine ⟨hle, hmem, fun x y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨z, hz, hxz⟩ := hmem x
    obtain ⟨z', hz', hyz⟩ := hmem y
    obtain rfl : z = z' := Fin.ext (by rw [hz, hz', h])
    exact p.1.trans hxz (p.1.symm hyz)
  · rw [leastRep, leastRep, dif_pos x.2, dif_pos y.2]
    congr 2
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨p.1.trans (p.1.symm h), p.1.trans h⟩

theorem lab_map_leastRep (p : NoncrossingPartition n) {k x : ℕ} (hx : x < k) :
    lab ((List.range k).map (leastRep p)) x = leastRep p x := by
  simp [lab, hx]

/-- Every partition has its labelling among those listed. -/
theorem map_leastRep_mem_labellings (p : NoncrossingPartition n) :
    ∀ k ≤ n, (List.range k).map (leastRep p) ∈ labellings k
  | 0, _ => by simp [labellings]
  | k + 1, hk => by
    obtain ⟨hle, hmem, hiff⟩ := leastRep_spec p
    simp only [labellings, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
    refine ⟨_, map_leastRep_mem_labellings p k (Nat.le_of_succ_le hk), leastRep p k,
      ⟨Nat.lt_succ_of_le (hle ⟨k, hk⟩), ?_⟩,
      by rw [List.range_succ, List.map_append]; rfl⟩
    simp only [canJoin, List.length_map, List.length_range, Bool.or_eq_true, Bool.and_eq_true,
      Nat.beq_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true', ← Bool.not_eq_true]
    by_cases hs : leastRep p k = k
    · exact .inl hs
    have hlt : leastRep p k < k := lt_of_le_of_ne (hle ⟨k, hk⟩) hs
    refine .inr ⟨?_, fun c hc b hb a ha => ?_⟩
    · obtain ⟨z, hz, hkz⟩ := hmem ⟨k, hk⟩
      rw [lab_map_leastRep p hlt, ← hz]
      exact ((hiff z ⟨k, hk⟩).2 (p.1.symm hkz)).trans hz.symm
    · have hcn : c < n := by omega
      rw [lab_map_leastRep p hc, lab_map_leastRep p (show b < k by omega),
        lab_map_leastRep p (show a < k by omega)]
      rw [← imp_iff_not_or]
      rintro ⟨h₁, h₂⟩
      exact (hiff ⟨a, by omega⟩ ⟨b, by omega⟩).2
        (p.2 ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, hcn⟩ ⟨k, hk⟩ ha hb hc
          ((hiff ⟨a, by omega⟩ ⟨c, hcn⟩).1 h₁) ((hiff ⟨b, by omega⟩ ⟨k, hk⟩).1 h₂))

/-- A point among the listed ones by representatives. -/
theorem rankOf_eq {l : List ℕ} {p : NoncrossingPartition n} (h : Represents l p) :
    rankOf n l = p.rank := by
  classical
  let f : Fin n → Fin n := fun x => ⟨lab l x, (h.lab_le x).trans_lt x.2⟩
  have hker : p.1 = Setoid.ker f := Setoid.ext fun x y =>
    (h.iff x y).symm.trans ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩
  rw [rankOf, rank, hker, card_quotient_ker fun x => Fin.ext (h.lab_lab x)]
  congr 1
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Eq.trans ?_ (Finset.card_map Fin.valEmbedding)
  congr 1
  ext k
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Nat.beq_eq, Finset.mem_map,
    Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, f]
  exact ⟨fun ⟨hk, e⟩ => ⟨⟨k, hk⟩, Fin.ext e, rfl⟩,
    fun ⟨x, e, hx⟩ => hx ▸ ⟨x.2, congrArg Fin.val e⟩⟩

/-- Every partition is represented in the list ordered by rank. -/
theorem exists_represents (p : NoncrossingPartition (n + 1)) :
    ∃ l ∈ sortedLabellings (n + 1), Represents l p := by
  obtain ⟨hle, hmem, hiff⟩ := leastRep_spec p
  have h : Represents ((List.range (n + 1)).map (leastRep p)) p := by
    refine ⟨fun x => ?_, fun x => ?_, fun x y => ?_⟩
    · rw [lab_map_leastRep p x.2]
      exact hle x
    · obtain ⟨z, hz, hxz⟩ := hmem x
      rw [lab_map_leastRep p x.2, lab_map_leastRep p (hz ▸ z.2), ← hz]
      exact ((hiff z x).2 (p.1.symm hxz)).trans hz.symm
    · rw [lab_map_leastRep p x.2, lab_map_leastRep p y.2, hiff]
  refine ⟨_, ?_, h⟩
  simp only [sortedLabellings, List.mem_flatMap, List.mem_range, List.mem_filter, Nat.beq_eq]
  refine ⟨_, ?_, map_leastRep_mem_labellings p _ le_rfl, rfl⟩
  rw [rankOf_eq h]
  have : Nonempty (Quotient p.1) := ⟨Quotient.mk _ 0⟩
  have : 0 < Nat.card (Quotient p.1) := Nat.card_pos
  have := p.rank_add_card
  omega

/-- A labelling that passes represents a partition. -/
theorem exists_of_isLabelling {l : List ℕ} (h : isLabelling n l = true) :
    ∃ p : NoncrossingPartition n, Represents l p := by
  simp only [isLabelling, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  refine ⟨⟨Setoid.ker fun x : Fin n => lab l x, fun a b c d hab hbc hcd h₁ h₂ => ?_⟩,
    fun x => (h.1 x x.2).1, fun x => (h.1 x x.2).2, fun _ _ => Iff.rfl⟩
  exact (h.2 d d.2 c hcd b hbc a hab).resolve_left fun hno => hno ⟨h₁, h₂⟩

/-- A passing product test places the partition in the product set. -/
theorem inProduct_spec {l : List ℕ} {p : NoncrossingPartition n} (h : Represents l p)
    {i j : Fin n} (hc : inProduct n l i j = true) :
    (∀ y, p.1 i y → y = i) ∨ p.1 i j := by
  simp only [inProduct, Bool.or_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    ← Bool.not_eq_true, Nat.beq_eq] at hc
  exact hc.imp (fun hc y hy => Fin.ext ((hc y y.2).resolve_left fun e => e ((h.iff i y).2 hy)))
    (h.iff i j).1

end NoncrossingPartition.Turning
