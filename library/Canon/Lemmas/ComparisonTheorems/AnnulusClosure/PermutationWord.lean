/-
The word of a permutation by which the positive permutation braid is defined is reduced.
-/
import Canon.Hecke.JonesWenzl
import Canon.Lemmas.Braid.CoxeterBraidGroup
import Canon.Lemmas.Braid.SortBraid
import Canon.Topology.Knot.Braid.Permutation

/-!
# The word of a positive permutation braid

The word `BraidGroup.permWord π` takes the strings of a braid one after the other to their places
among the strings before them.  It is a reduced word, and so both constructions of positive
permutation braids in the library agree.

## Main results

* `ComparisonTheorems.AnnulusClosure.artinEquiv_permBraid`: the two braids agree.
-/

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Garside.Perm

/-- The place to which a word of letters takes a place; the letter `a` exchanges `a` and `a + 1`. -/
def place (u : List ℕ) (p : ℕ) : ℕ :=
  u.foldl (fun p a => if p = a then a + 1 else if p = a + 1 then a else p) p

/-- A word acts on the places letter by letter. -/
theorem place_append (u v : List ℕ) (p : ℕ) : place (u ++ v) p = place v (place u p) :=
  List.foldl_append

/-- The letters `m - 1, …, m - c` take the place `m` to `m - c` and move the others up. -/
theorem place_block (p : ℕ) {m c : ℕ} (hc : c ≤ m) :
    place ((List.range c).map fun r => m - 1 - r) p =
      if p = m then m - c else if m - c ≤ p ∧ p < m then p + 1 else p := by
  induction c with
  | zero =>
    simp only [place, List.range_zero, List.map_nil, List.foldl_nil]
    split_ifs <;> omega
  | succ c ih =>
    rw [List.range_succ, List.map_append, place_append, ih (by omega)]
    simp only [place, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    split_ifs <;> omega

variable {n : ℕ}

/-- The number of points before `m` that a permutation takes beyond the image of `m`. -/
def before (π : Equiv.Perm (Fin n)) (m : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n => (i : ℕ) < m ∧ ∃ h : m < n, π ⟨m, h⟩ < π i).card

/-- The word of a permutation, string by string. -/
theorem permWord_eq (π : Equiv.Perm (Fin n)) : BraidGroup.permWord π =
    (List.range n).flatMap fun m => (List.range (before π m)).map fun r => m - 1 - r := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map, BraidGroup.permWord]
  refine congrArg (List.flatMap · _) (funext fun m => ?_)
  refine congrArg (fun c => (List.range c).map _) (congrArg Finset.card ?_)
  exact Finset.filter_congr fun i _ => and_congr Fin.lt_def ⟨fun h => ⟨m.2, h⟩, fun ⟨_, h⟩ => h⟩

/-- There are `j` points before `j`. -/
theorem card_before {j : ℕ} (hj : j ≤ n) :
    (Finset.univ.filter fun i : Fin n => (i : ℕ) < j).card = j := by
  rw [Fin.card_filter_val_lt, min_eq_right hj]

/-- After the first `j` strings have been placed, they stand in the order of their ends. -/
theorem place_flatMap (π : Equiv.Perm (Fin n)) (k : Fin n) {j : ℕ} (hj : j ≤ n) :
    place ((List.range j).flatMap fun m => (List.range (before π m)).map fun r => m - 1 - r) k =
      if (k : ℕ) < j then (Finset.univ.filter fun i : Fin n => (i : ℕ) < j ∧ π i < π k).card
      else k := by
  induction j with
  | zero => simp [place]
  | succ j ih =>
    have hjn : j < n := hj
    have e0 : before π j =
        (Finset.univ.filter fun i : Fin n => (i : ℕ) < j ∧ π ⟨j, hjn⟩ < π i).card :=
      congrArg Finset.card (Finset.filter_congr fun i _ =>
        and_congr_right fun _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨hjn, h⟩⟩)
    have hle : before π j ≤ j := by
      rw [e0]
      exact (Finset.card_le_card fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.1).trans_eq (card_before hjn.le)
    rw [List.range_succ, List.flatMap_append, place_append, ih hjn.le, List.flatMap_singleton,
      place_block _ hle]
    have hsplit : ∀ q : Fin n,
        (Finset.univ.filter fun i : Fin n => (i : ℕ) < j + 1 ∧ π i < q).card =
          (Finset.univ.filter fun i : Fin n => (i : ℕ) < j ∧ π i < q).card +
            if π ⟨j, hjn⟩ < q then 1 else 0 := by
      intro q
      rw [← Finset.card_filter_add_card_filter_not (fun i : Fin n => (i : ℕ) < j),
        Finset.filter_filter, Finset.filter_filter]
      refine congrArg₂ (· + ·) (congrArg Finset.card (Finset.filter_congr fun i _ => ?_)) ?_
      · constructor
        · exact fun h => ⟨h.2, h.1.2⟩
        · exact fun h => ⟨⟨h.1.trans j.lt_succ_self, h.2⟩, h.1⟩
      · split_ifs with h
        · refine Finset.card_eq_one.2 ⟨⟨j, hjn⟩, Finset.ext fun i => ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · exact fun h' => Fin.ext (by have := h'.1.1; have := h'.2; simp; omega)
          · rintro rfl
            exact ⟨⟨j.lt_succ_self, h⟩, lt_irrefl j⟩
        · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ h' => h ?_)
          have e : i = ⟨j, hjn⟩ := Fin.ext (by have := h'.1.1; have := h'.2; simp; omega)
          exact e ▸ h'.1.2
    have hpart : ∀ q : Fin n, (Finset.univ.filter fun i : Fin n => (i : ℕ) < j ∧ π i < q).card +
        (Finset.univ.filter fun i : Fin n => (i : ℕ) < j ∧ ¬π i < q).card = j := by
      intro q
      rw [← Finset.filter_filter, ← Finset.filter_filter,
        Finset.card_filter_add_card_filter_not, card_before hjn.le]
    rcases lt_trichotomy (k : ℕ) j with hk | hk | hk
    · rw [if_pos hk, if_pos (hk.trans j.lt_succ_self), hsplit]
      have h1 := hpart (π k)
      rcases lt_or_ge (π ⟨j, hjn⟩) (π k) with h | h
      · have h2 : (Finset.univ.filter fun i : Fin n => (i : ℕ) < j ∧ ¬π i < π k).card ≤
            before π j := by
          rw [e0]
          refine Finset.card_le_card fun i hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi ⊢
          exact ⟨hi.1, h.trans_le hi.2⟩
        have h3 : 0 < (Finset.univ.filter fun i : Fin n => (i : ℕ) < j ∧ ¬π i < π k).card :=
          Finset.card_pos.2 ⟨k, by simpa using hk⟩
        rw [if_neg (by omega), if_pos (by omega), if_pos h]
      · have hne : π k ≠ π ⟨j, hjn⟩ := fun e => hk.ne (congrArg Fin.val (π.injective e))
        have h' := lt_of_le_of_ne h hne
        have h2 : before π j <
            (Finset.univ.filter fun i : Fin n => (i : ℕ) < j ∧ ¬π i < π k).card := by
          rw [e0]
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun i hi => ?_) |>.2
            ⟨k, by simpa using hk, by simp [h]⟩)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi ⊢
          exact ⟨hi.1, h.trans hi.2.le⟩
        rw [if_neg (by omega), if_neg (by omega), if_neg h.not_gt, add_zero]
    · obtain rfl : k = ⟨j, hjn⟩ := Fin.ext hk
      have h1 := hpart (π ⟨j, hjn⟩)
      have h2 : (Finset.univ.filter fun i : Fin n => (i : ℕ) < j ∧ ¬π i < π ⟨j, hjn⟩).card =
          before π j := by
        rw [e0]
        refine congrArg Finset.card (Finset.filter_congr fun i _ => and_congr_right fun hi => ?_)
        rw [not_lt, le_iff_lt_or_eq]
        exact or_iff_left fun e => hi.ne' (congrArg Fin.val (π.injective e))
      rw [if_neg (lt_irrefl j), if_pos rfl, if_pos j.lt_succ_self, hsplit, if_neg (lt_irrefl _)]
      omega
    · rw [if_neg hk.not_gt, if_neg hk.ne', if_neg (by omega), if_neg (by omega)]

/-- The word of a permutation takes every place to its image. -/
theorem place_permWord (π : Equiv.Perm (Fin n)) (k : Fin n) :
    place (BraidGroup.permWord π) k = π k := by
  rw [permWord_eq, place_flatMap π k le_rfl, if_pos k.2]
  have h : (Finset.univ.filter fun i : Fin n => (i : ℕ) < n ∧ π i < π k) =
      (Finset.univ.filter fun i : Fin n => i < π k).map π.symm.toEmbedding := by
    ext i
    simp [Finset.mem_map_equiv]
  rw [h, Finset.card_map]
  exact card_before (π k).2.le

/-- The word of a permutation has one letter for each inversion. -/
theorem length_permWord (π : Equiv.Perm (Fin n)) :
    (BraidGroup.permWord π).length = invCount π := by
  rw [BraidGroup.permWord, List.length_flatMap, invCount, inversions, Finset.card_filter]
  simp only [List.length_map, List.length_range, Finset.card_filter]
  rw [Fintype.sum_prod_type_right, ← List.sum_ofFn, List.ofFn_eq_map]

/-- The letters of the word are indices of generators. -/
theorem lt_of_mem_permWord {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    ∀ a ∈ BraidGroup.permWord π, a < m := by
  intro a ha
  simp only [BraidGroup.permWord, List.mem_flatMap, List.mem_map, List.mem_range] at ha
  obtain ⟨j, -, r, hr, rfl⟩ := ha
  have h0 : (0 : ℕ) < j := by
    obtain ⟨i, hi⟩ := Finset.card_pos.1 ((Nat.zero_le r).trans_lt hr)
    exact (Nat.zero_le i).trans_lt (Fin.lt_def.1 (Finset.mem_filter.1 hi).2.1)
  have := j.2
  omega

/-- The permutation of a word, in terms of the places of its letters. -/
theorem wordPerm_inv_apply {m : ℕ} (w : List (Fin m)) (k : Fin (m + 1)) :
    (((wordPerm w)⁻¹ k : Fin (m + 1)) : ℕ) = place (w.map Fin.val) k := by
  induction w generalizing k with
  | nil => rfl
  | cons i w ih =>
    rw [wordPerm_cons, mul_inv_rev, adjSwap_inv, Equiv.Perm.mul_apply, ih, adjSwap_val]
    rfl

/-- **The two constructions of positive permutation braids agree.**  The one in Artin's
presentation is indexed by the permutation from the bottom to the top. -/
theorem artinEquiv_permBraid (π : Equiv.Perm (Fin n)) :
    BraidGroup.artinEquiv n (BraidGroup.permBraid π) = Hecke.positivePermBraid π⁻¹ := by
  rcases n with _ | m
  · rw [show BraidGroup.permBraid π = 1 from rfl, map_one]
    rfl
  obtain ⟨w, hw⟩ : ∃ w : List (Fin m), w.map Fin.val = BraidGroup.permWord π :=
    CanLift.prf _ (lt_of_mem_permWord π)
  have h1 : wordPerm w = π⁻¹ := by
    rw [← inv_inj, inv_inv]
    exact Equiv.ext fun k => Fin.ext (by rw [wordPerm_inv_apply, hw, place_permWord])
  have h2 : Garside.Perm.IsReduced w := by
    rw [Garside.Perm.IsReduced, h1, invCount_inv, ← length_permWord, ← hw, List.length_map]
  rw [Hecke.positivePermBraid, ← h1, permBraid_wordPerm (Braid.braidRel_σ m) h2,
    BraidGroup.permBraid, ← hw, map_list_prod, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  show BraidGroup.artinEquiv (m + 1) (BraidGroup.sigmaOfNat i) = _
  exact (congrArg (BraidGroup.artinEquiv (m + 1)) (dif_pos i.2)).trans
    (BraidGroup.artinEquiv_sigma (n := m + 1) i)

end ComparisonTheorems.AnnulusClosure
