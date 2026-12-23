/-
The correspondence of the classes of a pair of opposite slopes keeps the residues below `q % P`.
-/
import Canon.Lemmas.FloerApplications.Cosmetic.WeightCase

/-!
# The ranks in the degree equation of a pair of opposite slopes

A class `x` modulo `P` meets the block of height `s` in `q / P` or `q / P + 1` labels, and the
block of height zero in the larger number exactly when `x < q % P`.  The class equations make the
total rank `∑ s, |R s| · #(x ∩ block s)` the same at `x` and at its image.  If the image has a
different number of labels at height zero, then `|R 0|` is at most the sum of the other ranks,
and the vanishing of the total degree difference leaves only the heights `-1, 0, 1` with
`q < P`.  The degree differences on each level set of the rank then show that the two outer
blocks cover the same classes, so `P` divides `2 * q`.

## Main results

* `FarFloer.Cosmetic.card_blockLabels_residue`: the labels of one class in one block.
* `FarFloer.Cosmetic.sum_card_residue_perm`: the rank of a class and of its image.
* `FarFloer.Cosmetic.card_zero_le_sum_card`: the bound on `|R 0|`.
* `FarFloer.Cosmetic.card_blockLabels_one_eq_neg_one`: the two outer blocks in the equality case.
* `FarFloer.Cosmetic.residues_lt_iff_or_eq_two`: the conclusion.
-/

open Finset

namespace FarFloer.Cosmetic

variable {P q : ℕ}

/-- The number of labels of the class `x` in the block `s`. -/
theorem card_blockLabels_residue (hP : 0 < P) {x : ℤ} (hx₀ : 0 ≤ x) (hx₁ : x < P) (s : ℤ) :
    (#(blockLabels P q (· = x) s) : ℤ) =
      ((s + 1) * q - x + P - 1) / P - (s * q - x + P - 1) / P := by
  have hP' : (0 : ℤ) < P := by exact_mod_cast hP
  have hle : (s * q - x + P - 1) / (P : ℤ) ≤ ((s + 1) * q - x + P - 1) / P :=
    Int.ediv_le_ediv hP' (by rw [add_mul, one_mul]; omega)
  have hmem : ∀ l u : ℤ, (u - x + P - 1) / P ≤ l ↔ u ≤ x + l * P := fun l u => by
    rw [← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hP', add_mul, one_mul]
    omega
  rw [show #(blockLabels P q (· = x) s) =
      #(Ico ((s * q - x + P - 1) / (P : ℤ)) (((s + 1) * q - x + P - 1) / P)) from ?_,
    Int.card_Ico, Int.toNat_of_nonneg (by omega)]
  refine card_nbij' (fun N => N / P) (fun l => x + l * P) ?_ ?_ ?_ ?_
  · intro N hN
    simp only [blockLabels, mem_coe, mem_filter, mem_Ico] at hN ⊢
    have hdiv := Int.mul_ediv_add_emod N P
    rw [hN.2, mul_comm] at hdiv
    rw [hmem, ← not_le, hmem]
    omega
  · intro l hl
    simp only [blockLabels, mem_coe, mem_filter, mem_Ico] at hl ⊢
    rw [hmem, ← not_le, hmem] at hl
    exact ⟨⟨hl.1, by omega⟩, by rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt hx₀ hx₁]⟩
  · intro N hN
    simp only [blockLabels, mem_coe, mem_filter] at hN
    have hdiv := Int.mul_ediv_add_emod N P
    rw [hN.2, mul_comm] at hdiv
    simp only
    omega
  · intro l _
    simp only
    rw [Int.add_mul_ediv_right _ _ hP'.ne', Int.ediv_eq_zero_of_lt hx₀ hx₁, zero_add]

/-- A class meets a block in `q / P` or `q / P + 1` labels. -/
theorem card_blockLabels_residue_bounds (hP : 0 < P) {x : ℤ} (hx₀ : 0 ≤ x) (hx₁ : x < P) (s : ℤ) :
    q / P ≤ #(blockLabels P q (· = x) s) ∧ #(blockLabels P q (· = x) s) ≤ q / P + 1 := by
  have hP' : (0 : ℤ) < P := by exact_mod_cast hP
  have h := card_blockLabels_residue (q := q) hP hx₀ hx₁ s
  set u := s * q - x + P - 1
  have hq' : (q : ℤ) = (q % P : ℕ) + (q / P : ℕ) * P := by
    exact_mod_cast (Nat.mod_add_div' q P).symm
  rw [show (s + 1) * q - x + P - 1 = u + (q % P : ℕ) + (q / P : ℕ) * P by
    simp only [u]; linear_combination hq', Int.add_mul_ediv_right _ _ hP'.ne'] at h
  have h₁ : u / (P : ℤ) ≤ (u + (q % P : ℕ)) / P := Int.ediv_le_ediv hP' (by omega)
  have h₂ : (u + (q % P : ℕ)) / (P : ℤ) ≤ (u + 1 * P) / P :=
    Int.ediv_le_ediv hP' (by have := Nat.mod_lt q hP; omega)
  rw [Int.add_mul_ediv_right _ _ hP'.ne'] at h₂
  omega

/-- The larger number at height zero is taken by the classes below `q % P`. -/
theorem card_blockLabels_residue_zero (hP : 0 < P) {x : ℕ} (hx : x < P) :
    #(blockLabels P q (· = (x : ℤ)) 0) = q / P + if x < q % P then 1 else 0 := by
  have hP' : (0 : ℤ) < P := by exact_mod_cast hP
  have h := card_blockLabels_residue (q := q) hP (Int.natCast_nonneg x) (by exact_mod_cast hx) 0
  have hr := Nat.mod_lt q hP
  have hq' : (q : ℤ) = (q % P : ℕ) + (q / P : ℕ) * P := by
    exact_mod_cast (Nat.mod_add_div' q P).symm
  rw [zero_mul, Int.ediv_eq_zero_of_lt (show (0 : ℤ) ≤ 0 - x + P - 1 by omega) (by omega),
    sub_zero, show ((0 : ℤ) + 1) * q - x + P - 1 =
      (q % P : ℕ) - x + P - 1 + (q / P : ℕ) * P by linear_combination hq',
    Int.add_mul_ediv_right _ _ hP'.ne'] at h
  rcases lt_or_ge x (q % P) with hlt | hge
  · rw [if_pos hlt]
    rw [show ((q % P : ℕ) : ℤ) - x + P - 1 = (q % P : ℕ) - x - 1 + 1 * P by ring,
      Int.add_mul_ediv_right _ _ hP'.ne',
      Int.ediv_eq_zero_of_lt (by omega) (by omega)] at h
    omega
  · rw [if_neg hge.not_gt]
    rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)] at h
    omega

/-- Two opposite blocks of length `q < P` with the same residues force `P = 2`. -/
theorem eq_two_of_blocks_eq (hq : 0 < q) (hqP : q < P) (hco : Nat.Coprime P q)
    (h : ∀ x : ℤ, 0 ≤ x → x < P →
      #(blockLabels P q (· = x) 1) = #(blockLabels P q (· = x) (-1))) :
    P = 2 ∧ q = 1 := by
  have hP : 0 < P := by omega
  have hP' : (P : ℤ) ≠ 0 := by omega
  have hex : ∀ s t N : ℤ, (s = 1 ∧ t = -1 ∨ s = -1 ∧ t = 1) → N / q = s →
      ∃ M : ℤ, M / q = t ∧ (P : ℤ) ∣ M - N := by
    intro s t N hst hN
    have hpos : 0 < #(blockLabels P q (· = N % P) s) :=
      card_pos.2 ⟨N, (mem_blockLabels hq).2 ⟨hN, rfl⟩⟩
    have hc := h (N % P) (Int.emod_nonneg N hP') (Int.emod_lt_of_pos N (by omega))
    obtain ⟨M, hM⟩ : (blockLabels P q (· = N % P) t).Nonempty := by
      rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact card_pos.1 (by omega)
    obtain ⟨h₁, h₂⟩ := (mem_blockLabels hq).1 hM
    exact ⟨M, h₁, Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h₂)⟩
  have hblock : ∀ N s : ℤ, N / q = s ↔ s * q ≤ N ∧ N < (s + 1) * q := fun N s => by
    rw [Int.ediv_eq_iff_of_pos (by exact_mod_cast hq), add_mul, one_mul]
  obtain ⟨M, hM, hdvd⟩ := hex 1 (-1) q (Or.inl ⟨rfl, rfl⟩) ((hblock _ _).2 (by omega))
  rw [hblock] at hM
  -- the first label of the block `1` goes to the first label of the block `-1`
  have hM' : M = -(q : ℤ) := by
    by_contra hne
    obtain ⟨N, hN, hdvd'⟩ := hex (-1) 1 (M - 1) (Or.inr ⟨rfl, rfl⟩) ((hblock _ _).2 (by omega))
    rw [hblock] at hN
    have hd := Int.le_of_dvd (show (0 : ℤ) < N - (M - 1) + (M - q) by omega) (dvd_add hdvd' hdvd)
    omega
  subst hM'
  have h2 : P ∣ 2 * q := by
    rw [show -(q : ℤ) - q = -((2 * q : ℕ) : ℤ) by push_cast; ring, dvd_neg] at hdvd
    exact Int.natCast_dvd_natCast.1 hdvd
  have := Nat.le_of_dvd two_pos (hco.dvd_of_dvd_mul_right h2)
  omega

/-- All residues together give the whole block. -/
theorem card_blockLabels_true (s : ℤ) : (#(blockLabels P q (fun _ => True) s) : ℤ) = q := by
  simp only [blockLabels, filter_true, Int.card_Ico]
  rw [show (s + 1) * q - s * (q : ℤ) = q by ring, Int.toNat_natCast]

variable {σ : ℤ → ℤ} {R : ℤ → Multiset ℤ} {W S : Finset ℤ} {π : Equiv.Perm (Fin P)}
  (hW : ∀ N : ℤ, R (N / q) ≠ 0 → N ∈ W)
  (hE : ∀ x : Fin P,
    ∑ N ∈ W.filter (fun N => N % (P : ℤ) = (x : ℤ)), (R (N / q)).map (· + σ N) =
      ∑ N ∈ W.filter (fun N => N % (P : ℤ) = ((π x : Fin P) : ℤ)),
        (R (N / q)).map (· + (1 - 2 * (N / q) - σ N)))
  (hS : ∀ s : ℤ, R s ≠ 0 → s ∈ S)

include hW hE hS

open Classical in
/-- **The rank of a class is that of its image.** -/
theorem sum_card_residue_perm (hq : 0 < q) (x : Fin P) :
    ∑ s ∈ S, ((R s).card : ℤ) * #(blockLabels P q (· = ((π x : Fin P) : ℤ)) s) =
      ∑ s ∈ S, ((R s).card : ℤ) * #(blockLabels P q (· = (x : ℤ)) s) := by
  have hrank : ∀ y : ℤ, ∑ s ∈ S, ((R s).card : ℤ) * #(blockLabels P q (· = y) s) =
      ∑ N ∈ W.filter (fun N => N % (P : ℤ) = y), ((R (N / q)).card : ℤ) := fun y => by
    rw [← sum_filter_of_ne (p := fun N : ℤ => N / (q : ℤ) ∈ S) (f := fun N : ℤ =>
        ((R (N / q)).card : ℤ)) (s := W.filter fun N => N % (P : ℤ) = y)
        fun N _ hne => hS _ fun h => hne (by simp [h]),
      ← sum_fiberwise_of_maps_to (g := fun N : ℤ => N / (q : ℤ)) (t := S)
        (s := (W.filter fun N => N % (P : ℤ) = y).filter fun N : ℤ => N / (q : ℤ) ∈ S)
        fun N hN => (mem_filter.1 hN).2]
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : R s = 0
    · rw [hs, Multiset.card_zero, Nat.cast_zero, zero_mul]
      refine (sum_eq_zero fun N hN => ?_).symm
      simp [(mem_filter.1 hN).2, hs]
    · rw [sum_congr rfl fun N hN => by rw [(mem_filter.1 hN).2], sum_const, nsmul_eq_mul, mul_comm]
      congr 3
      ext N
      rw [mem_blockLabels hq, mem_filter, mem_filter, mem_filter]
      exact ⟨fun h => ⟨⟨⟨hW N (h.1.symm ▸ hs), h.2⟩, h.1.symm ▸ hS s hs⟩, h.1⟩,
        fun h => ⟨h.2, h.1.1.2⟩⟩
  have h := congrArg Multiset.card (hE x)
  simp only [Multiset.card_sum, Multiset.card_map] at h
  rw [hrank, hrank]
  exact_mod_cast h.symm

/-- The weighted differences vanish over any heights containing the support of `R`. -/
theorem weighted_moment_eq_zero_of_subset (hP : 0 < P) (hq : 0 < q) (A : ℤ → Prop)
    (hA : ∀ x : Fin P, A ((π x : Fin P) : ℤ) ↔ A (x : ℤ)) :
    ∑ s ∈ S, ((R s).card : ℤ) * ∑ N ∈ blockLabels P q A s, (2 * σ N + 2 * (N / q) - 1) = 0 := by
  refine Eq.trans ?_ (weighted_moment_eq_zero hW hE hP hq A hA)
  refine sum_congr_of_eq_on_inter (fun s _ hs => ?_) (fun s _ hs => ?_) fun s _ _ => rfl <;>
    refine mul_eq_zero_of_left ?_ _ <;> simp only [Nat.cast_eq_zero, Multiset.card_eq_zero] <;>
    by_contra hR
  · exact hs (mem_image.2 ⟨s * q, hW _ (by rwa [Int.mul_ediv_cancel _ (by omega)]),
      Int.mul_ediv_cancel _ (by omega)⟩)
  · exact hs (hS s hR)

/-- If a class and its image differ at height zero, the rank there is at most all the others. -/
theorem card_zero_le_sum_card (hP : 0 < P) (hq : 0 < q) (h0 : (0 : ℤ) ∈ S) {x : Fin P}
    (hx : ¬ ((π x : ℕ) < q % P ↔ (x : ℕ) < q % P)) :
    ((R 0).card : ℤ) ≤ ∑ s ∈ S.erase 0, ((R s).card : ℤ) := by
  have hbound : ∀ y : Fin P, ∀ s, (q / P : ℕ) ≤ #(blockLabels P q (· = (y : ℤ)) s) ∧
      #(blockLabels P q (· = (y : ℤ)) s) ≤ (q / P : ℕ) + 1 := fun y s =>
    card_blockLabels_residue_bounds hP (Int.natCast_nonneg y) (by exact_mod_cast y.2) s
  have h := sum_card_residue_perm hW hE hS hq x
  rw [← add_sum_erase _ _ h0, ← add_sum_erase _ _ h0, card_blockLabels_residue_zero hP x.2,
    card_blockLabels_residue_zero hP (π x).2] at h
  have hd : ∀ y z : Fin P,
      ∑ s ∈ S.erase 0, ((R s).card : ℤ) * #(blockLabels P q (· = (y : ℤ)) s) -
        ∑ s ∈ S.erase 0, ((R s).card : ℤ) * #(blockLabels P q (· = (z : ℤ)) s) ≤
          ∑ s ∈ S.erase 0, ((R s).card : ℤ) := fun y z => by
    rw [← sum_sub_distrib]
    refine sum_le_sum fun s _ => ?_
    rw [← mul_sub]
    refine mul_le_of_le_one_right (Int.natCast_nonneg _) ?_
    have := hbound y s
    have := hbound z s
    omega
  have h₁ := hd x (π x)
  have h₂ := hd (π x) x
  split_ifs at h with ha hb hb <;>
    first | exact absurd (iff_of_true ha hb) hx | exact absurd (iff_of_false ha hb) hx |
      (push_cast at h; linarith)

variable (hσ₀ : ∀ N : ℤ, 0 ≤ N → N < P → σ N = 0)
  (hσ : ∀ N : ℤ, σ (N + P) = σ N + 2 * (N / q))

include hσ₀ hσ

omit hW hE hS in
/-- The difference of the shifts on the block `s ≠ 0` is at least `2 |s| - 1`. -/
theorem abs_block_le_shift_difference (hP : 0 < P) (hq : 0 < q) {N : ℤ} (hN : N / q ≠ 0) :
    2 * |N / q| - 1 ≤ 2 * σ N + 2 * (N / q) - 1 := by
  rcases lt_or_gt_of_ne hN with h | h
  · have hN0 : N < 0 := lt_of_not_ge fun h0 =>
      absurd (Int.ediv_nonneg h0 (Int.natCast_nonneg q)) h.not_ge
    obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ (q : ℤ) - 1 - N by omega)
    have := shift_reflect hσ₀ hσ hP hq N
    rw [hl] at this
    have := (shift_natCast hσ₀ hσ hP l).1
    rw [abs_of_neg h]
    omega
  · obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le
      ((Int.ediv_nonneg_iff_of_pos (by exact_mod_cast hq)).1 h.le)
    have := (shift_natCast hσ₀ hσ hP l).1
    rw [← hl] at this
    rw [abs_of_pos h]
    omega

omit hW hE hS in
/-- On the block of height zero the difference is `-1`. -/
theorem shift_difference_zero (hP : 0 < P) (hq : 0 < q) {N : ℤ} (hN : N / q = 0) :
    2 * σ N + 2 * (N / q) - 1 = -1 := by
  obtain ⟨h₀, h₁⟩ := (Int.ediv_eq_iff_of_pos (show (0 : ℤ) < q by omega)).1 hN
  obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ N by omega)
  rw [(shift_natCast hσ₀ hσ hP l).2.2 (by omega), hN]
  rfl

omit hW hE hS in
/-- On a whole block `s ≠ 0` the differences add up to at least `q (2 |s| - 1)`. -/
theorem le_sum_shift_difference (hP : 0 < P) (hq : 0 < q) {s : ℤ} (hs : s ≠ 0) :
    (q : ℤ) * (2 * |s| - 1) ≤
      ∑ N ∈ blockLabels P q (fun _ => True) s, (2 * σ N + 2 * (N / q) - 1) := by
  calc (q : ℤ) * (2 * |s| - 1)
      = ∑ _N ∈ blockLabels P q (fun _ => True) s, (2 * |s| - 1) := by
        rw [sum_const, nsmul_eq_mul, card_blockLabels_true]
    _ ≤ _ := sum_le_sum fun N hN => by
        obtain ⟨hN', -⟩ := (mem_blockLabels hq).1 hN
        have := abs_block_le_shift_difference hσ₀ hσ hP hq (N := N) (by rw [hN']; exact hs)
        rwa [hN'] at this ⊢

/-- The weighted differences of the other heights balance the rank at height zero. -/
theorem mul_card_zero_eq (hP : 0 < P) (hq : 0 < q) (h0 : (0 : ℤ) ∈ S) :
    (q : ℤ) * (R 0).card = ∑ s ∈ S.erase 0, ((R s).card : ℤ) *
      ∑ N ∈ blockLabels P q (fun _ => True) s, (2 * σ N + 2 * (N / q) - 1) := by
  have h := weighted_moment_eq_zero_of_subset hW hE hS hP hq (fun _ => True) fun _ => Iff.rfl
  rw [← add_sum_erase _ _ h0,
    sum_congr rfl fun N hN => shift_difference_zero hσ₀ hσ hP hq ((mem_blockLabels hq).1 hN).1,
    sum_const, nsmul_eq_mul, card_blockLabels_true] at h
  linear_combination -h

/-- If the rank at height zero is at most all the others, no height beyond `1` carries. -/
theorem eq_zero_of_two_le_abs (hP : 0 < P) (hq : 0 < q) (h0 : (0 : ℤ) ∈ S)
    (hle : ((R 0).card : ℤ) ≤ ∑ s ∈ S.erase 0, ((R s).card : ℤ)) {s : ℤ} (hs : 2 ≤ |s|) :
    R s = 0 := by
  by_contra hR
  have hmem : s ∈ S.erase 0 := mem_erase.2 ⟨fun h => by simp [h] at hs, hS s hR⟩
  have hpos : (0 : ℤ) < (R s).card := by exact_mod_cast Multiset.card_pos.2 hR
  have hlt : ∑ t ∈ S.erase 0, ((R t).card : ℤ) * q < ∑ t ∈ S.erase 0, ((R t).card : ℤ) *
      ∑ N ∈ blockLabels P q (fun _ => True) t, (2 * σ N + 2 * (N / q) - 1) := by
    refine sum_lt_sum (fun t ht => mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _))
      ⟨s, hmem, mul_lt_mul_of_pos_left ?_ hpos⟩
    · refine le_trans (le_mul_of_one_le_right (by omega) ?_)
        (le_sum_shift_difference hσ₀ hσ hP hq (mem_erase.1 ht).1)
      have := Int.one_le_abs (mem_erase.1 ht).1
      omega
    · exact lt_of_lt_of_le (lt_mul_of_one_lt_right (by exact_mod_cast hq) (by omega))
        (le_sum_shift_difference hσ₀ hσ hP hq (mem_erase.1 hmem).1)
  rw [← sum_mul, ← mul_card_zero_eq hW hE hS hσ₀ hσ hP hq h0, mul_comm] at hlt
  exact absurd (lt_of_mul_lt_mul_left hlt (Int.natCast_nonneg q)) hle.not_gt

omit hS in
/-- **The equality case.**  With all degrees at the heights `-1, 0, 1`, at most as many at `0` as
at the two others and both of these occupied, the differences on the outer blocks are `1` and the
rank at `0` is the sum of the two others. -/
theorem shift_difference_eq_one (hP : 0 < P) (hq : 0 < q)
    (hS : ∀ s : ℤ, R s ≠ 0 → s ∈ ({0, 1, -1} : Finset ℤ))
    (hle : ((R 0).card : ℤ) ≤ (R 1).card + (R (-1)).card) (h1 : R 1 ≠ 0) (hm1 : R (-1) ≠ 0) :
    (∀ N : ℤ, |N / q| = 1 → 2 * σ N + 2 * (N / q) - 1 = 1) ∧
      ((R 0).card : ℤ) = (R 1).card + (R (-1)).card := by
  set F : ℤ → ℤ := fun s =>
    ∑ N ∈ blockLabels P q (fun _ => True) s, (2 * σ N + 2 * (N / q) - 1) with hF
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hsum := mul_card_zero_eq hW hE hS hσ₀ hσ hP hq (by simp)
  rw [erase_insert (by decide), sum_pair (show (1 : ℤ) ≠ -1 by decide)] at hsum
  have hup : ∀ s : ℤ, |s| = 1 → (q : ℤ) ≤ F s := fun s hs => by
    have := le_sum_shift_difference hσ₀ hσ hP hq (s := s) (abs_ne_zero.1 (by omega))
    rwa [hs, show (2 * 1 - 1 : ℤ) = 1 from rfl, mul_one] at this
  have hr1 : (0 : ℤ) < (R 1).card := by exact_mod_cast Multiset.card_pos.2 h1
  have hrm1 : (0 : ℤ) < (R (-1)).card := by exact_mod_cast Multiset.card_pos.2 hm1
  have u₁ := hup 1 rfl
  have u₂ := hup (-1) rfl
  have p₁ := mul_le_mul_of_nonneg_left u₁ hr1.le
  have p₂ := mul_le_mul_of_nonneg_left u₂ hrm1.le
  have p₀ := mul_le_mul_of_nonneg_left hle hq'.le
  simp only [hF] at u₁ u₂ p₁ p₂
  have e₁ : F 1 = q := le_antisymm (le_of_mul_le_mul_left (by simp only [hF]; linarith) hr1) u₁
  have e₂ : F (-1) = q :=
    le_antisymm (le_of_mul_le_mul_left (by simp only [hF]; linarith) hrm1) u₂
  refine ⟨fun N hN => ?_, le_antisymm hle (le_of_mul_le_mul_left (by linarith) hq')⟩
  have hle' : ∀ M ∈ blockLabels P q (fun _ => True) (N / q),
      (1 : ℤ) ≤ 2 * σ M + 2 * (M / q) - 1 := fun M hM => by
    have := shift_difference_pos hσ₀ hσ hP hq (N := M)
      (by rw [((mem_blockLabels hq).1 hM).1]; exact abs_ne_zero.1 (by omega))
    omega
  refine ((sum_eq_sum_iff_of_le hle').1 ?_ N ((mem_blockLabels hq).2 ⟨rfl, trivial⟩)).symm
  rw [sum_const, nsmul_eq_mul, card_blockLabels_true, mul_one]
  obtain h | h := (abs_eq one_pos.le).1 hN <;> rw [h]
  · exact e₁.symm
  · exact e₂.symm

omit hS in
/-- In the equality case with `q < P` the two outer blocks meet the same classes. -/
theorem card_blockLabels_one_eq_neg_one (hq : 0 < q) (hqP : q < P)
    (hS : ∀ s : ℤ, R s ≠ 0 → s ∈ ({0, 1, -1} : Finset ℤ)) (h1 : R 1 ≠ 0) (hm1 : R (-1) ≠ 0)
    (hone : ∀ N : ℤ, |N / q| = 1 → 2 * σ N + 2 * (N / q) - 1 = 1)
    (hr0 : ((R 0).card : ℤ) = (R 1).card + (R (-1)).card) {x : ℤ} (hx₀ : 0 ≤ x) (hx₁ : x < P) :
    #(blockLabels P q (· = x) 1) = #(blockLabels P q (· = x) (-1)) := by
  classical
  obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hx₀
  have hP : 0 < P := by omega
  let y₀ : Fin P := ⟨l, by omega⟩
  let c : ℤ → Fin P → ℤ := fun s y => #(blockLabels P q (· = (y : ℤ)) s)
  let o : Fin P → ℤ := fun y => (R 1).card * c 1 y + (R (-1)).card * c (-1) y
  let C : Fin P → ℤ := fun y => (R 0).card * c 0 y + o y
  have hthree : ∀ f : ℤ → ℤ, ∑ s ∈ ({0, 1, -1} : Finset ℤ), f s = f 0 + (f 1 + f (-1)) :=
    fun f => by rw [sum_insert (by decide), sum_pair (show (1 : ℤ) ≠ -1 by decide)]
  have hC : ∀ y, C (π y) = C y := fun y => by
    have := sum_card_residue_perm hW hE hS hq y
    rwa [hthree, hthree] at this
  let A : Finset (Fin P) := univ.filter fun y => C y = C y₀
  -- on a level set of the rank the two sides have equally many degrees
  have hbal : ∑ y ∈ A, (o y - (R 0).card * c 0 y) = 0 := by
    let Q : ℤ → Prop := fun z => ∃ y ∈ A, (y : ℤ) = z
    have hQ : ∀ y : Fin P, Q (y : ℤ) ↔ C y = C y₀ := fun y => by
      simp only [Q, A, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨z, hz, hzy⟩ => by rwa [← Fin.ext (show (z : ℕ) = y by exact_mod_cast hzy)],
        fun h => ⟨y, h, rfl⟩⟩
    have h := weighted_moment_eq_zero_of_subset hW hE hS hP hq Q fun y => by rw [hQ, hQ, hC]
    have hcount : ∀ s : ℤ, (#(blockLabels P q Q s) : ℤ) = ∑ y ∈ A, c s y := fun s => by
      simp only [c]
      rw [← Nat.cast_sum, ← card_biUnion]
      · congr 2
        ext N
        simp only [mem_biUnion, mem_blockLabels hq, Q]
        exact ⟨fun ⟨h₁, y, hy, h₂⟩ => ⟨y, hy, h₁, h₂.symm⟩,
          fun ⟨y, hy, h₁, h₂⟩ => ⟨h₁, y, hy, h₂.symm⟩⟩
      · intro y _ z _ hyz
        rw [Function.onFun, disjoint_left]
        intro N h₁ h₂
        rw [mem_blockLabels hq] at h₁ h₂
        exact hyz (Fin.ext (by exact_mod_cast h₁.2.symm.trans h₂.2))
    have hF : ∀ s v : ℤ, (∀ N, N / q = s → 2 * σ N + 2 * (N / q) - 1 = v) →
        ∑ N ∈ blockLabels P q Q s, (2 * σ N + 2 * (N / q) - 1) = v * ∑ y ∈ A, c s y :=
      fun s v hv => by
        rw [sum_congr rfl fun N hN => hv N ((mem_blockLabels hq).1 hN).1, sum_const, nsmul_eq_mul,
          hcount, mul_comm]
    rw [hthree, hF 0 (-1) fun N hN => shift_difference_zero hσ₀ hσ hP hq hN,
      hF 1 1 fun N hN => hone N (by rw [hN]; rfl),
      hF (-1) 1 fun N hN => hone N (by rw [hN]; rfl)] at h
    simp only [o, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    linear_combination h
  have hb : ∀ y : Fin P, ∀ s, c s y = 0 ∨ c s y = 1 := fun y s => by
    have := card_blockLabels_residue_bounds (q := q) hP (Int.natCast_nonneg y)
      (by exact_mod_cast y.2) s
    rw [Nat.div_eq_of_lt hqP] at this
    simp only [c]
    omega
  have ho : ∀ y, 0 ≤ o y ∧ o y ≤ (R 0).card := fun y => by
    simp only [o]
    rcases hb y 1 with h | h <;> rcases hb y (-1) with h' | h' <;>
      simp only [h, h', mul_zero, mul_one, hr0] <;> omega
  have hy₀ : y₀ ∈ A := by simp [A]
  have hend : o y₀ = 0 ∨ o y₀ = (R 0).card := by
    by_contra hmid
    push Not at hmid
    have hall : ∀ y ∈ A, o y - (R 0).card * c 0 y = o y₀ - (R 0).card * c 0 y₀ := fun y hy => by
      have e : C y = C y₀ := (mem_filter.1 hy).2
      have := ho y
      have := ho y₀
      simp only [C] at e
      rcases hb y 0 with h | h <;> rcases hb y₀ 0 with h' | h' <;>
        rw [h, h'] at e ⊢ <;> omega
    rw [sum_congr rfl hall, sum_const, nsmul_eq_mul] at hbal
    have := (mul_eq_zero.1 hbal).resolve_left (by exact_mod_cast (card_pos.2 ⟨y₀, hy₀⟩).ne')
    rcases hb y₀ 0 with h | h <;> rw [h] at this <;> omega
  have hr1 := Multiset.card_pos.2 h1
  have hrm1 := Multiset.card_pos.2 hm1
  have a := hb y₀ 1
  have b := hb y₀ (-1)
  simp only [o, c, y₀] at hend a b
  rcases a with h | h <;> rcases b with h' | h' <;>
    simp only [h, h', mul_zero, mul_one] at hend <;> omega

omit hS in
open Classical in
/-- **The permutation keeps the residues below `q % P`**, unless `P / q = 2` or all degrees sit at
height zero.  The hypothesis `hout` says that the two heights next to zero are occupied together
when no height beyond them is. -/
theorem residues_lt_iff_or_eq_two (hP : 0 < P) (hq : 0 < q) (hco : Nat.Coprime P q)
    (hout : (∀ s : ℤ, 2 ≤ |s| → R s = 0) → (R 1 = 0 ↔ R (-1) = 0)) :
    (∀ x : Fin P, (π x : ℕ) < q % P ↔ (x : ℕ) < q % P) ∨ (P = 2 ∧ q = 1) ∨
      ∀ s : ℤ, s ≠ 0 → R s = 0 := by
  by_cases hπ : ∀ x : Fin P, (π x : ℕ) < q % P ↔ (x : ℕ) < q % P
  · exact Or.inl hπ
  right
  obtain ⟨x, hx⟩ := not_forall.1 hπ
  have hfar : ∀ s : ℤ, 2 ≤ |s| → R s = 0 := by
    have hS : ∀ s : ℤ, R s ≠ 0 → s ∈ insert 0 (W.image fun N : ℤ => N / (q : ℤ)) := fun s hs =>
      mem_insert_of_mem (mem_image.2 ⟨s * q, hW _ (by rwa [Int.mul_ediv_cancel _ (by omega)]),
        Int.mul_ediv_cancel _ (by omega)⟩)
    have h0 := mem_insert_self (0 : ℤ) (W.image fun N : ℤ => N / (q : ℤ))
    exact fun s hs => eq_zero_of_two_le_abs hW hE hS hσ₀ hσ hP hq h0
      (card_zero_le_sum_card hW hE hS hP hq h0 hx) hs
  by_cases h1 : R 1 = 0
  · refine Or.inr fun s hs => ?_
    rcases le_or_gt 2 |s| with h | h
    · exact hfar s h
    · obtain rfl | rfl : s = 1 ∨ s = -1 := by
        obtain ⟨hlo, hhi⟩ := abs_lt.1 h
        omega
      · exact h1
      · exact (hout hfar).1 h1
  left
  have hm1 : R (-1) ≠ 0 := fun h => h1 ((hout hfar).2 h)
  have hS : ∀ s : ℤ, R s ≠ 0 → s ∈ ({0, 1, -1} : Finset ℤ) := fun s hs => by
    obtain ⟨hlo, hhi⟩ := abs_lt.1 (lt_of_not_ge fun h => hs (hfar s h))
    simp only [mem_insert, mem_singleton]
    omega
  have hle := card_zero_le_sum_card hW hE hS hP hq (by simp) hx
  rw [erase_insert (by decide), sum_pair (show (1 : ℤ) ≠ -1 by decide)] at hle
  obtain ⟨hone, hr0⟩ := shift_difference_eq_one hW hE hσ₀ hσ hP hq hS hle h1 hm1
  have hqP : q < P := by
    rcases lt_trichotomy q P with h | rfl | h
    · exact h
    · obtain rfl : q = 1 := by simpa using hco
      exact absurd (by rw [Subsingleton.elim (π x) x]) hx
    · exfalso
      have h₁ : ((P + q : ℕ) : ℤ) / q = 1 := by
        rw [Int.ediv_eq_iff_of_pos (by exact_mod_cast hq)]
        omega
      have := hone _ (by rw [h₁]; rfl)
      rw [h₁, show ((P + q : ℕ) : ℤ) = (q : ℤ) + P by push_cast; ring, hσ,
        Int.ediv_self (by omega)] at this
      have := (shift_natCast hσ₀ hσ hP q).1
      omega
  exact eq_two_of_blocks_eq hq hqP hco fun y hy hy' =>
    card_blockLabels_one_eq_neg_one hW hE hσ₀ hσ hq hqP hS h1 hm1 hone hr0 hy hy'

end FarFloer.Cosmetic
