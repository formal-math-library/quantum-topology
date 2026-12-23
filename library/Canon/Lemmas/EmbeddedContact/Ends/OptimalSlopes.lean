/-
Degrees of ends with the largest bound for the windings of their strands.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LargestWrithe

/-!
# A partition with the largest writhe bound

For every total multiplicity there are degrees of ends for which the bound for the windings of their
strands is twice the sum of the values of a concave function above the floors of the multiples of
the rotation number.  So sheets that turn round each other as often as these strands have large
slopes.

## Main results

* `EmbeddedContact.Ends.exists_writheBound_eq`: these degrees.
* `EmbeddedContact.Ends.floor_le_sum_range`: the slopes of sheets that turn as often.
-/

open Finset

namespace EmbeddedContact.Ends

private theorem exists_partBound_eq (θ : ℝ) (n : ℕ) : ∃ (m : ℕ) (b : ℕ → ℕ) (δ : ℕ → ℝ),
    (∀ i, 0 < b i) ∧ ∑ i ∈ range m, b i = n ∧ ∑ i ∈ range m, ⌊b i * θ⌋ = ⌊n * θ⌋ ∧
    AntitoneOn δ (Set.Iio n) ∧ (∀ l < n, δ l ≤ θ) ∧ ∑ l ∈ range n, δ l = ⌊n * θ⌋ ∧
    (∀ k ≤ n, (⌊k * θ⌋ : ℝ) ≤ ∑ l ∈ range k, δ l) ∧
    2 * ∑ k ∈ range n, ∑ l ∈ range k, δ l = partBound θ b (range m) ∧
    ∀ r : ℝ, (∀ c : ℕ, 0 < c → c ≤ n → r * c ≤ ⌊n * θ⌋ - ⌊(n - c : ℕ) * θ⌋) →
      (∀ i < m, r ≤ ⌊b i * θ⌋ / b i) ∧ ∀ l < n, r ≤ δ l := by
  induction n using Nat.strong_induction_on with | _ n ih
  obtain rfl | hn := n.eq_zero_or_pos
  · exact ⟨0, 1, 0, by simp [partBound, AntitoneOn]⟩
  -- the last end has the smallest slope
  obtain ⟨c, hc, hmin⟩ := exists_min_image (Icc 1 n)
    (fun c : ℕ => ((⌊n * θ⌋ - ⌊(n - c : ℕ) * θ⌋ : ℤ) : ℝ) / c) ⟨1, by simp; lia⟩
  obtain ⟨hc0, hcn⟩ := mem_Icc.1 hc
  obtain ⟨m, b, δ, hb, hbn, hf, hδ, hδθ, hs, hfl, hsum, hr⟩ := ih (n - c) (by lia)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hcn
  rw [Nat.add_sub_cancel] at *
  set r : ℝ := ((⌊(k + c : ℕ) * θ⌋ - ⌊k * θ⌋ : ℤ) : ℝ) / c with hr0
  have hc0' : (0 : ℝ) < c := mod_cast hc0
  have hrd (d : ℕ) (hd : 0 < d) (hdn : d ≤ k + c) :
      r * d ≤ ⌊(k + c : ℕ) * θ⌋ - ⌊(k + c - d : ℕ) * θ⌋ := by
    have h := hmin d (mem_Icc.2 ⟨hd, hdn⟩)
    rw [le_div_iff₀ (mod_cast hd)] at h
    exact_mod_cast h
  have hrc : c * r = ⌊(k + c : ℕ) * θ⌋ - ⌊k * θ⌋ := by
    rw [hr0, mul_div_cancel₀ _ hc0'.ne']
    push_cast
    rfl
  have hrθ : r ≤ θ := by
    have h := hrd (k + c) hn le_rfl
    rw [Nat.sub_self, Nat.cast_zero, zero_mul, Int.floor_zero, Int.cast_zero, sub_zero] at h
    have h1 := h.trans (Int.floor_le _)
    rw [mul_comm] at h1
    exact le_of_mul_le_mul_left h1 (mod_cast hn)
  have hfc : ⌊(k + c : ℕ) * θ⌋ = ⌊k * θ⌋ + ⌊c * θ⌋ := by
    refine le_antisymm ?_ ?_
    · have h : ⌊(k + c : ℕ) * θ⌋ - ⌊k * θ⌋ ≤ ⌊c * θ⌋ := by
        rw [Int.le_floor]
        push_cast at hrc ⊢
        nlinarith
      linarith
    · rw [Int.le_floor]
      push_cast
      linarith [Int.floor_le (k * θ), Int.floor_le (c * θ)]
  obtain ⟨hrb, hrδ⟩ := hr r fun d hd hdk => by
    have h := hrd (c + d) (by lia) (by lia)
    rw [show k + c - (c + d) = k - d by lia] at h
    push_cast at h hrc ⊢
    linarith
  have hbm (i : ℕ) (hi : i ∈ range m) : Function.update b m c i = b i :=
    Function.update_of_ne (mem_range.1 hi).ne _ _
  let δ' (l : ℕ) : ℝ := if l < k then δ l else r
  have hle (j : ℕ) (hj : j ≤ k) : ∑ l ∈ range j, δ' l = ∑ l ∈ range j, δ l :=
    sum_congr rfl fun l hl => if_pos ((mem_range.1 hl).trans_le hj)
  have hadd (j : ℕ) : ∑ l ∈ range (k + j), δ' l = ⌊k * θ⌋ + j * r := by
    rw [sum_range_add, hle k le_rfl, hs, sum_congr rfl fun l _ => if_neg (by lia), sum_const,
      card_range, nsmul_eq_mul]
  have hb' (i : ℕ) : 0 < Function.update b m c i := by
    obtain rfl | hi := eq_or_ne i m
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hi]
      exact hb i
  have hrc' : c * r = ⌊c * θ⌋ := by rw [hrc, hfc]; push_cast; ring
  have hfm : ∑ i ∈ range m, ⌊Function.update b m c i * θ⌋ = ⌊k * θ⌋ :=
    (sum_congr rfl fun i hi => by rw [hbm i hi]).trans hf
  refine ⟨m + 1, Function.update b m c, δ', hb', ?_, ?_, fun i hi l hl hil => ?_,
    fun l hl => ?_, ?_, fun j hj => ?_, ?_, fun r' hr' => ?_⟩
  · rw [sum_range_succ, sum_congr rfl hbm, hbn, Function.update_self]
  · rw [sum_range_succ, hfm, Function.update_self, hfc]
  · by_cases hlk : l < k
    · simpa only [δ', if_pos hlk, if_pos (hil.trans_lt hlk)] using hδ (hil.trans_lt hlk) hlk hil
    · by_cases hik : i < k
      · simpa only [δ', if_neg hlk, if_pos hik] using hrδ i hik
      · simp only [δ', if_neg hlk, if_neg hik, le_rfl]
  · by_cases hlk : l < k
    · simpa only [δ', if_pos hlk] using hδθ l hlk
    · simpa only [δ', if_neg hlk] using hrθ
  · rw [hadd, hrc]
    ring
  · obtain hjk | hjk := le_or_gt j k
    · exact (hfl j hjk).trans_eq (hle j hjk).symm
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hjk
      rw [add_assoc] at hj ⊢
      rw [hadd]
      obtain hic | hic := (Nat.add_le_add_iff_left.1 hj).eq_or_lt
      · rw [hic, hrc]
        linarith
      · have h := hrd (c - (i + 1)) (by lia) (by lia)
        rw [show k + c - (c - (i + 1)) = k + (i + 1) by lia, Nat.cast_sub hic.le] at h
        linarith
  · have hsq (b : ℕ) : 2 * ∑ j ∈ range b, (j : ℝ) = b * (b - 1) := by
      induction b with
      | zero => simp
      | succ b ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
    have hbm' : partBound θ (Function.update b m c) (range m) = partBound θ b (range m) := by
      rw [partBound, partBound]
      congr 1
      · exact sum_congr rfl fun i hi => by rw [hbm i hi]
      · exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
          rw [hbm i hi, hbm j (mem_of_mem_erase hj)]
    rw [range_add_one, partBound_insert hb' notMem_range_self fun i hi => ?_, hbm',
      Function.update_self, hfm, sum_range_add,
      sum_congr rfl fun j hj => hle j (mem_range.1 hj).le, mul_add, hsum]
    · simp only [hadd, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul]
      push_cast
      linear_combination r * hsq c + (c - 1) * hrc'
    · rw [Function.update_self, hbm i hi, ← hrc', mul_div_cancel_left₀ _ hc0'.ne']
      exact hrb i (mem_range.1 hi)
  · have h := hr' c hc0 (by lia)
    rw [Nat.add_sub_cancel, ← hrc, mul_comm] at h
    replace h := le_of_mul_le_mul_left h hc0'
    refine ⟨fun i hi => ?_, fun l hl => ?_⟩
    · obtain rfl | him := eq_or_ne i m
      · rwa [Function.update_self, ← hrc', mul_div_cancel_left₀ _ hc0'.ne']
      · rw [Function.update_of_ne him]
        exact h.trans (hrb i (by lia))
    · by_cases hlk : l < k
      · simpa only [δ', if_pos hlk] using h.trans (hrδ l hlk)
      · simpa only [δ', if_neg hlk] using h

/-- **Degrees with the largest bound** for the windings of the strands. -/
theorem exists_writheBound_eq (θ : ℝ) (n : ℕ) : ∃ (m : ℕ) (b : Fin m → ℕ) (δ : ℕ → ℝ),
    (∀ i, 0 < b i) ∧ ∑ i, b i = n ∧ AntitoneOn δ (Set.Iio n) ∧ (∀ l < n, δ l ≤ θ) ∧
    (∀ k ≤ n, (⌊k * θ⌋ : ℝ) ≤ ∑ l ∈ range k, δ l) ∧
    2 * ∑ k ∈ range n, ∑ l ∈ range k, δ l = writheBound θ b := by
  obtain ⟨m, b, δ, hb, hbn, -, hδ, hδθ, -, hfl, hsum, -⟩ := exists_partBound_eq θ n
  refine ⟨m, fun i => b i, δ, fun i => hb i, (Fin.sum_univ_eq_sum_range b m).trans hbn, hδ, hδθ,
    hfl, hsum.trans (congrArg _ ?_)⟩
  have h (i : Fin m) (f : ℕ → ℤ) :
      ∑ j : Fin m with j ≠ i, f j = ∑ j ∈ (range m).erase i, f j := by
    rw [sum_erase_eq_sub (mem_range.2 i.2), filter_ne', sum_erase_eq_sub (mem_univ _),
      Fin.sum_univ_eq_sum_range]
  rw [partBound, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  simp only [← h, writheBound]
  congr!

/-- A polygon lies below a concave one if its corners do so. -/
theorem sum_range_le_of_antitoneOn {n : ℕ} {δ δ' : ℕ → ℝ} (hδ' : AntitoneOn δ' (Set.Iio n))
    (h : ∀ k ≤ n, (k < n → δ k < δ (k - 1)) → ∑ l ∈ range k, δ l ≤ ∑ l ∈ range k, δ' l) {k : ℕ}
    (hk : k ≤ n) : ∑ l ∈ range k, δ l ≤ ∑ l ∈ range k, δ' l := by
  classical
  let g (k : ℕ) : ℝ := ∑ l ∈ range k, (δ l - δ' l)
  have hg (k : ℕ) : g k = ∑ l ∈ range k, δ l - ∑ l ∈ range k, δ' l := sum_sub_distrib _ _
  have h0 : ∃ k ≤ n, ∀ j ≤ n, g j ≤ g k := by
    obtain ⟨k, hk, h0⟩ := exists_max_image (range (n + 1)) g ⟨0, by simp⟩
    exact ⟨k, by simpa [Nat.lt_succ_iff] using hk, fun j hj => h0 j (by simpa [Nat.lt_succ_iff])⟩
  obtain ⟨hm, hmax⟩ := Nat.find_spec h0
  set m := Nat.find h0
  suffices hm0 : g m ≤ 0 by linarith [hg k, hmax k hk]
  obtain h1 | ⟨j, h1⟩ : m = 0 ∨ ∃ j, m = j + 1 := by cases m <;> simp
  · rw [h1]
    exact (sum_range_zero _).le
  have h2 : g j < g m := by
    have h2 := Nat.find_min h0 (m := j) (by lia)
    push Not at h2
    obtain ⟨i, hi, h3⟩ := h2 (by lia)
    exact h3.trans_le (hmax i hi)
  have h3 : δ' j < δ j := by
    rw [h1, show g (j + 1) = g j + (δ j - δ' j) from sum_range_succ _ _] at h2
    linarith
  have h4 := h m hm fun hmn => by
    have h4 := hmax (m + 1) hmn
    rw [show g (m + 1) = g m + (δ m - δ' m) from sum_range_succ _ _] at h4
    have h5 := hδ' (Set.mem_Iio.2 (show j < n by lia)) (Set.mem_Iio.2 hmn) (by lia)
    rw [show m - 1 = j by lia]
    linarith
  rw [hg]
  linarith

/-- **Slopes with the largest sum.** If the corners of a polygon lie below the floors of the
multiples of `θ`, and the sum of its values reaches the bounds for the windings of strands, then the
polygon lies above the floors. -/
theorem floor_le_sum_range {θ : ℝ} {n : ℕ} {δ : ℕ → ℝ}
    (h : ∀ k ≤ n, (k < n → δ k < δ (k - 1)) → ∑ l ∈ range k, δ l ≤ ⌊k * θ⌋) {W : ℤ}
    (hW : (W : ℝ) ≤ 2 * ∑ k ∈ range n, ∑ l ∈ range k, δ l)
    (hb : ∀ (l : ℕ) (b : Fin l → ℕ), (∀ i, 0 < b i) → ∑ i, b i = n → writheBound θ b ≤ W) {k : ℕ}
    (hk : k < n) : (⌊k * θ⌋ : ℝ) ≤ ∑ l ∈ range k, δ l ∧
      (⌊(k + 1 : ℕ) * θ⌋ : ℝ) ≤ ∑ l ∈ range k, δ l + θ := by
  obtain ⟨m, b, δ', hb0, hbn, hδ', hδθ, hfl, hsum⟩ := exists_writheBound_eq θ n
  have h1 (k : ℕ) (hk : k ∈ range n) : ∑ l ∈ range k, δ l ≤ ∑ l ∈ range k, δ' l :=
    sum_range_le_of_antitoneOn hδ' (fun k hk h' => (h k hk h').trans (hfl k hk))
      (mem_range.1 hk).le
  have h2 : (writheBound θ b : ℝ) ≤ W := mod_cast hb m b hb0 hbn
  have h3 := (sum_eq_sum_iff_of_le h1).1 ((sum_le_sum h1).antisymm (by linarith)) k
    (mem_range.2 hk)
  have h4 := hfl (k + 1) hk
  rw [sum_range_succ] at h4
  exact ⟨(hfl k hk.le).trans_eq h3.symm, by linarith [hδθ k hk]⟩

end EmbeddedContact.Ends
