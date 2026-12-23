import Canon.Lemmas.EmbeddedContact.Ends.WritheArithmetic
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Winding
import Mathlib.Tactic.LinearCombination

/-!
# The partition with the largest writhe bound

The ends of a curve at one orbit give a partition of their total multiplicity.  The bound for the
windings of their strands is twice the sum of the values of a concave function at the multiplicities
below the total one.  If the curve reaches the index bound, this function lies above the floors of
the multiples of the rotation number, so no other partition has a larger bound.

## Main results

* `EmbeddedContact.Ends.writheBound_le`
-/

open Finset

namespace EmbeddedContact.Ends

variable {θ : ℝ}

/-- Partial sums of an antitone sequence lie above their chords. -/
theorem chord_le_sum {δ : ℕ → ℝ} {m b : ℕ} (hδ : AntitoneOn δ (Set.Iio (m + b))) :
    (b + 1) * ∑ l ∈ range m, δ l + (b - 1) * ∑ l ∈ range (m + b), δ l ≤
      2 * ∑ k ∈ range b, ∑ l ∈ range (m + k), δ l := by
  let D (j : ℕ) : ℝ := ∑ l ∈ range j, δ (m + l)
  have hD (j : ℕ) : ∑ l ∈ range (m + j), δ l = ∑ l ∈ range m, δ l + D j := sum_range_add _ _ _
  have h : (b - 1) * D b ≤ 2 * ∑ k ∈ range b, D k := by
    obtain _ | n := b
    · simp [D]
    rw [sum_range_succ', two_mul, show D 0 = 0 from rfl, add_zero]
    nth_rw 2 [← sum_range_reflect]
    rw [← sum_add_distrib]
    calc ((n + 1 : ℕ) - 1 : ℝ) * D (n + 1) = ∑ k ∈ range n, D (n + 1) := by simp
      _ ≤ _ := sum_le_sum fun k hk => ?_
    have hk' := mem_range.1 hk
    rw [show n + 1 = n - 1 - k + 1 + (k + 1) by lia, add_comm (D (k + 1))]
    refine (sum_range_add _ _ _).trans_le ((add_le_add_iff_left _).2 (sum_le_sum fun l hl => ?_))
    have hl' := mem_range.1 hl
    exact hδ (Set.mem_Iio.2 (by lia)) (Set.mem_Iio.2 (by lia)) (by lia)
  simp only [hD, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  linarith

/-- Concave functions above the floors bound the windings of all ends. -/
theorem partBound_le_two_mul_sum {ι : Type*} [DecidableEq ι] {a : ι → ℕ} (ha : ∀ i, 0 < a i)
    {δ : ℕ → ℝ} {A : ℕ} (hδ : AntitoneOn δ (Set.Iio A))
    (h : ∀ k ≤ A, (⌊k * θ⌋ : ℝ) ≤ ∑ l ∈ range k, δ l) (s : Finset ι) : ∑ i ∈ s, a i ≤ A →
      (partBound θ a s : ℝ) ≤ 2 * ∑ k ∈ range (∑ i ∈ s, a i), ∑ l ∈ range k, δ l := by
  refine Finset.induction_on_min_value (fun i => (⌊a i * θ⌋ : ℝ) / a i) s (by simp [partBound])
    fun n s hn hmin ih hA => ?_
  rw [sum_insert hn, add_comm] at hA ⊢
  have h1 := chord_le_sum (hδ.mono (Set.Iio_subset_Iio hA))
  have h2 := ih (by lia)
  have h3 : ((∑ i ∈ s, ⌊a i * θ⌋ : ℤ) : ℝ) ≤ ∑ l ∈ range (∑ i ∈ s, a i), δ l :=
    (Int.cast_le.2 (sum_floor_le a s)).trans (h _ (by lia))
  have h4 : ((∑ i ∈ s, ⌊a i * θ⌋ + ⌊a n * θ⌋ : ℤ) : ℝ) ≤
      ∑ l ∈ range (∑ i ∈ s, a i + a n), δ l := by
    refine le_trans (Int.cast_le.2 ?_) (h _ hA)
    have h := sum_floor_le (θ := θ) a (insert n s)
    rwa [sum_insert hn, sum_insert hn, add_comm, add_comm (a n)] at h
  have hb : (1 : ℝ) ≤ a n := mod_cast ha n
  rw [partBound_insert ha hn hmin, sum_range_add]
  push_cast at h3 h4 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ a n + 1),
    mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ a n - 1)]

/-- Where the inequality `add_sum_le_sum` for an end with the smallest slope is an equality, the
floors lie below the slope. -/
theorem floor_le_add_mul {m b j : ℕ} {f : ℤ} (hf : f ≤ ⌊m * θ⌋)
    (h : ∑ k ∈ range b, (⌊(m + k + 1 : ℕ) * θ⌋ + ⌈(m + k + 1 : ℕ) * θ⌉) ≤
      ((b : ℤ) - 1) * ⌊b * θ⌋ + (⌊b * θ⌋ + ⌈b * θ⌉) + 2 * b * f) (hj : 0 < j) (hjb : j ≤ b) :
    (⌊(m + j : ℕ) * θ⌋ : ℝ) ≤ f + j * (⌊b * θ⌋ / b) := by
  have hfm : (f : ℝ) ≤ m * θ := Int.le_floor.1 hf
  have h1 (k : ℕ) : ⌊k * θ⌋ + f ≤ ⌊(m + k : ℕ) * θ⌋ := by
    rw [← Int.floor_add_intCast]
    exact Int.floor_le_floor (by push_cast; linarith)
  have h2 (k : ℕ) : ⌈k * θ⌉ + f ≤ ⌈(m + k : ℕ) * θ⌉ := by
    rw [← Int.ceil_add_intCast]
    exact Int.ceil_le_ceil (by push_cast; linarith)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hj.trans_le hjb).ne'
  let g (k : ℕ) : ℤ := ⌊(m + k + 1 : ℕ) * θ⌋ + ⌈(m + (n - 1 - k) + 1 : ℕ) * θ⌉ -
    (⌊(n + 1 : ℕ) * θ⌋ + 2 * f)
  have hg (k : ℕ) (hk : k ∈ range n) : 0 ≤ g k := by
    have hk' := mem_range.1 hk
    have e : ((n + 1 : ℕ) : ℝ) * θ = (k + 1 : ℕ) * θ + (n - 1 - k + 1 : ℕ) * θ := by
      rw [← add_mul, ← Nat.cast_add]
      congr 2
      lia
    have h3 : ⌊(n + 1 : ℕ) * θ⌋ ≤ ⌊(k + 1 : ℕ) * θ⌋ + ⌈(n - 1 - k + 1 : ℕ) * θ⌉ := by
      rw [e, ← Int.floor_add_intCast]
      exact Int.floor_le_floor (by gcongr; exact Int.le_ceil _)
    have h4 := h1 (k + 1)
    have h5 := h2 (n - 1 - k + 1)
    simp only [← add_assoc] at h4 h5
    lia
  have hs : ∑ k ∈ range n, g k + (⌊(m + n + 1 : ℕ) * θ⌋ + ⌈(m + n + 1 : ℕ) * θ⌉) ≤
      ⌊(n + 1 : ℕ) * θ⌋ + ⌈(n + 1 : ℕ) * θ⌉ + 2 * f := by
    rw [sum_range_succ, sum_add_distrib,
      ← sum_range_reflect (fun k => ⌈(m + k + 1 : ℕ) * θ⌉) n, ← sum_add_distrib] at h
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    push_cast at h ⊢
    linarith
  have h6 := h1 (n + 1)
  have h7 := h2 (n + 1)
  simp only [← add_assoc] at h6 h7
  have hq : (⌊(n + 1 : ℕ) * θ⌋ : ℝ) = (n + 1) * (⌊(n + 1 : ℕ) * θ⌋ / (n + 1 : ℕ)) := by
    push_cast
    field_simp
  have hθ : (⌊(n + 1 : ℕ) * θ⌋ : ℝ) / (n + 1 : ℕ) ≤ θ :=
    (div_le_iff₀' (by positivity)).2 (Int.floor_le _)
  obtain rfl | hjn := hjb.eq_or_lt
  · have h8 : ⌊(m + n + 1 : ℕ) * θ⌋ ≤ f + ⌊(n + 1 : ℕ) * θ⌋ := by linarith [sum_nonneg hg]
    refine (Int.cast_le.2 h8).trans ?_
    push_cast at hq ⊢
    linarith
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have hk : k ∈ range n := mem_range.2 (by lia)
    have h8 := single_le_sum hg hk
    have h9 := h2 (n - 1 - k + 1)
    simp only [← add_assoc] at h9
    have h10 : ⌊(m + k + 1 : ℕ) * θ⌋ ≤ f + ⌊(n + 1 : ℕ) * θ⌋ - ⌈(n - 1 - k + 1 : ℕ) * θ⌉ := by
      lia
    have h11 : ((n : ℝ) - k) * θ ≤ ⌈(n - 1 - k + 1 : ℕ) * θ⌉ := by
      refine le_trans (le_of_eq ?_) (Int.le_ceil _)
      rw [show n - 1 - k + 1 = n - k by lia, Nat.cast_sub (by lia)]
    have h12 : ((k : ℝ) < n) := mod_cast mem_range.1 hk
    refine (Int.cast_le.2 h10).trans ?_
    push_cast at hq hθ h11 ⊢
    nlinarith

/-- Where the index bound is reached, the bound for the windings is twice the sum of the values of a
concave function above the floors. -/
theorem exists_slopes {ι : Type*} [DecidableEq ι] {a : ι → ℕ} (ha : ∀ i, 0 < a i) (s : Finset ι) :
    ∑ k ∈ range (∑ i ∈ s, a i), (⌊(k + 1 : ℕ) * θ⌋ + ⌈(k + 1 : ℕ) * θ⌉) ≤
        partBound θ a s + ∑ i ∈ s, (⌊a i * θ⌋ + ⌈a i * θ⌉) →
      ∃ δ : ℕ → ℝ, AntitoneOn δ (Set.Iio (∑ i ∈ s, a i)) ∧
        (∀ l < ∑ i ∈ s, a i, ∃ i ∈ s, δ l = ⌊a i * θ⌋ / a i) ∧
        ∑ l ∈ range (∑ i ∈ s, a i), δ l = (∑ i ∈ s, ⌊a i * θ⌋ : ℤ) ∧
        (∀ k ≤ ∑ i ∈ s, a i, (⌊k * θ⌋ : ℝ) ≤ ∑ l ∈ range k, δ l) ∧
        2 * ∑ k ∈ range (∑ i ∈ s, a i), ∑ l ∈ range k, δ l = partBound θ a s := by
  refine Finset.induction_on_min_value (fun i => (⌊a i * θ⌋ : ℝ) / a i) s
    (fun _ => ⟨0, fun _ _ _ _ _ => le_rfl, by simp [partBound]⟩) fun n s hn hmin ih h => ?_
  have hb := ha n
  have hm := sum_floor_le (θ := θ) a s
  have h1 := add_sum_le_sum hb θ hm
  have h2 := partBound_add_le (θ := θ) ha s
  rw [partBound_insert ha hn hmin, sum_insert hn, sum_insert hn, add_comm (a n), sum_range_add] at h
  obtain ⟨δ, hδ, hδs, hf, hfl, hsum⟩ := ih (by linarith)
  rw [partBound_insert ha hn hmin, sum_insert hn, sum_insert hn, add_comm (a n)]
  generalize ∑ i ∈ s, a i = m at *
  generalize ∑ i ∈ s, ⌊a i * θ⌋ = f at *
  let r : ℝ := ⌊a n * θ⌋ / a n
  let δ' (l : ℕ) : ℝ := if l < m then δ l else r
  have hle (k : ℕ) (hk : k ≤ m) : ∑ l ∈ range k, δ' l = ∑ l ∈ range k, δ l :=
    sum_congr rfl fun l hl => if_pos ((mem_range.1 hl).trans_le hk)
  have hadd (j : ℕ) : ∑ l ∈ range (m + j), δ' l = f + j * r := by
    rw [sum_range_add, hle m le_rfl, hf, sum_congr rfl fun l _ => if_neg (by lia), sum_const,
      card_range, nsmul_eq_mul]
  have hr : a n * r = ⌊a n * θ⌋ := mul_div_cancel₀ _ (mod_cast hb.ne')
  refine ⟨δ', fun k hk l hl hkl => ?_, fun l hl => ?_, ?_, fun k hk => ?_, ?_⟩
  · by_cases hlm : l < m
    · simpa only [δ', if_pos hlm, if_pos (hkl.trans_lt hlm)] using hδ (hkl.trans_lt hlm) hlm hkl
    · by_cases hkm : k < m
      · obtain ⟨i, hi, e⟩ := hδs k hkm
        simpa only [δ', if_neg hlm, if_pos hkm, e] using hmin i hi
      · simp only [δ', if_neg hlm, if_neg hkm, le_rfl]
  · by_cases hlm : l < m
    · obtain ⟨i, hi, e⟩ := hδs l hlm
      exact ⟨i, mem_insert_of_mem hi, (if_pos hlm).trans e⟩
    · exact ⟨n, mem_insert_self n s, if_neg hlm⟩
  · rw [hadd, hr, add_comm]
    push_cast
    rfl
  · obtain hkm | hkm := le_or_gt k m
    · exact (hfl k hkm).trans_eq (hle k hkm).symm
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hkm
      rw [add_assoc, hadd]
      exact floor_le_add_mul hm (by linarith) j.succ_pos (by lia)
  · have hsq (b : ℕ) : 2 * ∑ j ∈ range b, (j : ℝ) = b * (b - 1) := by
      induction b with
      | zero => simp
      | succ b ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
    rw [sum_range_add, sum_congr rfl fun k hk => hle k (mem_range.1 hk).le, mul_add, hsum]
    simp only [hadd, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul]
    push_cast
    linear_combination r * hsq (a n) + (a n - 1) * hr

open Classical in
theorem writheBound_eq_partBound {ι : Type*} [Fintype ι] (a : ι → ℕ) :
    writheBound θ a = partBound θ a univ := by
  simp only [writheBound, partBound, filter_ne']

/-- **The partition with the largest bound.** If the index bound for the ends of degrees `a` is
reached, no other ends of the same total degree can turn round each other more often. -/
theorem writheBound_le {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℕ} {b : κ → ℕ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hab : ∑ j, b j = ∑ i, a i)
    (h : ∑ k ∈ Finset.Icc 1 (∑ i, a i), (⌊k * θ⌋ + ⌈k * θ⌉) - ∑ i, (⌊a i * θ⌋ + ⌈a i * θ⌉) ≤
      writheBound θ a) : writheBound θ b ≤ writheBound θ a := by
  classical
  rw [sum_Icc_one fun k => ⌊k * θ⌋ + ⌈k * θ⌉, writheBound_eq_partBound] at h
  obtain ⟨δ, hδ, -, -, hfl, hsum⟩ := exists_slopes (θ := θ) ha univ (by linarith)
  have := partBound_le_two_mul_sum hb hδ hfl univ hab.le
  rw [hab, hsum] at this
  rw [writheBound_eq_partBound, writheBound_eq_partBound]
  exact_mod_cast this

end EmbeddedContact.Ends
