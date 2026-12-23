/-
Admissible groups of domains have a positive area for which all of them have area zero.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Positive areas for admissible groups of domains

Lemma 4.12 of Ozsváth and Szabó, as linear algebra: if a group of functions on a finite set of
regions has no non-zero element without negative value, then some positive weights give every
element total weight zero.  This is Gordan's alternative, proved here by removing one coordinate
at a time, over any linearly ordered field.

## Main results

* `FloerAnalysis.Diag.exists_pos_sum_mul_eq_zero`: the alternative for a linear subspace.
* `FloerAnalysis.Diag.exists_pos_area`: the positive area of an admissible group.
* `FloerAnalysis.Diag.eq_zero_of_pos_area`: the converse.
-/

open Finset Function

noncomputable section

namespace FloerAnalysis.Diag

section Field

variable {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq ι]

/-- Gordan's alternative on the coordinates in `s`. -/
private theorem exists_pos_on_of_noNonneg (s : Finset ι) :
    ∀ W : Submodule K (ι → K), (∀ w ∈ W, (∀ j, j ∉ s → w j = 0) ∧ ((∀ j ∈ s, 0 ≤ w j) → w = 0)) →
      ∃ a : ι → K, (∀ j ∈ s, 0 < a j) ∧ ∀ w ∈ W, ∑ j ∈ s, a j * w j = 0 := by
  induction s using Finset.strongInduction with
  | _ s ih =>
    intro W hW
    by_cases hgood : ∃ i ∈ s, ∃ w ∈ W, (∀ j ∈ s, j ≠ i → 0 ≤ w j) ∧ w i < 0
    · obtain ⟨i, hi, w, hw, hwnn, hwi⟩ := hgood
      obtain ⟨a, ha, ha0⟩ := ih (s.erase i) (erase_ssubset hi)
        (W ⊓ LinearMap.ker (LinearMap.proj i : (ι → K) →ₗ[K] K)) (by
          rintro v ⟨hv, hvi⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply] at hvi
          refine ⟨fun j hj => ?_, fun h => (hW v hv).2 fun j hj => ?_⟩
          · by_cases hji : j = i
            · exact hji ▸ hvi
            · exact (hW v hv).1 j fun h => hj (mem_erase.2 ⟨hji, h⟩)
          · by_cases hji : j = i
            · exact (hji ▸ hvi).ge
            · exact h j (mem_erase.2 ⟨hji, hj⟩))
      have hpos : 0 < ∑ j ∈ s.erase i, a j * w j := by
        have hnn : ∀ j ∈ s.erase i, 0 ≤ a j * w j := fun j hj =>
          mul_nonneg (ha j hj).le (hwnn j (mem_of_mem_erase hj) (ne_of_mem_erase hj))
        refine (sum_nonneg hnn).lt_of_ne fun h0 => ?_
        have hz : ∀ j ∈ s.erase i, w j = 0 := fun j hj =>
          (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg hnn).1 h0.symm j hj)).resolve_left
            (ha j hj).ne'
        have hneg := (hW (-w) (W.neg_mem hw)).2 fun j hj => by
          by_cases hji : j = i
          · simp [hji, hwi.le]
          · simp [hz j (mem_erase.2 ⟨hji, hj⟩)]
        exact hwi.ne (by simpa using congrFun hneg i)
      set c := -(∑ j ∈ s.erase i, a j * w j) / w i with hc
      have hcpos : 0 < c := div_pos_of_neg_of_neg (neg_lt_zero.2 hpos) hwi
      refine ⟨update a i c, fun j hj => ?_, fun v hv => ?_⟩
      · by_cases hji : j = i
        · simp [hji, hcpos]
        · simp [update_of_ne hji, ha j (mem_erase.2 ⟨hji, hj⟩)]
      · have hv' : v - (v i / w i) • w ∈ W ⊓ LinearMap.ker (LinearMap.proj i : (ι → K) →ₗ[K] K) := by
          refine ⟨W.sub_mem hv (W.smul_mem _ hw), ?_⟩
          simp [hwi.ne]
        have h1 := ha0 _ hv'
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib] at h1
        have h2 : ∑ j ∈ s.erase i, a j * v j = v i / w i * ∑ j ∈ s.erase i, a j * w j := by
          rw [sub_eq_zero.1 h1, mul_sum]
          exact sum_congr rfl fun j _ => by ring
        rw [← add_sum_erase s _ hi, update_self, sum_congr rfl fun j hj => by
          rw [update_of_ne (ne_of_mem_erase hj)], h2, hc]
        field_simp
        ring
    · simp only [not_exists, not_and] at hgood
      rcases s.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, by simp, by simp⟩
      by_cases hone : ∃ i, s = {i}
      · obtain ⟨i, rfl⟩ := hone
        refine ⟨fun _ => 1, by simp, fun v hv => ?_⟩
        rcases le_total 0 (v i) with h | h
        · simp [(hW v hv).2 (by simpa using h)]
        · have := (hW (-v) (W.neg_mem hv)).2 (by simpa using h)
          simp [neg_eq_zero.1 this]
      -- forgetting any one coordinate leaves the alternative true
      have hex : ∀ i ∈ s, ∃ a : ι → K, (∀ j ∈ s.erase i, 0 < a j) ∧ a i = 0 ∧
          ∀ w ∈ W, ∑ j ∈ s, a j * w j = 0 := by
        intro i hi
        let π : (ι → K) →ₗ[K] (ι → K) :=
          LinearMap.pi fun j => if j = i then 0 else LinearMap.proj j
        have hπi : ∀ v, π v i = 0 := fun v => by simp [π]
        have hπ : ∀ v j, j ≠ i → π v j = v j := fun v j hj => by simp [π, hj]
        obtain ⟨a, ha, ha0⟩ := ih (s.erase i) (erase_ssubset hi) (W.map π) (by
          rintro _ ⟨v, hv, rfl⟩
          refine ⟨fun j hj => ?_, fun h => ?_⟩
          · by_cases hji : j = i
            · exact hji ▸ hπi v
            · rw [hπ v j hji]
              exact (hW v hv).1 j fun h => hj (mem_erase.2 ⟨hji, h⟩)
          · have hnn : ∀ j ∈ s, j ≠ i → 0 ≤ v j := fun j hj hji =>
              hπ v j hji ▸ h j (mem_erase.2 ⟨hji, hj⟩)
            have hvi : 0 ≤ v i := not_lt.1 (hgood i hi v hv hnn)
            have h0 : v = 0 := (hW v hv).2 fun j hj => by
              by_cases hji : j = i
              · exact hji ▸ hvi
              · exact hnn j hj hji
            rw [h0, map_zero])
        refine ⟨update a i 0, fun j hj => ?_, update_self .., fun w hw => ?_⟩
        · rw [update_of_ne (ne_of_mem_erase hj)]
          exact ha j hj
        · rw [← add_sum_erase s _ hi, update_self, zero_mul, zero_add,
            ← ha0 _ ⟨w, hw, rfl⟩]
          exact sum_congr rfl fun j hj => by
            rw [update_of_ne (ne_of_mem_erase hj), hπ w j (ne_of_mem_erase hj)]
      choose! a ha hai ha0 using hex
      refine ⟨fun j => ∑ i ∈ s, a i j, fun j hj => ?_, fun w hw => ?_⟩
      · obtain ⟨i, hi, hij⟩ : ∃ i ∈ s, i ≠ j := by
          by_contra h
          simp only [not_exists, not_and, not_not] at h
          exact hone ⟨j, eq_singleton_iff_unique_mem.2 ⟨hj, h⟩⟩
        refine sum_pos' (fun i' hi' => ?_) ⟨i, hi, ha i hi j (mem_erase.2 ⟨hij.symm, hj⟩)⟩
        by_cases h : j = i'
        · subst h
          exact (hai j hi').ge
        · exact (ha i' hi' j (mem_erase.2 ⟨h, hj⟩)).le
      · simp only [sum_mul]
        rw [sum_comm]
        exact sum_eq_zero fun i hi => ha0 i hi w hw

omit [DecidableEq ι] in
/-- A subspace of functions on a finite set in which only zero is non-negative is killed by
positive weights. -/
theorem exists_pos_sum_mul_eq_zero [Fintype ι] (W : Submodule K (ι → K))
    (h : ∀ w ∈ W, (∀ j, 0 ≤ w j) → w = 0) :
    ∃ a : ι → K, (∀ j, 0 < a j) ∧ ∀ w ∈ W, ∑ j, a j * w j = 0 := by
  classical
  obtain ⟨a, ha, ha0⟩ := exists_pos_on_of_noNonneg univ W fun w hw =>
    ⟨fun j hj => absurd (mem_univ j) hj, fun hnn => h w hw fun j => hnn j (mem_univ j)⟩
  exact ⟨a, fun j => ha j (mem_univ j), ha0⟩

end Field

variable {R : Type*} [Fintype R]

/-- If the only non-negative element of a group of domains is zero, then there are positive
rational areas of the regions for which every domain of the group has area zero. -/
theorem exists_pos_area (P : AddSubgroup (R → ℤ)) (h : ∀ D ∈ P, (∀ r, 0 ≤ D r) → D = 0) :
    ∃ a : R → ℚ, (∀ r, 0 < a r) ∧ ∀ D ∈ P, ∑ r, a r * (D r : ℚ) = 0 := by
  set T : Set (R → ℚ) := (fun D r => (D r : ℚ)) '' (P : Set (R → ℤ))
  have hmult : ∀ w ∈ Submodule.span ℚ T, ∃ n : ℕ, 0 < n ∧ ∃ D ∈ P, ∀ r, (D r : ℚ) = n * w r := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨D, hD, rfl⟩ := hw
      exact ⟨1, one_pos, D, hD, fun r => by simp⟩
    | zero => exact ⟨1, one_pos, 0, P.zero_mem, fun r => by simp⟩
    | add w w' _ _ ihw ihw' =>
      obtain ⟨n, hn, D, hD, hDw⟩ := ihw
      obtain ⟨n', hn', D', hD', hDw'⟩ := ihw'
      refine ⟨n * n', Nat.mul_pos hn hn', (n' : ℤ) • D + (n : ℤ) • D',
        P.add_mem (P.zsmul_mem hD _) (P.zsmul_mem hD' _), fun r => ?_⟩
      simp [hDw r, hDw' r]
      ring
    | smul c w _ ihw =>
      obtain ⟨n, hn, D, hD, hDw⟩ := ihw
      refine ⟨n * c.den, Nat.mul_pos hn c.den_pos, c.num • D, P.zsmul_mem hD _, fun r => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, hDw r, Nat.cast_mul]
      rw [← Rat.mul_den_eq_num c]
      ring
  obtain ⟨a, ha, ha0⟩ := exists_pos_sum_mul_eq_zero (Submodule.span ℚ T) fun w hw hnn => by
    obtain ⟨n, hn, D, hD, hDw⟩ := hmult w hw
    have hD0 := h D hD fun r => by
      have : (0 : ℚ) ≤ D r := hDw r ▸ mul_nonneg (Nat.cast_nonneg n) (hnn r)
      exact_mod_cast this
    funext r
    have := hDw r
    rw [hD0] at this
    simpa [hn.ne'] using this.symm
  exact ⟨a, ha, fun D hD => ha0 _ (Submodule.subset_span ⟨D, hD, rfl⟩)⟩

/-- The positive areas may be taken real. -/
theorem exists_pos_real_area (P : AddSubgroup (R → ℤ)) (h : ∀ D ∈ P, (∀ r, 0 ≤ D r) → D = 0) :
    ∃ a : R → ℝ, (∀ r, 0 < a r) ∧ ∀ D ∈ P, ∑ r, a r * (D r : ℝ) = 0 := by
  obtain ⟨a, ha, ha0⟩ := exists_pos_area P h
  refine ⟨fun r => a r, fun r => Rat.cast_pos.2 (ha r), fun D hD => ?_⟩
  have h0 := congrArg (Rat.castHom ℝ) (ha0 D hD)
  simpa [map_sum] using h0

/-- A non-negative domain of area zero for positive areas is zero. -/
theorem eq_zero_of_pos_area {a : R → ℝ} (ha : ∀ r, 0 < a r) {D : R → ℤ} (hD : ∀ r, 0 ≤ D r)
    (h : ∑ r, a r * (D r : ℝ) = 0) : D = 0 := by
  funext r
  have h' := (sum_eq_zero_iff_of_nonneg fun r _ =>
    mul_nonneg (ha r).le (Int.cast_nonneg (hD r))).1 h r (mem_univ r)
  simpa [(ha r).ne'] using h'

end FloerAnalysis.Diag
