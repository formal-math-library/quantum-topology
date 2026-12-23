/-
The string equation at a vertex of torus localisation.
-/
import Canon.Lemmas.AlgebraicGeometry.GromovWitten.Localization.LowGenus
import Canon.Lemmas.AlgebraicGeometry.GromovWitten.Localization.Vertex
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-!
# The string equation at a vertex

A marking without `ψ` on a vertex multiplies it by the sum of the inverses of its flag parameters,
by the string equation of the Hodge integrals.

## Main definitions

* `GromovWitten.markedSum`: the sum of a stable vertex, cut off.

## Main results

* `GromovWitten.markedVertexContribution_replicate_zero`: the string equation at a vertex.
-/

noncomputable section

open Finset

namespace GromovWitten

variable {h m : ℕ} {w : Fin 3 → ℚ} {z : Fin m → ℚ}

/-- The stable sum of a vertex with `l` markings without `ψ`, cut off at `N`. -/
def markedSum (h : ℕ) (w : Fin 3 → ℚ) {m : ℕ} (z : Fin m → ℚ) (l N : ℕ) : ℚ :=
  ∑ k ∈ Fintype.piFinset fun _ : Fin m => range N, (∏ j, (z j)⁻¹ ^ (k j + 1)) *
    hodgeIntegral h (univ.val.map k + Multiset.replicate l 0) (∏ i, dualHodgePolynomial h (w i))

/-- The cut-off does not matter above the dimension. -/
theorem markedSum_eq_of_le (l : ℕ) {N M : ℕ} (hN : 3 * h + m + l < N + 3) (hNM : N ≤ M) :
    markedSum h w z l M = markedSum h w z l N := by
  refine (sum_subset (fun k hk => ?_) fun k hk hk' => ?_).symm
  · exact Fintype.mem_piFinset.2 fun j => range_mono hNM (Fintype.mem_piFinset.1 hk j)
  obtain ⟨j, hj⟩ : ∃ j, N ≤ k j := by
    by_contra hc
    push Not at hc
    exact hk' (Fintype.mem_piFinset.2 fun j => mem_range.2 (hc j))
  refine mul_eq_zero_of_right _ (hodgeIntegral_prod_dualHodgePolynomial_eq_zero h _ w ?_)
  have : k j ≤ ∑ i, k i := single_le_sum (fun i _ => Nat.zero_le _) (mem_univ j)
  simp only [Multiset.card_add, Multiset.card_map, Multiset.card_replicate, card_val,
    card_univ, Fintype.card_fin, Multiset.sum_add, Multiset.sum_replicate, smul_zero, add_zero]
  show 3 * h + (m + l) < (univ.val.map k).sum + 3
  rw [← Finset.sum_eq_multiset_sum]
  omega

/-- The sum over functions into `Fin N` is the cut-off sum. -/
theorem sum_fin_eq_markedSum (l N : ℕ) :
    (∑ k : Fin m → Fin N, (∏ j, (z j)⁻¹ ^ ((k j : ℕ) + 1)) *
      hodgeIntegral h ((univ.val.map fun j => (k j : ℕ)) + Multiset.replicate l 0)
        (∏ i, dualHodgePolynomial h (w i))) = markedSum h w z l N := by
  refine sum_bij (fun k _ j => (k j : ℕ)) (fun k _ => Fintype.mem_piFinset.2 fun j => by simp)
    (fun a _ b _ e => funext fun j => Fin.ext (congrFun e j)) (fun k hk => ?_) fun _ _ => rfl
  exact ⟨fun j => ⟨k j, mem_range.1 (Fintype.mem_piFinset.1 hk j)⟩, mem_univ _, rfl⟩

/-- **The string equation of the stable sums.** -/
theorem markedSum_succ (l : ℕ) (hs : 2 < 2 * h + (m + l)) {N : ℕ}
    (hN : 3 * h + m + l < N + 3) :
    markedSum h w z (l + 1) (N + 1) = (∑ j, (z j)⁻¹) * markedSum h w z l N := by
  classical
  set Λ := ∏ i, dualHodgePolynomial h (w i) with hΛ
  have hstr : ∀ k : Fin m → ℕ,
      hodgeIntegral h (univ.val.map k + Multiset.replicate (l + 1) 0) Λ =
        ∑ j, if k j = 0 then 0 else hodgeIntegral h
          (univ.val.map (Function.update k j (k j - 1)) + Multiset.replicate l 0) Λ := fun k => by
    rw [Multiset.replicate_succ, Multiset.add_cons, hodgeIntegral_zero_cons _ _ (by
      simpa [Multiset.card_add] using hs), Multiset.map_add, Multiset.sum_add]
    have hz : ((Multiset.replicate l 0).map fun x => if x = 0 then 0 else hodgeIntegral h
        ((x - 1) ::ₘ (univ.val.map k + Multiset.replicate l 0).erase x) Λ).sum = 0 := by simp
    rw [hz, add_zero, Multiset.map_map, ← Finset.sum_eq_multiset_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [Function.comp_apply]
    split_ifs with h0
    · rfl
    · congr 1
      have hu : (univ : Finset (Fin m)).val = j ::ₘ (univ.erase j).val := by
        rw [erase_val, Multiset.cons_erase (mem_univ j)]
      rw [hu, Multiset.map_cons, Multiset.map_cons, Function.update_self, Multiset.cons_add,
        Multiset.cons_add, Multiset.erase_cons_head]
      congr 2
      exact Multiset.map_congr rfl fun i hi =>
        (Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_def.2 hi)) _ _).symm
  have hj : ∀ j, (∑ k ∈ Fintype.piFinset fun _ : Fin m => range (N + 1),
      if k j = 0 then 0 else (∏ i, (z i)⁻¹ ^ (k i + 1)) * hodgeIntegral h
        (univ.val.map (Function.update k j (k j - 1)) + Multiset.replicate l 0) Λ) =
      (z j)⁻¹ * markedSum h w z l N := fun j => by
    rw [← markedSum_eq_of_le (w := w) (z := z) l hN (Nat.le_succ N), markedSum, mul_sum]
    rw [sum_ite, sum_const_zero, zero_add]
    have hp : ∀ (k : Fin m → ℕ) (v : ℕ), ∏ i, (z i)⁻¹ ^ (Function.update k j v i + 1) =
        (∏ i ∈ univ.erase j, (z i)⁻¹ ^ (k i + 1)) * (z j)⁻¹ ^ (v + 1) := fun k v => by
      rw [← prod_erase_mul _ _ (mem_univ j), Function.update_self]
      refine congrArg (· * _) (prod_congr rfl fun i hi => ?_)
      rw [Function.update_of_ne (ne_of_mem_erase hi)]
    have hq : ∀ k : Fin m → ℕ, ∏ i, (z i)⁻¹ ^ (k i + 1) =
        (∏ i ∈ univ.erase j, (z i)⁻¹ ^ (k i + 1)) * (z j)⁻¹ ^ (k j + 1) := fun k =>
      (prod_erase_mul _ _ (mem_univ j)).symm
    refine (sum_bij_ne_zero (fun k _ _ => Function.update k j (k j - 1)) (fun k hk _ => ?_)
      (fun a ha _ b hb _ e => funext fun i => ?_) (fun k hk hne => ?_) fun k hk _ => ?_)
    · simp only [mem_filter, Fintype.mem_piFinset, mem_range] at hk
      exact Fintype.mem_piFinset.2 fun i => by
        by_cases hi : i = j
        · subst hi; simp; have := hk.1 i; omega
        · simpa [Function.update_of_ne hi] using hk.1 i
    · simp only [mem_filter] at ha hb
      by_cases hi : i = j
      · subst hi
        have := congrFun e i
        simp at this
        omega
      · simpa [Function.update_of_ne hi] using congrFun e i
    · have hb : k j + 1 < N + 1 := by
        by_contra hc
        refine hne (mul_eq_zero_of_right _ (mul_eq_zero_of_right _
          (hodgeIntegral_prod_dualHodgePolynomial_eq_zero h _ w ?_)))
        have : k j ≤ ∑ i, k i := single_le_sum (fun i _ => Nat.zero_le _) (mem_univ j)
        simp only [Multiset.card_add, Multiset.card_map, Multiset.card_replicate, card_val,
          card_univ, Fintype.card_fin, Multiset.sum_add, Multiset.sum_replicate, smul_zero,
          add_zero]
        show 3 * h + (m + l) < (univ.val.map k).sum + 3
        rw [← Finset.sum_eq_multiset_sum]
        omega
      refine ⟨Function.update k j (k j + 1), ?_, ?_, ?_⟩
      · simp only [mem_filter, Fintype.mem_piFinset, mem_range, Function.update_self]
        refine ⟨fun i => ?_, by omega⟩
        by_cases hi : i = j
        · subst hi; simpa using hb
        · simpa [Function.update_of_ne hi] using Fintype.mem_piFinset.1 hk i
      · rw [hp, Function.update_self, Nat.add_sub_cancel, Function.update_idem,
          Function.update_eq_self]
        intro h0
        apply hne
        rw [hq]
        rw [pow_succ] at h0
        linear_combination h0
      · simp
    · simp only [mem_filter] at hk
      rw [hp, hq, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk.2), pow_succ]
      ring
  simp only [markedSum] at hj ⊢
  rw [sum_mul]
  simp only [← hj]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [hstr, mul_sum]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

/-- **The string equation at a vertex**: a marking without `ψ` gives `∑ 1/z`. -/
theorem markedVertexContribution_replicate_zero (hm : 0 < m) (hpos : ∀ j, 0 < z j) (l : ℕ) :
    markedVertexContribution h w z (Multiset.replicate l 0) =
      (∑ j, (z j)⁻¹) ^ l * markedVertexContribution h w z 0 := by
  have hval : ∀ l, 2 < 2 * h + (m + l) → markedVertexContribution h w z (Multiset.replicate l 0) =
      (∏ i, w i) ^ ((m : ℤ) - 1) * markedSum h w z l (3 * h + m + l + 1) := fun l hs => by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [← sum_fin_eq_markedSum, Multiset.replicate_zero,
        vertex_eq_sum h w z fun hh => ⟨by omega, by omega⟩]
      simp
    · rw [markedSum_eq_of_le l (N := 3 * h + m + l) (by omega) (Nat.le_succ _),
        ← sum_fin_eq_markedSum, markedVertexContribution, if_neg (by
        simp [Multiset.eq_zero_iff_forall_notMem, Multiset.mem_replicate]; omega),
        if_neg (by simp; omega), Multiset.card_replicate]
  have hz : ∀ j, z j ≠ 0 := fun j => (hpos j).ne'
  have h3 : ∀ d : Multiset ℕ, d.card = 3 → d.sum = 0 →
      hodgeIntegral 0 d (∏ i, dualHodgePolynomial 0 (w i)) = 1 := fun d hd hs => by
    rw [hodgeIntegral_zero_prod_dual, psiNumber_zero_three d hd hs, map_one]
  induction l with
  | zero => simp
  | succ l ih =>
    by_cases hs : 2 < 2 * h + (m + l)
    · have hstep := markedSum_succ (w := w) (z := z) l hs (N := 3 * h + m + l + 1) (by omega)
      rw [hval l hs] at ih
      rw [hval (l + 1) (by omega),
        show 3 * h + m + (l + 1) + 1 = 3 * h + m + l + 1 + 1 by omega, hstep]
      linear_combination (∑ j, (z j)⁻¹) * ih
    · obtain ⟨rfl, hml⟩ : h = 0 ∧ m + l ≤ 2 := by omega
      rcases (show (m = 1 ∧ l = 0) ∨ (m = 1 ∧ l = 1) ∨ (m = 2 ∧ l = 0) by omega) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [markedVertexContribution, vertexContribution, hz 0]
      · rw [hval 2 (by omega), markedSum_eq_of_le 2 (N := 1) (by omega) (by omega), markedSum]
        simp [vertex_zero_one, h3]
        field_simp [hz 0]
      · rw [hval 1 (by omega), markedSum_eq_of_le 1 (N := 1) (by omega) (by omega), markedSum]
        rw [vertex_zero_two w hz, ← Fin.prod_univ_three]
        simp [h3, Fin.sum_univ_two, Fin.prod_univ_two]
        have := (add_pos (hpos 0) (hpos 1)).ne'
        field_simp [hz 0, hz 1]
        ring

end GromovWitten
