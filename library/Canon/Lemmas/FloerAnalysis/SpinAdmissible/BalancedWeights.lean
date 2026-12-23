/-
A family of vectors with entries of both signs has a positive orthogonal vector.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Field.Rat

/-!
# Positive vectors orthogonal to balanced subspaces

A subspace in which zero is the only vector without a negative entry is orthogonal to a vector
with positive entries: induction on the set of entries that occur, deleting one entry.  It is the
linear algebra behind the volume forms that detect weak admissibility of a Heegaard diagram.

## Main results

* `FloerAnalysis.SpinAdmissible.exists_pos_orthogonal`: the positive orthogonal vector.
* `FloerAnalysis.SpinAdmissible.exists_pos_weights`: the same for integer vectors.
-/

namespace FloerAnalysis.SpinAdmissible

open Finset

variable {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι]
  [DecidableEq ι]

/-- The step: the positive weights off one entry `i`, positive there too unless deleting that
entry keeps the subspace balanced. -/
theorem exists_weights_step {s : Finset ι} {i : ι} (hi : i ∈ s) {V : Submodule K (ι → K)}
    (hs : ∀ v ∈ V, ∀ j ∉ s, v j = 0) (hV : ∀ v ∈ V, (∀ j, 0 ≤ v j) → v = 0)
    (ih : ∀ W : Submodule K (ι → K), (∀ v ∈ W, ∀ j ∉ s.erase i, v j = 0) →
      (∀ v ∈ W, (∀ j, 0 ≤ v j) → v = 0) →
        ∃ ξ : ι → K, (∀ j ∈ s.erase i, 0 < ξ j) ∧ ∀ v ∈ W, ∑ j, ξ j * v j = 0) :
    ∃ ξ : ι → K, (∀ j ∈ s.erase i, 0 < ξ j) ∧ 0 ≤ ξ i ∧ ∀ v ∈ V, ∑ j, ξ j * v j = 0 := by
  let P : (ι → K) →ₗ[K] (ι → K) :=
    LinearMap.id - (LinearMap.single K (fun _ => K) i).comp (LinearMap.proj i)
  have hP : ∀ v j, P v j = if j = i then 0 else v j := fun v j => by
    by_cases h : j = i
    · subst h
      simp [P]
    · simp [P, h]
  have hPs : ∀ v ∈ V.map P, ∀ j ∉ s.erase i, v j = 0 := by
    rintro _ ⟨v, hv, rfl⟩ j hj
    rw [hP]
    split_ifs with h
    · rfl
    · exact hs v hv j fun hjs => hj (mem_erase.2 ⟨h, hjs⟩)
  by_cases hbal : ∀ w ∈ V.map P, (∀ j, 0 ≤ w j) → w = 0
  · obtain ⟨ξ, hξ, hξ0⟩ := ih _ hPs hbal
    refine ⟨Function.update ξ i 0, fun j hj => ?_, by simp, fun v hv => ?_⟩
    · rw [Function.update_of_ne (mem_erase.1 hj).1]
      exact hξ j hj
    · refine Eq.trans (sum_congr rfl fun j _ => ?_) (hξ0 _ ⟨v, hv, rfl⟩)
      rw [hP]
      by_cases h : j = i <;> simp [h]
  · push Not at hbal
    obtain ⟨_, ⟨v, hv, rfl⟩, hv0, hvne⟩ := hbal
    have hvi : v i < 0 := by
      by_contra hc
      refine hvne ?_
      rw [hV v hv fun j => ?_, map_zero]
      by_cases h : j = i
      · exact h ▸ not_lt.1 hc
      · simpa [hP, h] using hv0 j
    let w : ι → K := (v i)⁻¹ • v
    have hwi : w i = 1 := inv_mul_cancel₀ hvi.ne
    obtain ⟨ξ, hξ, hξ0⟩ := ih (V ⊓ LinearMap.ker (LinearMap.proj i : (ι → K) →ₗ[K] K))
      (fun u hu j hj => by
        by_cases h : j = i
        · exact h ▸ hu.2
        · exact hs u hu.1 j fun hjs => hj (mem_erase.2 ⟨h, hjs⟩))
      fun u hu => hV u hu.1
    let c : K := -∑ j ∈ univ.erase i, ξ j * w j
    have hsum : ∀ f : ι → K, ∑ j, Function.update ξ i c j * f j =
        c * f i + ∑ j ∈ univ.erase i, ξ j * f j := fun f => by
      rw [← add_sum_erase _ _ (mem_univ i), Function.update_self]
      congr 1
      exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.1 hj).1]
    refine ⟨Function.update ξ i c, fun j hj => ?_, ?_, fun u hu => ?_⟩
    · rw [Function.update_of_ne (mem_erase.1 hj).1]
      exact hξ j hj
    · rw [Function.update_self, neg_nonneg]
      refine sum_nonpos fun j hj => ?_
      by_cases hjs : j ∈ s.erase i
      · refine mul_nonpos_of_nonneg_of_nonpos (hξ j hjs).le ?_
        have := hv0 j
        rw [hP, if_neg (mem_erase.1 hj).1] at this
        exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 hvi.le) this
      · have : v j = 0 := hs v hv j fun h => hjs (mem_erase.2 ⟨(mem_erase.1 hj).1, h⟩)
        simp [w, this]
    · have hu' : u - u i • w ∈ V ⊓ LinearMap.ker (LinearMap.proj i : (ι → K) →ₗ[K] K) :=
        ⟨V.sub_mem hu (V.smul_mem _ (V.smul_mem _ hv)), by simp [hwi]⟩
      have h0 := hξ0 _ hu'
      rw [← add_sum_erase _ _ (mem_univ i)] at h0
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hwi, mul_one, sub_self, mul_zero,
        zero_add, mul_sub, sum_sub_distrib, mul_left_comm (ξ _) (u i), ← mul_sum,
        sub_eq_zero] at h0
      rw [hsum, h0]
      simp only [c]
      ring

/-- A subspace in which zero is the only vector without a negative entry is orthogonal to a
vector with positive entries. -/
theorem exists_pos_orthogonal {V : Submodule K (ι → K)}
    (hV : ∀ v ∈ V, (∀ j, 0 ≤ v j) → v = 0) :
    ∃ ξ : ι → K, (∀ j, 0 < ξ j) ∧ ∀ v ∈ V, ∑ j, ξ j * v j = 0 := by
  suffices h : ∀ (s : Finset ι) (V : Submodule K (ι → K)), (∀ v ∈ V, ∀ j ∉ s, v j = 0) →
      (∀ v ∈ V, (∀ j, 0 ≤ v j) → v = 0) →
        ∃ ξ : ι → K, (∀ j ∈ s, 0 < ξ j) ∧ ∀ v ∈ V, ∑ j, ξ j * v j = 0 by
    obtain ⟨ξ, hξ, h0⟩ := h univ V (fun _ _ j hj => absurd (mem_univ j) hj) hV
    exact ⟨ξ, fun j => hξ j (mem_univ j), h0⟩
  intro s
  induction s using Finset.strongInduction with
  | _ s ih =>
    intro V hs hV
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact ⟨0, by simp, by simp⟩
    by_cases hone : ∀ j ∈ s, j = i
    · have hzero : ∀ v ∈ V, v = 0 := fun v hv => by
        rcases le_total 0 (v i) with h | h
        · refine hV v hv fun j => ?_
          by_cases hj : j ∈ s
          · exact hone j hj ▸ h
          · exact (hs v hv j hj).ge
        · refine neg_eq_zero.1 (hV (-v) (V.neg_mem hv) fun j => ?_)
          by_cases hj : j ∈ s
          · simpa [hone j hj] using h
          · simp [hs v hv j hj]
      exact ⟨1, fun _ _ => one_pos, fun v hv => by simp [hzero v hv]⟩
    · push Not at hone
      obtain ⟨k, hk, hki⟩ := hone
      obtain ⟨ξ, hξ, hξi, hξ0⟩ := exists_weights_step hi hs hV fun W =>
        ih _ (erase_ssubset hi) W
      obtain ⟨η, hη, hηk, hη0⟩ := exists_weights_step hk hs hV fun W =>
        ih _ (erase_ssubset hk) W
      refine ⟨ξ + η, fun j hj => ?_, fun v hv => by
        simp [add_mul, sum_add_distrib, hξ0 v hv, hη0 v hv]⟩
      rcases eq_or_ne j i with rfl | h
      · exact add_pos_of_nonneg_of_pos hξi (hη j (mem_erase.2 ⟨hki.symm, hj⟩))
      · refine add_pos_of_pos_of_nonneg (hξ j (mem_erase.2 ⟨h, hj⟩)) ?_
        rcases eq_or_ne j k with rfl | h'
        · exact hηk
        · exact (hη j (mem_erase.2 ⟨h', hj⟩)).le

/-- A group of integer vectors in which zero is the only one without a negative entry is
orthogonal to a vector with positive rational entries. -/
theorem exists_pos_weights {L : AddSubgroup (ι → ℤ)}
    (hL : ∀ v ∈ L, (∀ j, 0 ≤ v j) → v = 0) :
    ∃ ξ : ι → ℚ, (∀ j, 0 < ξ j) ∧ ∀ v ∈ L, ∑ j, ξ j * (v j : ℚ) = 0 := by
  let c : (ι → ℤ) → ι → ℚ := fun v j => (v j : ℚ)
  let V : Submodule ℚ (ι → ℚ) :=
    { carrier := {x | ∃ d : ℤ, 0 < d ∧ ∃ v ∈ L, (d : ℚ) • x = c v}
      zero_mem' := ⟨1, one_pos, 0, L.zero_mem, by ext j; simp [c]⟩
      add_mem' := by
        rintro x y ⟨d, hd, v, hv, hx⟩ ⟨d', hd', v', hv', hy⟩
        refine ⟨d * d', mul_pos hd hd', d' • v + d • v',
          L.add_mem (L.zsmul_mem hv _) (L.zsmul_mem hv' _), funext fun j => ?_⟩
        have h1 := congrFun hx j
        have h2 := congrFun hy j
        simp [c] at h1 h2 ⊢
        rw [← h1, ← h2]
        ring
      smul_mem' := by
        rintro r x ⟨d, hd, v, hv, hx⟩
        refine ⟨r.den * d, mul_pos (mod_cast r.den_pos) hd, r.num • v, L.zsmul_mem hv _,
          funext fun j => ?_⟩
        have h1 := congrFun hx j
        simp [c] at h1 ⊢
        rw [← h1, ← Rat.den_mul_eq_num (q := r)]
        ring }
  obtain ⟨ξ, hξ, h0⟩ := exists_pos_orthogonal (V := V) fun x ⟨d, hd, v, hv, hx⟩ hx0 => by
    have hd' : (0 : ℚ) < d := mod_cast hd
    have hvj : ∀ j, (v j : ℚ) = d * x j := fun j => (congrFun hx j).symm
    have := hL v hv fun j => by
      have : (0 : ℚ) ≤ v j := hvj j ▸ mul_nonneg hd'.le (hx0 j)
      exact_mod_cast this
    funext j
    simpa [this, hd'.ne'] using hvj j
  exact ⟨ξ, hξ, fun v hv => h0 _ ⟨1, one_pos, v, hv, by simp [c]⟩⟩

end FloerAnalysis.SpinAdmissible
