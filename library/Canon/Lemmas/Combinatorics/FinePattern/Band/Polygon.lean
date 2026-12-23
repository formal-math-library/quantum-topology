/-
Polygons through vertices, as weights.
-/
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Polygons in weights

A sequence of vertices spans a polygon in the weights: at the time `t` the weight at the vertex
number `i` is the tent `max 0 (1 - |t - i|)`.  If the vertices differ it does not cross itself.

## Main definitions and results

* `FinePattern.polygon`: the polygon.
* `FinePattern.polygon_eq`: on a step it is straight.
* `FinePattern.polygon_injOn`: it does not cross itself.
* `FinePattern.polygon_shift`: it only depends on the vertices it runs through.
-/

universe u

noncomputable section

open Set Finset

namespace FinePattern

variable {V : Type u} [DecidableEq V]

/-- The polygon through `ν 0, …, ν n`, as a weight at each time. -/
def polygon (ν : ℕ → V) (n : ℕ) (t : ℝ) : V → ℝ :=
  ∑ i ∈ Finset.range (n + 1), max 0 (1 - |t - i|) • Pi.single (ν i) 1

variable {ν ν' : ℕ → V} {n n' : ℕ} {t : ℝ}

/-- It is continuous in the time. -/
theorem continuous_polygon (ν : ℕ → V) (n : ℕ) : Continuous (polygon ν n) := by
  unfold polygon
  fun_prop

/-- It is zero off its vertices. -/
theorem polygon_apply_of_forall_ne {v : V} (h : ∀ i ≤ n, ν i ≠ v) : polygon ν n t v = 0 := by
  simp only [polygon, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Pi.single_eq_of_ne (h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).symm, mul_zero]

/-- Its weight at a vertex is the tent there. -/
theorem polygon_apply (hν : InjOn ν (Set.Iic n)) {j : ℕ} (hj : j ≤ n) :
    polygon ν n t (ν j) = max 0 (1 - |t - j|) := by
  simp only [polygon, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j (fun i hi hne => ?_) (fun h => absurd (Finset.mem_range.2 (by omega)) h)]
  · simp
  · rw [Pi.single_eq_of_ne fun e => hne (hν (Set.mem_Iic.2 (Nat.lt_succ_iff.1
      (Finset.mem_range.1 hi))) (Set.mem_Iic.2 hj) e.symm), mul_zero]

/-- Away from a step both its tents vanish. -/
theorem tent_eq_zero {i j : ℕ} (h₁ : (i : ℝ) ≤ t) (h₂ : t ≤ i + 1) (hj : j ≠ i)
    (hj' : j ≠ i + 1) : max 0 (1 - |t - j|) = 0 := by
  refine max_eq_left (sub_nonpos.2 ?_)
  rcases Nat.lt_or_ge j i with h | h
  · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    exact le_trans (by linarith) (le_abs_self _)
  · have : (i : ℝ) + 2 ≤ j := by exact_mod_cast (show i + 2 ≤ j by omega)
    exact le_trans (by linarith) (neg_le_abs _)

/-- **It is straight on a step.** -/
theorem polygon_eq {i : ℕ} (hi : i ≤ n) (h₁ : (i : ℝ) ≤ t) (h₂ : t ≤ i + 1) (hlast : t ≤ n) :
    polygon ν n t =
      (1 - (t - i)) • Pi.single (ν i) (1 : ℝ) + (t - i) • Pi.single (ν (i + 1)) 1 := by
  have hti : max 0 (1 - |t - i|) = 1 - (t - i) := by
    rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
  rcases hi.eq_or_lt with rfl | hlt
  · rw [show t - (i : ℝ) = 0 by linarith, zero_smul, add_zero, polygon,
      Finset.sum_eq_single i (fun j hj hne => ?_) (by simp)]
    · rw [hti, show t - (i : ℝ) = 0 by linarith]
    · rw [tent_eq_zero h₁ h₂ hne (by have := Finset.mem_range.1 hj; omega), zero_smul]
  · have hts : max 0 (1 - |t - ((i + 1 : ℕ) : ℝ)|) = t - i := by
      push_cast
      rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      ring
    rw [polygon, Finset.sum_eq_add_of_mem i (i + 1) (Finset.mem_range.2 (by omega))
      (Finset.mem_range.2 (by omega)) (by omega) fun j _ hj => ?_, hti, hts]
    rw [tent_eq_zero h₁ h₂ hj.1 hj.2, zero_smul]

/-- A time lies in a step. -/
theorem exists_step (h₀ : 0 ≤ t) (hn : t ≤ n) : ∃ i ≤ n, (i : ℝ) ≤ t ∧ t ≤ i + 1 :=
  ⟨⌊t⌋₊, Nat.floor_le_of_le hn, Nat.floor_le h₀, (Nat.lt_floor_add_one t).le⟩

/-- **It does not cross itself.** -/
theorem polygon_injOn (hν : InjOn ν (Set.Iic n)) {t' : ℝ} (h₀ : 0 ≤ t) (hn : t ≤ n)
    (hn' : t' ≤ n) (h : polygon ν n t = polygon ν n t') : t = t' := by
  obtain ⟨i, hi, h₁, h₂⟩ := exists_step h₀ hn
  have hti : max 0 (1 - |t - i|) = 1 - (t - i) := by
    rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
  have hi' := congrFun h (ν i)
  rw [polygon_apply hν hi, polygon_apply hν hi, hti] at hi'
  rcases hi.eq_or_lt with rfl | hlt
  · rw [abs_of_nonpos (by linarith)] at hi'
    rcases max_cases (0 : ℝ) (1 - -(t' - i)) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hi' <;> linarith
  · have hs := congrFun h (ν (i + 1))
    rw [polygon_apply hν hlt, polygon_apply hν hlt] at hs
    push_cast at hs
    rw [abs_of_nonpos (show t - (i + 1) ≤ 0 by linarith),
      max_eq_right (show 0 ≤ 1 - -(t - (i + 1 : ℝ)) by linarith)] at hs
    rcases max_cases (0 : ℝ) (1 - |t' - i|) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hi' <;>
      rcases max_cases (0 : ℝ) (1 - |t' - (i + 1)|) with ⟨e', -⟩ | ⟨e', -⟩ <;> rw [e'] at hs <;>
      rcases abs_cases (t' - i) with ⟨a, -⟩ | ⟨a, -⟩ <;>
      rcases abs_cases (t' - (i + 1)) with ⟨a', -⟩ | ⟨a', -⟩ <;> linarith

/-- **It depends only on the vertices it runs through.** -/
theorem polygon_shift (d : ℕ) (hd : d + n ≤ n') (hν : ∀ i ≤ n, ν i = ν' (i + d)) (h₀ : 0 ≤ t)
    (hn : t ≤ n) : polygon ν n t = polygon ν' n' (t + d) := by
  obtain ⟨i, hi, h₁, h₂⟩ := exists_step h₀ hn
  have hd' : (d : ℝ) + n ≤ n' := by exact_mod_cast hd
  rw [polygon_eq hi h₁ h₂ hn, polygon_eq (i := i + d) (n := n') (by omega) (by push_cast; linarith)
    (by push_cast; linarith) (by linarith)]
  have e : t + d - ((i + d : ℕ) : ℝ) = t - i := by push_cast; ring
  rw [e, hν i hi]
  rcases hi.eq_or_lt with rfl | hlt
  · rw [show t - (i : ℝ) = 0 by linarith, zero_smul, zero_smul]
  · rw [hν (i + 1) hlt, add_right_comm]

end FinePattern

end
