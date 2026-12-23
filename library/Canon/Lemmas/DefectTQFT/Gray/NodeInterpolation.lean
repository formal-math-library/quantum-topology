import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Moving finitely many points of the line

Given two increasing lists of nodes with the same ends, the piecewise affine map of the line that
carries one list to the other and fixes everything beyond the ends is written in closed form, so
exchanging the two lists gives its inverse.

## Main definitions and results

* `DefectTQFT.nodeMap N c c'`: the map.
* `DefectTQFT.nodeMap_nodeMap`: the map with the two lists exchanged is its inverse.
-/

open Finset

namespace DefectTQFT

/-- The piecewise affine map that sends the node `c j` to `c' j` for `j ≤ N` and is the identity
beyond the two outer nodes, as a sum of one correction per segment. -/
noncomputable def nodeMap (N : ℕ) (c c' : ℕ → ℝ) (x : ℝ) : ℝ :=
  x + ∑ j ∈ range N,
    ((c' (j + 1) - c' j) / (c (j + 1) - c j) - 1) * (min (max x (c j)) (c (j + 1)) - c j)

variable {N : ℕ} {c c' : ℕ → ℝ}

/-- Nodes whose neighbours are in increasing order increase throughout. -/
theorem node_mono (hc : ∀ j < N, c j < c (j + 1)) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    c i ≤ c j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by lia)).trans (hc j (by lia)).le

/-- The clamped lengths of the segments before node `n` add up to the clamped distance from the
first node. -/
theorem sum_clamp (hc : ∀ j < N, c j < c (j + 1)) (x : ℝ) {n : ℕ} (hn : n ≤ N) :
    ∑ j ∈ range n, (min (max x (c j)) (c (j + 1)) - c j) =
      min (max x (c 0)) (c n) - c 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := hc n (by lia)
    have h₀ : c 0 ≤ c n := node_mono hc (Nat.zero_le n) (by lia)
    rw [sum_range_succ, ih (by lia)]
    rcases le_total x (c n) with hx | hx
    · rw [max_eq_right hx, min_eq_left h₁.le, min_eq_left (max_le hx h₀),
        min_eq_left (max_le (hx.trans h₁.le) (h₀.trans h₁.le))]
      ring
    · rw [max_eq_left hx, max_eq_left (h₀.trans hx), min_eq_right hx]
      ring

/-- On the segment from node `i` to node `i + 1` the map is affine. -/
theorem nodeMap_segment (hc : ∀ j < N, c j < c (j + 1)) (h₀ : c' 0 = c 0) {i : ℕ} (hi : i < N)
    {x : ℝ} (hx : c i ≤ x) (hx' : x ≤ c (i + 1)) :
    nodeMap N c c' x = c' i + (c' (i + 1) - c' i) / (c (i + 1) - c i) * (x - c i) := by
  have key : ∀ n, n ≤ N → ∑ j ∈ range n,
      ((c' (j + 1) - c' j) / (c (j + 1) - c j) - 1) * (min (max x (c j)) (c (j + 1)) - c j) =
      if n ≤ i then c' n - c n else
        c' i - c i + ((c' (i + 1) - c' i) / (c (i + 1) - c i) - 1) * (x - c i) := by
    intro n hn
    induction n with
    | zero => simp [h₀]
    | succ n ih =>
      rw [sum_range_succ, ih (by lia)]
      rcases lt_trichotomy n i with h | rfl | h
      · rw [if_pos h.le, if_pos (Nat.succ_le_iff.2 h),
          min_eq_right ((node_mono hc h (by lia)).trans (hx.trans (le_max_left _ _))), sub_mul,
          div_mul_cancel₀ _ (sub_pos.2 (hc n (by lia))).ne']
        ring
      · rw [if_pos le_rfl, if_neg (by lia), max_eq_left hx, min_eq_left hx']
      · rw [if_neg (by lia), if_neg (by lia),
          max_eq_right (hx'.trans (node_mono hc h (by lia))), min_eq_left (hc n (by lia)).le]
        ring
  rw [nodeMap, key N le_rfl, if_neg (by lia)]
  ring

/-- Beyond the outer nodes nothing moves. -/
theorem nodeMap_of_outside (hc : ∀ j < N, c j < c (j + 1)) (h₀ : c' 0 = c 0) (hN : c' N = c N)
    {x : ℝ} (hx : x ≤ c 0 ∨ c N ≤ x) : nodeMap N c c' x = x := by
  rw [nodeMap, add_eq_left]
  rcases hx with hx | hx
  · refine sum_eq_zero fun j hj => ?_
    have hj := mem_range.1 hj
    rw [max_eq_right (hx.trans (node_mono hc (Nat.zero_le j) hj.le)),
      min_eq_left (hc j hj).le, sub_self, mul_zero]
  · have : ∀ j ∈ range N, ((c' (j + 1) - c' j) / (c (j + 1) - c j) - 1) *
        (min (max x (c j)) (c (j + 1)) - c j) = (c' (j + 1) - c (j + 1)) - (c' j - c j) := by
      intro j hj
      have hj := mem_range.1 hj
      rw [min_eq_right ((node_mono hc hj le_rfl).trans (hx.trans (le_max_left _ _))), sub_mul,
        div_mul_cancel₀ _ (sub_pos.2 (hc j hj)).ne']
      ring
    rw [sum_congr rfl this, sum_range_sub (fun j => c' j - c j)]
    linarith

/-- The nodes go to the nodes. -/
theorem nodeMap_node (hc : ∀ j < N, c j < c (j + 1)) (h₀ : c' 0 = c 0) (hN : c' N = c N) {i : ℕ}
    (hi : i ≤ N) : nodeMap N c c' (c i) = c' i := by
  rcases hi.eq_or_lt with rfl | hi
  · rw [nodeMap_of_outside hc h₀ hN (Or.inr le_rfl), hN]
  · rw [nodeMap_segment hc h₀ hi le_rfl (hc i hi).le]
    ring

/-- Every point is beyond the outer nodes or on a segment. -/
theorem exists_segment (hc : ∀ j < N, c j < c (j + 1)) (x : ℝ) :
    (x ≤ c 0 ∨ c N ≤ x) ∨ ∃ i < N, c i ≤ x ∧ x ≤ c (i + 1) := by
  induction N with
  | zero => exact Or.inl (le_total x (c 0))
  | succ N ih =>
    rcases ih fun j hj => hc j (by lia) with (h | h) | ⟨i, hi, h⟩
    · exact Or.inl (Or.inl h)
    · rcases le_total x (c (N + 1)) with h' | h'
      · exact Or.inr ⟨N, by lia, h, h'⟩
      · exact Or.inl (Or.inr h')
    · exact Or.inr ⟨i, by lia, h⟩

/-- Exchanging the two lists inverts the map. -/
theorem nodeMap_nodeMap (hc : ∀ j < N, c j < c (j + 1)) (hc' : ∀ j < N, c' j < c' (j + 1))
    (h₀ : c' 0 = c 0) (hN : c' N = c N) (x : ℝ) : nodeMap N c' c (nodeMap N c c' x) = x := by
  rcases exists_segment hc x with h | ⟨i, hi, hx, hx'⟩
  · rw [nodeMap_of_outside hc h₀ hN h,
      nodeMap_of_outside hc' h₀.symm hN.symm (by rwa [h₀, hN])]
  · rw [nodeMap_segment hc h₀ hi hx hx']
    have hd := sub_pos.2 (hc i hi)
    have hd' := sub_pos.2 (hc' i hi)
    have h1 : c' i ≤ c' i + (c' (i + 1) - c' i) / (c (i + 1) - c i) * (x - c i) :=
      le_add_of_nonneg_right (mul_nonneg (div_nonneg hd'.le hd.le) (sub_nonneg.2 hx))
    have h2 : c' i + (c' (i + 1) - c' i) / (c (i + 1) - c i) * (x - c i) ≤ c' (i + 1) := by
      rw [div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ hd]
      exact mul_le_mul_of_nonneg_left (by linarith) hd'.le
    rw [nodeMap_segment hc' h₀.symm hi h1 h2]
    field_simp
    ring

variable {T : Type*} [TopologicalSpace T] {c c' : T → ℕ → ℝ}

end DefectTQFT
