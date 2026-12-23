/-
Triangles with points of a space as vertices, meeting in common faces, and midpoints of edges.
-/
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.SplitSurface
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Placed triangles and midpoints

Triangles whose vertices are points of a space are placed when a point has only one system of
weights on them: then each is affinely independent and two meet in their common face.  An edge is
split at its midpoint; the triangles stay placed, fill the same set and grow by at most two.

## Main definitions

* `LowDimensionalTopology.Tower.IsWeight`, `LowDimensionalTopology.Tower.HasUniqueWeights`.

## Main results

* `LowDimensionalTopology.Tower.HasUniqueWeights.exists_split`: **a midpoint**.
-/

open Set Finset Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {T : Finset (Finset V)} {s t : Finset V} {u : V → ℝ} {a b z : V}

/-- Non-negative weights on the points of a set, of sum one. -/
structure IsWeight (t : Finset V) (u : V → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ u x
  support : ∀ x ∉ t, u x = 0
  sum : ∑ x ∈ t, u x = 1

/-- A point has at most one system of weights on the triangles. -/
def HasUniqueWeights (T : Finset (Finset V)) : Prop :=
  ∀ ⦃s⦄, s ∈ T → ∀ ⦃t⦄, t ∈ T → ∀ ⦃u v : V → ℝ⦄, IsWeight s u → IsWeight t v →
    ∑ x ∈ s, u x • x = ∑ x ∈ t, v x • x → u = v

/-- The hull of a finite set by weights. -/
theorem mem_convexHull_iff_exists_weight :
    z ∈ convexHull ℝ (t : Set V) ↔ ∃ u, IsWeight t u ∧ ∑ x ∈ t, u x • x = z := by
  classical
  rw [Finset.mem_convexHull']
  constructor
  · rintro ⟨w, h0, h1, hz⟩
    refine ⟨fun x => if x ∈ t then w x else 0,
      ⟨fun x => ?_, fun x hx => if_neg hx, (sum_congr rfl fun x hx => if_pos hx).trans h1⟩,
      (sum_congr rfl fun x hx => by simp [hx]).trans hz⟩
    split_ifs with hx
    exacts [h0 x hx, le_rfl]
  · rintro ⟨w, hw, hz⟩
    exact ⟨w, fun x _ => hw.nonneg x, hw.sum, hz⟩

variable [DecidableEq V]

omit [DecidableEq V] in
/-- Weights on a smaller set are weights on the larger one. -/
theorem IsWeight.mono (h : IsWeight s u) (hst : s ⊆ t) :
    IsWeight t u ∧ ∑ x ∈ t, u x • x = ∑ x ∈ s, u x • x :=
  ⟨⟨h.nonneg, fun x hx => h.support x fun hs => hx (hst hs),
    (sum_subset hst fun x _ hx => h.support x hx).symm.trans h.sum⟩,
    (sum_subset hst fun x _ hx => by rw [h.support x hx, zero_smul]).symm⟩

/-- A point taken alone. -/
theorem isWeight_single (ha : a ∈ t) :
    IsWeight t (fun x => if x = a then 1 else 0) ∧
      ∑ x ∈ t, (if x = a then (1 : ℝ) else 0) • x = a := by
  refine ⟨⟨fun x => ?_, fun x hx => if_neg fun e => hx (by rw [e]; exact ha), ?_⟩, ?_⟩
  · split_ifs <;> norm_num
  · rw [sum_ite_eq' t a, if_pos ha]
  · simp [ite_smul, ha]

/-- The midpoint of an edge is not a vertex. -/
theorem HasUniqueWeights.midpoint_notMem (hP : HasUniqueWeights T) (hab : a ≠ b)
    (he : ({a, b} : Finset V) ∈ edges T) : midpoint ℝ a b ∉ vertices T := by
  intro hp
  obtain ⟨s, hs, hps⟩ := TriangleSurface.mem_vertices.1 hp
  obtain ⟨-, t, ht, habt⟩ := TriangleSurface.mem_edges.1 he
  set w : V → ℝ := fun x => if x = a ∨ x = b then 1 / 2 else 0
  have hw : IsWeight ({a, b} : Finset V) w := by
    refine ⟨fun x => ?_, fun x hx => ?_, ?_⟩
    · simp only [w]; split_ifs <;> norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      exact if_neg hx
    · rw [sum_pair hab]
      simp only [w, true_or, or_true, if_true]
      norm_num
  obtain ⟨hw', hsum⟩ := hw.mono habt
  obtain ⟨hd, hdsum⟩ := isWeight_single hps
  have h := hP hs ht hd hw' (by
    rw [hdsum, hsum, sum_pair hab, midpoint_eq_smul_add]
    simp only [w, true_or, or_true, if_true]
    rw [smul_add]
    norm_num)
  have hpa := congrFun h a
  simp only [w, true_or, if_true] at hpa
  split_ifs at hpa <;> norm_num at hpa

/-- **A midpoint.**  Split at the midpoint of an edge, placed triangles stay placed, fill the same
set, and are at most two more. -/
theorem HasUniqueWeights.exists_split (hP : HasUniqueWeights T) (hT : IsSurface T) (hab : a ≠ b)
    (he : ({a, b} : Finset V) ∈ edges T) :
    IsSplittable T a b (midpoint ℝ a b) ∧ HasUniqueWeights (splitEdge T a b (midpoint ℝ a b)) ∧
      (⋃ t ∈ splitEdge T a b (midpoint ℝ a b), convexHull ℝ (t : Set V)) =
        ⋃ t ∈ T, convexHull ℝ (t : Set V) ∧
      (splitEdge T a b (midpoint ℝ a b)).card ≤ T.card + 2 := by
  set p := midpoint ℝ a b with hp
  have hS : IsSplittable T a b p := ⟨hT.card_eq, hab, he, hP.midpoint_notMem hab he⟩
  have hpa : p ≠ a := hS.ne_ends.1
  have hpb : p ≠ b := hS.ne_ends.2
  set push : (V → ℝ) → V → ℝ := fun w x =>
    if x = p then 0 else w x + if x = a ∨ x = b then w p / 2 else 0
  have hmid : ∀ r : ℝ, (r / 2) • a + (r / 2) • b = r • p := fun r => by
    rw [hp, midpoint_eq_smul_add, smul_add, smul_add, smul_smul, smul_smul,
      div_eq_mul_inv, invOf_eq_inv]
  -- weights on a piece are weights on its parent, recovered by a minimum
  have key : ∀ s ∈ splitEdge T a b p, ∀ w, IsWeight s w → ∃ t ∈ T, IsWeight t (push w) ∧
      ∑ x ∈ t, push w x • x = ∑ x ∈ s, w x • x ∧ w p = 2 * min (push w a) (push w b) := by
    intro s hs w hw
    obtain ⟨t, ht, ⟨hn, rfl⟩ | ⟨ha, hb, hs'⟩⟩ := mem_splitEdge.1 hs
    · have hwp : w p = 0 := hw.support p (hS.notMem_of_mem ht)
      have hpush : push w = w := funext fun x => by
        by_cases hx : x = p
        · simp [push, hx, hwp]
        · simp [push, hx, hwp]
      rw [hpush]
      refine ⟨s, ht, hw, rfl, ?_⟩
      rcases not_and_or.1 hn with h | h
      · rw [hwp, hw.support a h, min_eq_left (hw.nonneg b), mul_zero]
      · rw [hwp, hw.support b h, min_eq_right (hw.nonneg a), mul_zero]
    obtain ⟨c, hca, hcb, hcp, htc, e₁, e₂⟩ := hS.exists_eq ht ha hb
    have hval : push w a = w a + w p / 2 ∧ push w b = w b + w p / 2 ∧ push w c = w c := by
      simp [push, hpa.symm, hpb.symm, hca, hcb, hcp]
    have hout : ∀ x ∉ t, push w x = 0 := fun x hx => by
      simp only [push]
      split_ifs with h₁ h₂
      · rfl
      · rcases h₂ with rfl | rfl
        exacts [absurd ha hx, absurd hb hx]
      · rw [add_zero]
        refine hw.support x fun hxs => ?_
        rcases hs' with rfl | rfl <;>
          exact hx (mem_of_mem_erase ((Finset.mem_insert.1 hxs).resolve_left h₁))
    have hnn : ∀ x, 0 ≤ push w x := fun x => by
      simp only [push]
      have := hw.nonneg p
      have := hw.nonneg x
      split_ifs <;> positivity
    rcases hs' with rfl | rfl
    · rw [e₁] at hw ⊢
      have hwa : w a = 0 := hw.support a (by simp [hpa.symm, hab, hca.symm])
      refine ⟨t, ht, ⟨hnn, hout, ?_⟩, ?_, ?_⟩
      · have h1 := hw.sum
        rw [sum_insert (by simp [hpb, hcp.symm]), sum_pair hcb.symm] at h1
        rw [htc, sum_insert (by simp [hab, hca.symm]), sum_pair hcb.symm, hval.1, hval.2.1,
          hval.2.2, hwa]
        linarith
      · rw [htc, sum_insert (by simp [hab, hca.symm]), sum_pair hcb.symm,
          sum_insert (by simp [hpb, hcp.symm]), sum_pair hcb.symm, hval.1, hval.2.1, hval.2.2,
          hwa, zero_add, add_smul, ← hmid (w p)]
        abel
      · rw [hval.1, hval.2.1, hwa, zero_add, min_eq_left (by linarith [hw.nonneg b])]
        ring
    · rw [e₂] at hw ⊢
      have hwb : w b = 0 := hw.support b (by simp [hpb.symm, hab.symm, hcb.symm])
      refine ⟨t, ht, ⟨hnn, hout, ?_⟩, ?_, ?_⟩
      · have h1 := hw.sum
        rw [sum_insert (by simp [hpa, hcp.symm]), sum_pair hca.symm] at h1
        rw [htc, sum_insert (by simp [hab, hca.symm]), sum_pair hcb.symm, hval.1, hval.2.1,
          hval.2.2, hwb]
        linarith
      · rw [htc, sum_insert (by simp [hab, hca.symm]), sum_pair hcb.symm,
          sum_insert (by simp [hpa, hcp.symm]), sum_pair hca.symm, hval.1, hval.2.1, hval.2.2,
          hwb, zero_add, add_smul, ← hmid (w p)]
        abel
      · rw [hval.1, hval.2.1, hwb, zero_add, min_eq_right (by linarith [hw.nonneg a])]
        ring
  refine ⟨hS, fun s₁ hs₁ s₂ hs₂ w₁ w₂ hw₁ hw₂ heq => ?_, Set.Subset.antisymm ?_ ?_, ?_⟩
  · obtain ⟨t₁, ht₁, hW₁, hc₁, hp₁⟩ := key s₁ hs₁ w₁ hw₁
    obtain ⟨t₂, ht₂, hW₂, hc₂, hp₂⟩ := key s₂ hs₂ w₂ hw₂
    have h := hP ht₁ ht₂ hW₁ hW₂ ((hc₁.trans heq).trans hc₂.symm)
    have hpp : w₁ p = w₂ p := by rw [hp₁, hp₂, h]
    funext x
    by_cases hx : x = p
    · rw [hx, hpp]
    · have hh := congrFun h x
      simpa [push, hx, hpp] using hh
  · refine Set.iUnion₂_subset fun s hs z hz => ?_
    obtain ⟨w, hw, rfl⟩ := mem_convexHull_iff_exists_weight.1 hz
    obtain ⟨t, ht, hW, hc, -⟩ := key s hs w hw
    exact Set.mem_iUnion₂.2 ⟨t, ht, mem_convexHull_iff_exists_weight.2 ⟨_, hW, hc⟩⟩
  · refine Set.iUnion₂_subset fun t ht z hz => ?_
    by_cases habt : a ∈ t ∧ b ∈ t
    swap
    · exact Set.mem_iUnion₂.2 ⟨t, mem_splitEdge.2 ⟨t, ht, .inl ⟨habt, rfl⟩⟩, hz⟩
    obtain ⟨c, hca, hcb, hcp, htc, e₁, e₂⟩ := hS.exists_eq ht habt.1 habt.2
    obtain ⟨v, hv, rfl⟩ := mem_convexHull_iff_exists_weight.1 hz
    have h1 := hv.sum
    rw [htc, sum_insert (by simp [hab, hca.symm]), sum_pair hcb.symm] at h1
    -- the larger of the two weights keeps what is left of the midpoint
    rcases le_total (v a) (v b) with hle | hle
    · refine Set.mem_iUnion₂.2 ⟨{p, b, c},
        e₁ ▸ mem_splitEdge.2 ⟨t, ht, .inr ⟨habt.1, habt.2, .inl rfl⟩⟩,
        mem_convexHull_iff_exists_weight.2 ⟨fun x => if x = p then 2 * v a else
          if x = b then v b - v a else if x = c then v c else 0, ⟨fun x => ?_, fun x hx => ?_, ?_⟩,
          ?_⟩⟩
      · have := hv.nonneg a
        have := hv.nonneg c
        split_ifs <;> linarith
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [hx.1, hx.2.1, hx.2.2]
      · rw [sum_insert (by simp [hpb, hcp.symm]), sum_pair hcb.symm]
        simp [hpb.symm, hcp, hcb]
        linarith
      · rw [sum_insert (by simp [hpb, hcp.symm]), sum_pair hcb.symm, htc,
          sum_insert (by simp [hab, hca.symm]), sum_pair hcb.symm]
        simp only [if_true, hpb.symm, if_false, hcp, hcb]
        rw [← hmid (2 * v a), sub_smul]
        norm_num
        abel
    · refine Set.mem_iUnion₂.2 ⟨{p, a, c},
        e₂ ▸ mem_splitEdge.2 ⟨t, ht, .inr ⟨habt.1, habt.2, .inr rfl⟩⟩,
        mem_convexHull_iff_exists_weight.2 ⟨fun x => if x = p then 2 * v b else
          if x = a then v a - v b else if x = c then v c else 0, ⟨fun x => ?_, fun x hx => ?_, ?_⟩,
          ?_⟩⟩
      · have := hv.nonneg b
        have := hv.nonneg c
        split_ifs <;> linarith
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [hx.1, hx.2.1, hx.2.2]
      · rw [sum_insert (by simp [hpa, hcp.symm]), sum_pair hca.symm]
        simp [hpa.symm, hcp, hca]
        linarith
      · rw [sum_insert (by simp [hpa, hcp.symm]), sum_pair hca.symm, htc,
          sum_insert (by simp [hab, hca.symm]), sum_pair hcb.symm]
        simp only [if_true, hpa.symm, if_false, hcp, hca]
        rw [← hmid (2 * v b), sub_smul]
        norm_num
        abel
  · refine le_trans (Finset.card_biUnion_le) ?_
    calc ∑ t ∈ T, (if a ∈ t ∧ b ∈ t then ({insert p (t.erase a), insert p (t.erase b)} :
          Finset (Finset V)) else {t}).card
        ≤ ∑ t ∈ T, (1 + if ({a, b} : Finset V) ⊆ t then 1 else 0) := sum_le_sum fun t _ => by
          by_cases h : a ∈ t ∧ b ∈ t
          · rw [if_pos h, if_pos (by simp [Finset.insert_subset_iff, h.1, h.2])]
            exact card_le_two
          · rw [if_neg h, Finset.card_singleton]
            exact Nat.le_add_right _ _
      _ = T.card + degree T {a, b} := by
          rw [sum_add_distrib, ← card_eq_sum_ones, sum_boole]
          rfl
      _ ≤ T.card + 2 := Nat.add_le_add_left (hT.degree_le _ he) _

end LowDimensionalTopology.Tower
