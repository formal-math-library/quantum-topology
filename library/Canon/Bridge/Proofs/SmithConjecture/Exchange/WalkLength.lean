/-
The lengths of the paths of two involutions.
-/
import Canon.Bridge.Proofs.SmithConjecture.Exchange.Walks
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Lengths of walks

Two involutions of finitely many points of a metric space, the second not moving any point, make
paths between the fixed points of the second.  The distances of the two ends of the paths, each
counted from both ends, stay below the lengths of all the steps of the first involution by at least
twice the cost of the corner at any point.

## Main definitions

* `SmithConjecture.Exchange.cornerAt`: the cost of the corner at a point.

## Main results

* `SmithConjecture.Exchange.sum_otherEnd_le`, `SmithConjecture.Exchange.sum_otherEnd_add_le`:
  paths are shorter than their steps.
-/

open Finset Function

noncomputable section

namespace SmithConjecture.Exchange

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace E] {α β : ι → ι}
  {p : ι → E} {X y : ι}

/-- The cost of the corner at a point: both steps there against the direct way. -/
def cornerAt (α β : ι → ι) (p : ι → E) (y : ι) : ℝ :=
  dist (p y) (p (α y)) + dist (p y) (p (α (β y))) - dist (p (α y)) (p (α (β y)))

omit [Fintype ι] [DecidableEq ι] in
/-- The corner is the same from both its steps. -/
theorem cornerAt_turn (hβ : Involutive β) (hp : ∀ x, p (β x) = p x) :
    cornerAt α β p (β y) = cornerAt α β p y := by
  rw [cornerAt, cornerAt, hp, hβ y, dist_comm (p (α (β y))) (p (α y))]
  ring

omit [DecidableEq ι] [PseudoMetricSpace E] in
/-- Reversing a walk from an end gives the walk from the other end. -/
theorem walk_reverse (hα : Involutive α) (hne : ∀ x, α x ≠ x) (hβ : Involutive β) (hX : β X = X)
    {i : ℕ} (hi : i < minimalPeriod (β ∘ α) X / 2) :
    α ((β ∘ α)^[i] X) =
      (β ∘ α)^[minimalPeriod (β ∘ α) X / 2 - 1 - i] (otherEnd α β X) := by
  obtain ⟨hpos, m, hm⟩ := period_end hα hne hβ hX
  apply (hβ.injective.comp hα.injective).iterate (i + 1)
  rw [(iterate_turn hα hβ hX i).2, otherEnd, ← iterate_add_apply, ← iterate_add_apply,
    show i + 1 + (minimalPeriod (β ∘ α) X / 2 - 1 - i) + minimalPeriod (β ∘ α) X / 2 =
      minimalPeriod (β ∘ α) X by omega, iterate_minimalPeriod]

omit [Fintype ι] [DecidableEq ι] in
/-- A walk is at least as long as the direct way. -/
theorem dist_walk_le (hp : ∀ x, p (β x) = p x) {i j : ℕ} (hij : i ≤ j) :
    dist (p ((β ∘ α)^[i] X)) (p ((β ∘ α)^[j] X)) ≤
      ∑ k ∈ Ico i j, dist (p ((β ∘ α)^[k] X)) (p (α ((β ∘ α)^[k] X))) := by
  refine (dist_le_Ico_sum_dist (fun k => p ((β ∘ α)^[k] X)) hij).trans_eq
    (sum_congr rfl fun k _ => ?_)
  rw [iterate_succ_apply', comp_apply, hp]

omit [Fintype ι] [DecidableEq ι] in
/-- A walk is longer than the direct way by the corner at any of its inner points. -/
theorem dist_otherEnd_add_le (hα : Involutive α) (hβ : Involutive β) (hp : ∀ x, p (β x) = p x)
    {j : ℕ} (h0 : 0 < j) (hj : j < minimalPeriod (β ∘ α) X / 2) :
    dist (p X) (p (otherEnd α β X)) + cornerAt α β p ((β ∘ α)^[j] X) ≤
      ∑ k ∈ range (minimalPeriod (β ∘ α) X / 2),
        dist (p ((β ∘ α)^[k] X)) (p (α ((β ∘ α)^[k] X))) := by
  set n := minimalPeriod (β ∘ α) X / 2 with hn
  set g := fun k => (β ∘ α)^[k] X with hg
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have back : α (β (g (i + 1))) = g i := by
    simp only [hg, iterate_succ_apply', comp_apply, hβ _, hα _]
  have ahead : p (α (g (i + 1))) = p (g (i + 2)) := by
    simp only [hg, iterate_succ_apply' _ (i + 1), comp_apply, hp]
  have mid : p (g (i + 1)) = p (α (g i)) := by
    simp only [hg, iterate_succ_apply', comp_apply, hp]
  have h₁ := dist_walk_le (α := α) (X := X) hp (Nat.zero_le i)
  have h₂ := dist_walk_le (α := α) (X := X) hp (show i + 2 ≤ n by omega)
  simp only [iterate_zero_apply] at h₁
  rw [← Nat.Ico_zero_eq_range, ← sum_Ico_consecutive _ (Nat.zero_le i) (show i ≤ n by omega),
    sum_eq_sum_Ico_succ_bot (show i < n by omega),
    sum_eq_sum_Ico_succ_bot (show i + 1 < n by omega), otherEnd, ← hn]
  simp only [cornerAt] at h₁ h₂ ⊢
  rw [show (β ∘ α)^[i + 1] X = g (i + 1) from rfl, back, ahead, mid]
  have t₁ := dist_triangle (p X) (p (g i)) (p (g n))
  have t₂ := dist_triangle (p (g i)) (p (g (i + 2))) (p (g n))
  rw [dist_comm (p (g (i + 2))) (p (g i)), dist_comm (p (α (g i))) (p (g i))]
  simp only [hg] at t₁ t₂ ⊢
  linarith

/-- The steps of the walks from the ends. -/
def walkSteps (α β : ι → ι) : Finset ι :=
  ({X | β X = X} : Finset ι).biUnion fun X =>
    (range (minimalPeriod (β ∘ α) X / 2)).image fun k => (β ∘ α)^[k] X

/-- A sum over the steps of the walks. -/
theorem sum_walkSteps (hα : Involutive α) (hne : ∀ x, α x ≠ x) (hβ : Involutive β) (f : ι → ℝ) :
    ∑ x ∈ walkSteps α β, f x =
      ∑ X with β X = X, ∑ k ∈ range (minimalPeriod (β ∘ α) X / 2), f ((β ∘ α)^[k] X) := by
  rw [walkSteps, sum_biUnion]
  · refine sum_congr rfl fun X hX => sum_image fun i hi j hj e => ?_
    exact (walk_inj hα hne hβ (mem_filter.1 hX).2 (mem_filter.1 hX).2 (mem_range.1 hi)
      (mem_range.1 hj) e).2
  · intro X hX X' hX' hne'
    refine disjoint_left.2 fun z hz hz' => hne' ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
    obtain ⟨j, hj, e⟩ := mem_image.1 hz'
    exact (walk_inj hα hne hβ (mem_filter.1 hX).2 (mem_filter.1 hX').2 (mem_range.1 hi)
      (mem_range.1 hj) e.symm).1

/-- **Paths are shorter than their steps**, also by twice the corner at any point. -/
theorem sum_otherEnd_add_le (hα : Involutive α) (hne : ∀ x, α x ≠ x) (hβ : Involutive β)
    (hp : ∀ x, p (β x) = p x) (hy : β y ≠ y) :
    (∑ X with β X = X, dist (p X) (p (otherEnd α β X))) + 2 * cornerAt α β p y ≤
      ∑ x, dist (p x) (p (α x)) := by
  set L := fun x => dist (p x) (p (α x)) with hL
  set S : ι → ℝ := fun X =>
    (∑ k ∈ range (minimalPeriod (β ∘ α) X / 2), L ((β ∘ α)^[k] X)) -
      dist (p X) (p (otherEnd α β X)) with hS
  have S0 : ∀ X, 0 ≤ S X := fun X => by
    have := dist_walk_le (α := α) (X := X) hp (Nat.zero_le (minimalPeriod (β ∘ α) X / 2))
    rw [Nat.Ico_zero_eq_range, iterate_zero_apply] at this
    simp only [hS, sub_nonneg]
    exact this
  have hW : (∑ X with β X = X, dist (p X) (p (otherEnd α β X))) + ∑ X with β X = X, S X =
      ∑ x ∈ walkSteps α β, L x := by
    rw [sum_walkSteps hα hne hβ, ← sum_add_distrib]
    exact sum_congr rfl fun X _ => by simp only [hS]; ring
  have mem : ∀ {z}, z ∈ walkSteps α β → ∃ X, β X = X ∧
      ∃ j < minimalPeriod (β ∘ α) X / 2, (β ∘ α)^[j] X = z := fun hz => by
    simpa [walkSteps] using hz
  have of : ∀ {X j}, β X = X → j < minimalPeriod (β ∘ α) X / 2 →
      (β ∘ α)^[j] X ∈ walkSteps α β := fun {X j} hX hj => by
    simp only [walkSteps, mem_biUnion, mem_filter, mem_univ, true_and, mem_image, mem_range]
    exact ⟨X, hX, j, hj, rfl⟩
  have period : ∀ {X}, β X = X →
      minimalPeriod (β ∘ α) (otherEnd α β X) = minimalPeriod (β ∘ α) X := fun {X} _ =>
    minimalPeriod_apply_iterate (mem_periodicPts_end hα hβ X) _
  -- the steps of the walks are closed under stepping back
  have closed : ∀ {z}, z ∈ walkSteps α β → α z ∈ walkSteps α β := fun hz => by
    obtain ⟨X, hX, j, hj, rfl⟩ := mem hz
    rw [walk_reverse hα hne hβ hX hj]
    exact of (otherEnd_spec hα hne hβ hX).1 (by rw [period hX]; omega)
  -- and an inner point of a walk turns into one of the walk from the other end
  have inner : ∀ {z}, z ∈ walkSteps α β → β z ≠ z → ∃ X, β X = X ∧
      ∃ j, 0 < j ∧ j < minimalPeriod (β ∘ α) X / 2 ∧ (β ∘ α)^[j] X = z ∧
        (β ∘ α)^[minimalPeriod (β ∘ α) X / 2 - j] (otherEnd α β X) = β z := fun {z} hz hzf => by
    obtain ⟨X, hX, j, hj, rfl⟩ := mem hz
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · exact absurd hX hzf
    refine ⟨X, hX, j, h0, hj, rfl, ?_⟩
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [iterate_succ_apply', comp_apply, hβ, walk_reverse hα hne hβ hX (by omega : i < _)]
    congr 1
    omega
  by_cases hmem : y ∈ walkSteps α β
  · obtain ⟨X, hX, j, h0, hj, rfl, hback⟩ := inner hmem hy
    obtain ⟨hX', hXne, -⟩ := otherEnd_spec hα hne hβ hX
    have hj' : minimalPeriod (β ∘ α) X / 2 - j <
        minimalPeriod (β ∘ α) (otherEnd α β X) / 2 := by
      rw [period hX]
      omega
    have c₁ := dist_otherEnd_add_le hα hβ hp h0 hj
    have c₂ := dist_otherEnd_add_le hα hβ hp (by omega) hj'
    rw [hback, cornerAt_turn hβ hp] at c₂
    have two := sum_le_sum_of_subset_of_nonneg (f := S)
      (show ({X, otherEnd α β X} : Finset ι) ⊆ ({Z | β Z = Z} : Finset ι) by
        simp [insert_subset_iff, hX, hX']) fun Z _ _ => S0 Z
    rw [sum_pair hXne.symm] at two
    have all := sum_le_sum_of_subset_of_nonneg (f := L) (subset_univ (walkSteps α β))
      fun x _ _ => dist_nonneg
    simp only [hS, hL] at two hW all c₁ c₂ ⊢
    linarith
  · have S' : 0 ≤ ∑ X with β X = X, S X := sum_nonneg fun X _ => S0 X
    by_cases hloop : α y = β y
    · have : cornerAt α β p y = 0 := by
        rw [cornerAt, hloop, hp, show α (β y) = y by rw [← hloop, hα]]
        simp
      have all := sum_le_sum_of_subset_of_nonneg (f := L) (subset_univ (walkSteps α β))
        fun x _ _ => dist_nonneg
      rw [this]
      simp only [hL] at all hW ⊢
      linarith
    have n₁ : y ∉ walkSteps α β := hmem
    have n₂ : α y ∉ walkSteps α β := fun h => hmem (hα y ▸ closed h)
    have n₃ : β y ∉ walkSteps α β := fun h => by
      obtain ⟨X, hX, j, h0, hj, -, hback⟩ := inner h fun e => hy (hβ.injective e)
      refine hmem ?_
      rw [← hβ y, ← hback]
      exact of (otherEnd_spec hα hne hβ hX).1 (by rw [period hX]; omega)
    have n₄ : α (β y) ∉ walkSteps α β := fun h => n₃ (hα (β y) ▸ closed h)
    have sub : ({y, α y, β y, α (β y)} : Finset ι) ⊆ (walkSteps α β)ᶜ := by
      simp [insert_subset_iff, n₁, n₂, n₃, n₄]
    have four := sum_le_sum_of_subset_of_nonneg (f := L) sub fun x _ _ => dist_nonneg
    rw [sum_insert (by simp [hne y |>.symm, Ne.symm hy,
        show y ≠ α (β y) from fun e => hloop (by conv_lhs => rw [e, hα])]),
      sum_insert (by simp [hloop, hα.injective.eq_iff, Ne.symm hy]),
      sum_pair (hne _).symm] at four
    have all := sum_add_sum_compl (walkSteps α β) L
    simp only [hL, hα y, hα (β y), hp y] at four
    rw [dist_comm (p (α y)) (p y), dist_comm (p (α (β y))) (p y)] at four
    simp only [cornerAt, hL] at all hW ⊢
    linarith [dist_nonneg (x := p (α y)) (y := p (α (β y)))]

/-- **Paths are shorter than their steps.** -/
theorem sum_otherEnd_le (hα : Involutive α) (hne : ∀ x, α x ≠ x) (hβ : Involutive β)
    (hp : ∀ x, p (β x) = p x) :
    ∑ X with β X = X, dist (p X) (p (otherEnd α β X)) ≤ ∑ x, dist (p x) (p (α x)) := by
  refine (sum_le_sum fun X _ => ?_).trans
    ((sum_walkSteps hα hne hβ fun x => dist (p x) (p (α x))).symm.trans_le
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => dist_nonneg))
  have := dist_walk_le (α := α) (X := X) hp (Nat.zero_le (minimalPeriod (β ∘ α) X / 2))
  rwa [Nat.Ico_zero_eq_range, iterate_zero_apply] at this

end SmithConjecture.Exchange

end
