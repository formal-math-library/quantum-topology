import Canon.Other.Proofs.HigherCategory.SimplicialSpace.TopologicalSimplex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith

/-!
# The retraction of a prism onto a horn and the two ends

The product of a topological simplex with the interval retracts onto the union of the product
of a horn with the interval and the two ends: project from a point beyond the missing face.

## Main results

* `CobordismProgram.Stabilisation.exists_prismRetraction`
-/

open scoped unitInterval BigOperators
open Canon (TopologicalSimplex)

noncomputable section

namespace CobordismProgram.Stabilisation

/-- A point of a prism is in the horn walls or at one of the two ends. -/
def InHornEnds {l : ℕ} (i : Fin (l + 2)) (p : TopologicalSimplex (l + 1) × I) : Prop :=
  (∃ j, j ≠ i ∧ p.1.1 j = 0) ∨ p.2 = 0 ∨ p.2 = 1

/-- The prism retracts onto the walls over a horn together with the two ends. -/
theorem exists_prismRetraction {l : ℕ} (i : Fin (l + 2)) :
    ∃ ρ : C(TopologicalSimplex (l + 1) × I, TopologicalSimplex (l + 1) × I),
      (∀ p, InHornEnds i (ρ p)) ∧ ∀ p, InHornEnds i p → ρ p = p := by
  classical
  have hne : (Finset.univ.erase i).Nonempty := by
    obtain ⟨k, hk⟩ := exists_ne i
    exact ⟨k, Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩⟩
  have hx1 : ∀ (p : TopologicalSimplex (l + 1) × I) m, p.1.1 m ≤ 1 := fun p m ↦ by
    rw [← p.1.2.2]
    exact Finset.single_le_sum (fun k _ ↦ p.1.2.1 k) (Finset.mem_univ m)
  let g : TopologicalSimplex (l + 1) × I → ℝ := fun p ↦
    max |2 * (p.2 : ℝ) - 1| ((Finset.univ.erase i).sup' hne fun j ↦ 1 - p.1.1 j / 2)
  have hgj : ∀ p j, j ≠ i → 1 - p.1.1 j / 2 ≤ g p := fun p j hj ↦
    (Finset.le_sup' (fun j ↦ 1 - p.1.1 j / 2) (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)).trans
      (le_max_right _ _)
  have hgt : ∀ p, |2 * (p.2 : ℝ) - 1| ≤ g p := fun p ↦ le_max_left _ _
  have hg0 : ∀ p, 0 < g p := fun p ↦ by
    obtain ⟨k, hk⟩ := exists_ne i
    linarith [hgj p k hk, hx1 p k]
  have hg1 : ∀ p, g p ≤ 1 := fun p ↦ max_le
    (abs_le.2 ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩)
    (Finset.sup'_le _ _ fun j _ ↦ by linarith [p.1.2.1 j])
  have hc1 : ∀ m, Continuous fun p : TopologicalSimplex (l + 1) × I ↦ p.1.1 m := fun m ↦
    (continuous_apply m).comp (continuous_subtype_val.comp continuous_fst)
  have hgc : Continuous g :=
    (continuous_abs.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
      continuous_const)).max
      (continuous_iff_continuousAt.2 fun p ↦ ContinuousAt.finset_sup'_apply hne fun j _ ↦
        (continuous_const.sub ((hc1 j).div_const 2)).continuousAt)
  let c : Fin (l + 2) → ℝ := fun m ↦ 2 - if m = i then 2 * (l : ℝ) + 3 else 0
  have hc : ∑ m, c m = 1 := by
    simp only [c, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    push_cast
    ring
  let v : TopologicalSimplex (l + 1) × I → Fin (l + 2) → ℝ := fun p m ↦
    c m + (p.1.1 m - c m) / g p
  have hv : ∀ p, v p ∈ stdSimplex ℝ (Fin (l + 2)) := fun p ↦ by
    refine ⟨fun m ↦ ?_, ?_⟩
    · show 0 ≤ c m + (p.1.1 m - c m) / g p
      have h : 0 ≤ c m * g p + (p.1.1 m - c m) := by
        by_cases hm : m = i
        · simp only [c, hm, if_true]
          have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
          nlinarith [p.1.2.1 i, hg1 p, hg0 p]
        · simp only [c, hm, if_false]
          linarith [hgj p m hm]
      have := hg0 p
      rw [show c m + (p.1.1 m - c m) / g p = (c m * g p + (p.1.1 m - c m)) / g p by
        field_simp]
      positivity
    · show ∑ m, (c m + (p.1.1 m - c m) / g p) = 1
      rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib (fun m ↦ p.1.1 m) c,
        hc, show ∑ m, p.1.1 m = 1 from p.1.2.2, sub_self, zero_div, add_zero]
  have ht : ∀ p, (1 : ℝ) / 2 + ((p.2 : ℝ) - 1 / 2) / g p ∈ Set.Icc (0 : ℝ) 1 := fun p ↦ by
    have h := abs_le.1 ((hgt p).trans_eq' rfl)
    have e : |((p.2 : ℝ) - 1 / 2) / g p| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (hg0 p), div_le_iff₀ (hg0 p)]
      exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
    exact ⟨by linarith [(abs_le.1 e).1], by linarith [(abs_le.1 e).2]⟩
  refine ⟨⟨fun p ↦ (⟨v p, hv p⟩, ⟨_, ht p⟩), ?_⟩, fun p ↦ ?_, fun p hp ↦ ?_⟩
  · refine (Continuous.subtype_mk (continuous_pi fun m ↦ ?_) hv).prodMk
      (Continuous.subtype_mk ?_ ht)
    · exact continuous_const.add (((hc1 m).sub continuous_const).div hgc fun p ↦ (hg0 p).ne')
    · exact continuous_const.add (((continuous_subtype_val.comp continuous_snd).sub
        continuous_const).div hgc fun p ↦ (hg0 p).ne')
  · obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup' hne fun j ↦ 1 - p.1.1 j / 2
    rcases max_choice |2 * (p.2 : ℝ) - 1|
      ((Finset.univ.erase i).sup' hne fun j ↦ 1 - p.1.1 j / 2) with h | h
    · refine Or.inr ?_
      have h' : g p = |2 * (p.2 : ℝ) - 1| := h
      rcases abs_choice (2 * (p.2 : ℝ) - 1) with ha | ha
      · refine Or.inr (Subtype.ext (show (1 : ℝ) / 2 + ((p.2 : ℝ) - 1 / 2) / g p = 1 from ?_))
        have : ((p.2 : ℝ) - 1 / 2) / g p = 1 / 2 := by
          rw [div_eq_iff (hg0 p).ne', h', ha]; ring
        linarith
      · refine Or.inl (Subtype.ext (show (1 : ℝ) / 2 + ((p.2 : ℝ) - 1 / 2) / g p = 0 from ?_))
        have : ((p.2 : ℝ) - 1 / 2) / g p = -(1 / 2) := by
          rw [div_eq_iff (hg0 p).ne', h', ha]; ring
        linarith
    · refine Or.inl ⟨j, (Finset.mem_erase.1 hj).1, ?_⟩
      have h' : g p = 1 - p.1.1 j / 2 := h.trans he
      show c j + (p.1.1 j - c j) / g p = 0
      have hcj : c j = 2 := by simp [c, (Finset.mem_erase.1 hj).1]
      have : (p.1.1 j - c j) / g p = -2 := by
        rw [div_eq_iff (hg0 p).ne', h', hcj]; ring
      linarith
  · have hge : g p = 1 := le_antisymm (hg1 p) (by
      rcases hp with ⟨j, hj, h0⟩ | h | h
      · linarith [hgj p j hj]
      · have := hgt p; rw [h] at this; simpa using this
      · have := hgt p; rw [h] at this; norm_num at this; exact this)
    exact Prod.ext (Subtype.ext (funext fun m ↦
      show c m + (p.1.1 m - c m) / g p = p.1.1 m by rw [hge]; ring))
      (Subtype.ext (show (1 : ℝ) / 2 + ((p.2 : ℝ) - 1 / 2) / g p = p.2 by rw [hge]; ring))

end CobordismProgram.Stabilisation
