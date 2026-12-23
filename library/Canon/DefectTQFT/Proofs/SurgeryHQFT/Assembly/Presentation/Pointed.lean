/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Path

/-!
# Moving the value of a map at a point

A map on a Hausdorff space is homotopic to one with any given value, in its path component, at a
point with a neighbourhood open in a normed space.

## Main results

* `DefectTQFT.SurgeryHQFT.exists_homotopic_apply_eq`: the homotopic map.
-/

open Set Topology Metric
open scoped unitInterval

universe u v

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {M : Type*}
  [TopologicalSpace M] [T2Space M] {X : Type v} [TopologicalSpace X]

/-- **A map takes a new value at a point after a homotopy.** -/
theorem exists_homotopic_apply_eq {U : Set E} (hU : IsOpen U) {φ : U → M}
    (hφ : IsOpenEmbedding φ) (c : U) (g : C(M, X)) {x : X} (γ : Path (g (φ c)) x) :
    ∃ g' : C(M, X), g.Homotopic g' ∧ g' (φ c) = x := by
  classical
  obtain ⟨δ, hδ, hball⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds c.2)
  set r : U → ℝ := fun v => ‖(v : E) - c‖ / δ with hr
  have hrc : Continuous r := by fun_prop
  set m : U × I → ℝ := fun p => 1 - min 1 (2 * (p.2 : ℝ)) * (1 - max 0 (min 1 (2 * r p.1 - 1)))
    with hm
  have hm01 : ∀ p, 0 ≤ m p ∧ m p ≤ 1 := fun p => by
    have h1 : 0 ≤ max 0 (min 1 (2 * r p.1 - 1)) := le_max_left _ _
    have h2 : max 0 (min 1 (2 * r p.1 - 1)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have h3 : 0 ≤ min 1 (2 * (p.2 : ℝ)) := le_min zero_le_one (by linarith [p.2.2.1])
    have h4 : min 1 (2 * (p.2 : ℝ)) ≤ 1 := min_le_left _ _
    constructor <;> simp only [hm] <;> nlinarith
  have hm1 : ∀ p : U × I, 1 ≤ r p.1 → m p = 1 := fun p hp => by
    simp only [hm]
    rw [min_eq_left (by linarith : (1 : ℝ) ≤ 2 * r p.1 - 1)]
    simp
  have hmem : ∀ p : U × I, (c : E) + m p • ((p.1 : E) - c) ∈ U := fun p => by
    rcases le_or_gt 1 (r p.1) with h | h
    · rw [hm1 p h, one_smul, add_sub_cancel]
      exact p.1.2
    · refine hball ?_
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (hm01 p).1]
      have h' : ‖(p.1 : E) - c‖ ≤ δ := ((div_lt_one hδ).1 h).le
      nlinarith [(hm01 p).2, norm_nonneg ((p.1 : E) - c)]
  set A : U × I → X := fun p => g (φ ⟨_, hmem p⟩) with hA
  have hAc : Continuous A := g.continuous.comp (hφ.continuous.comp (by fun_prop))
  set F : U × I → X := fun p => if 0 ≤ max (1 / 2 - (p.2 : ℝ)) (2 * r p.1 - 1) then A p else
    γ.extend ((2 * (p.2 : ℝ) - 1) * (1 - 2 * r p.1)) with hF
  have hzero : ∀ p : U × I, 1 / 2 ≤ (p.2 : ℝ) → 2 * r p.1 ≤ 1 → A p = g (φ c) := fun p h₁ h₂ => by
    have hm0 : m p = 0 := by
      simp only [hm]
      rw [min_eq_left (by linarith : (1 : ℝ) ≤ 2 * p.2),
        min_eq_right (by linarith : 2 * r p.1 - 1 ≤ (1 : ℝ)), max_eq_left (by linarith)]
      ring
    simp [hA, hm0]
  have hFc : Continuous F := by
    refine Continuous.if_le hAc (by fun_prop) continuous_const (by fun_prop) fun p hp => ?_
    have h₁ := le_max_left (1 / 2 - (p.2 : ℝ)) (2 * r p.1 - 1)
    have h₂ := le_max_right (1 / 2 - (p.2 : ℝ)) (2 * r p.1 - 1)
    rw [← hp] at h₁ h₂
    rw [hzero p (by linarith) (by linarith),
      show (2 * (p.2 : ℝ) - 1) * (1 - 2 * r p.1) = 0 from ?_, Path.extend_zero]
    rcases max_choice (1 / 2 - (p.2 : ℝ)) (2 * r p.1 - 1) with h | h <;> rw [h] at hp
    · rw [show 2 * (p.2 : ℝ) - 1 = 0 by linarith, zero_mul]
    · rw [show 1 - 2 * r p.1 = 0 by linarith, mul_zero]
  have hout : ∀ p : U × I, 1 ≤ r p.1 → F p = g (φ p.1) := fun p hp => by
    have h : A p = g (φ p.1) := by
      simp only [hA]
      congr 2
      exact Subtype.ext (by simp [hm1 p hp])
    simp only [hF]
    rw [if_pos (le_max_of_le_right (by linarith)), h]
  set K : Set M := φ '' {v | r v ≤ 1} with hK
  have hKc : IsClosed K := by
    refine (IsCompact.image ?_ hφ.continuous).isClosed
    rw [Subtype.isCompact_iff]
    have e : ((↑) : U → E) '' {v | r v ≤ 1} = closedBall (c : E) δ := by
      ext y
      simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right,
        mem_closedBall, dist_eq_norm, hr, div_le_one hδ]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hball (by simpa [dist_eq_norm] using h), h⟩⟩
    rw [e]
    exact isCompact_closedBall _ _
  let e := hφ.isEmbedding.toHomeomorph
  set H : M × I → X := fun p => if h : p.1 ∈ range φ then F (e.symm ⟨p.1, h⟩, p.2) else g p.1
    with hH
  have hHφ : ∀ v t, H (φ v, t) = F (v, t) := fun v t => by
    simp only [hH, mem_range_self, dite_true]
    exact congrArg (fun w => F (w, t)) (e.symm_apply_apply v)
  have hHout : ∀ p : M × I, p.1 ∉ K → H p = g p.1 := fun p hp => by
    by_cases h : p.1 ∈ range φ
    · obtain ⟨v, hv⟩ := h
      obtain ⟨y, t⟩ := p
      obtain rfl : φ v = y := hv
      rw [hHφ]
      exact hout (v, t) (le_of_lt (not_le.1 fun h => hp ⟨v, h, rfl⟩))
    · simp only [hH, h, dite_false]
  have hHc : Continuous H := continuous_iff_continuousAt.2 fun p => by
    by_cases h : p.1 ∈ range φ
    · refine ContinuousOn.continuousAt ?_ ((hφ.isOpen_range.preimage continuous_fst).mem_nhds h)
      rw [continuousOn_iff_continuous_domRestrict]
      have : (fun q : (Prod.fst ⁻¹' range φ : Set (M × I)) => H q) =
          fun q : (Prod.fst ⁻¹' range φ : Set (M × I)) => F (e.symm ⟨q.1.1, q.2⟩, q.1.2) :=
        funext fun q => dif_pos q.2
      show Continuous fun q : (Prod.fst ⁻¹' range φ : Set (M × I)) => H q
      rw [this]
      fun_prop
    · exact ((g.continuous.comp continuous_fst).continuousAt).congr (Filter.eventuallyEq_of_mem
        ((hKc.isOpen_compl.preimage continuous_fst).mem_nhds fun hk =>
          h (image_subset_range _ _ hk)) fun q hq => (hHout q hq).symm)
  refine ⟨⟨fun y => H (y, 1), hHc.comp (by fun_prop)⟩, ⟨⟨⟨fun p => H (p.2, p.1), by fun_prop⟩,
    fun y => ?_, fun y => rfl⟩⟩, ?_⟩
  · show H (y, 0) = g y
    by_cases h : y ∈ range φ
    · obtain ⟨v, rfl⟩ := h
      rw [hHφ]
      simp [hF, hA, hm]
    · simp only [hH, h, dite_false]
  · show H (φ c, 1) = x
    rw [hHφ]
    simp [hF, hr]
    norm_num

end DefectTQFT.SurgeryHQFT

end
