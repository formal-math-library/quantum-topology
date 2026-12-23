/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.Levels

/-!
# Surfaces with the same graph between two levels

A planar surface that is regular at two levels is determined by its graph between them: any surface
with the same graph is below the lower level over the same part of the plane.

## Main results

* `AdditionalLemmas.CircleCore.agree_of_graph`
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {P : Set (ℝ × ℝ)} {M N : ℝ × ℝ → ℝ} {A B : ℝ}

/-- Near a regular point at one of two levels there are points between them. -/
theorem mem_closure_preimage_Ioo (hM : Continuous M) (hAB : A < B) {q : ℝ × ℝ}
    (hq : M q ∈ Icc A B) (h : ∃ v, fderiv ℝ M q v ≠ 0) : q ∈ closure (M ⁻¹' Ioo A B) := by
  by_contra hc
  have hc' : ∀ᶠ p in 𝓝 q, p ∉ M ⁻¹' Ioo A B := mem_interior_iff_mem_nhds.1
    ((interior_compl (s := M ⁻¹' Ioo A B)).symm ▸ hc : q ∈ interior (M ⁻¹' Ioo A B)ᶜ)
  obtain ⟨v, hv⟩ := h
  refine hv ?_
  rw [(?_ : IsLocalExtr M q).fderiv_eq_zero]
  · rfl
  rcases hq.1.eq_or_lt with h | h
  · refine Or.inr ?_
    filter_upwards [hc', hM.continuousAt.eventually (gt_mem_nhds (h ▸ hAB : M q < B))] with p hp hp'
    exact h ▸ not_lt.1 fun h' => hp ⟨h', hp'⟩
  · obtain h' | h' := hq.2.eq_or_lt
    · refine Or.inl ?_
      filter_upwards [hc', hM.continuousAt.eventually (lt_mem_nhds h)] with p hp hp'
      exact h' ▸ not_lt.1 fun h'' => hp ⟨hp', h''⟩
    · exact (hc (subset_closure ⟨h, h'⟩)).elim

/-- Two heights that agree between two levels are below the lower one at the same points. -/
theorem lt_of_forall_eq (hP : IsCompact P) (hM : Continuous M) (hN : Continuous N) (hAB : A < B)
    (hMP : ∀ q ∈ P, M q ≤ B → q ∈ interior P)
    (h : ∀ q ∈ P, M q ∈ Icc A B ∨ N q ∈ Icc A B → N q = M q) {q : ℝ × ℝ} (hq : q ∈ P)
    (hqA : M q < A) : N q < A := by
  by_contra! hqN
  let W : Set (ℝ × ℝ) := P ∩ (M ⁻¹' Iic A ∩ N ⁻¹' Ici B)
  have hW : W = interior P ∩ (M ⁻¹' Iio A ∩ N ⁻¹' Ioi B) := by
    refine Subset.antisymm ?_ (inter_subset_inter interior_subset (inter_subset_inter
      (preimage_mono Iio_subset_Iic_self) (preimage_mono Ioi_subset_Ici_self)))
    rintro p ⟨hp, h₁, h₂⟩
    have h₁' : M p ≤ A := h₁
    have h₂' : B ≤ N p := h₂
    refine ⟨hMP p hp (h₁'.trans hAB.le), lt_of_le_of_ne h₁' fun e => ?_,
      lt_of_le_of_ne h₂' fun e => ?_⟩
    · have := h p hp (.inl ⟨e.ge, e.le.trans hAB.le⟩)
      linarith
    · have := h p hp (.inr ⟨hAB.le.trans e.le, e.ge⟩)
      linarith
  have hc : IsClopen W := ⟨hP.isClosed.inter ((isClosed_Iic.preimage hM).inter
    (isClosed_Ici.preimage hN)), hW ▸ isOpen_interior.inter ((isOpen_Iio.preimage hM).inter
      (isOpen_Ioi.preimage hN))⟩
  have hqW : q ∈ W := by
    refine ⟨hq, hqA.le, show B ≤ N q from le_of_not_gt fun hB => ?_⟩
    have := h q hq (.inr ⟨hqN, hB.le⟩)
    linarith
  obtain h' | h' := isClopen_iff.1 hc
  · exact (h' ▸ hqW : q ∈ (∅ : Set (ℝ × ℝ)))
  · have hu : P = univ := univ_subset_iff.1 (h'.symm.trans_subset inter_subset_left)
    exact noncompact_univ (ℝ × ℝ) (hu ▸ hP)

/-- **Surfaces with the same graph between two levels agree**, if they are regular there. -/
theorem agree_of_graph (hP : IsCompact P) (hM : ContDiff ℝ ∞ M) (hN : ContDiff ℝ ∞ N) (hAB : A < B)
    (hMP : ∀ q ∈ P, M q ≤ B → q ∈ interior P) (hNP : ∀ q ∈ P, N q ≤ B → q ∈ interior P)
    (rM : ∀ q, M q = A ∨ M q = B → ∃ v, fderiv ℝ M q v ≠ 0)
    (rN : ∀ q, N q = A ∨ N q = B → ∃ v, fderiv ℝ N q v ≠ 0)
    (h : ∀ q ∈ P, ∀ t ∈ Ioo A B, M q = t ↔ N q = t) : Agree P M A B N := by
  have key {M N : ℝ × ℝ → ℝ} (hM : ContDiff ℝ ∞ M) (hN : ContDiff ℝ ∞ N)
      (hMP : ∀ q ∈ P, M q ≤ B → q ∈ interior P)
      (rM : ∀ q, M q = A ∨ M q = B → ∃ v, fderiv ℝ M q v ≠ 0)
      (h : ∀ q ∈ P, ∀ t ∈ Ioo A B, M q = t ↔ N q = t) {q : ℝ × ℝ} (hq : q ∈ P)
      (hqM : M q ∈ Icc A B) : N q = M q ∧ fderiv ℝ N q = fderiv ℝ M q := by
    have hU : IsOpen (interior P ∩ M ⁻¹' Ioo A B) :=
      isOpen_interior.inter (isOpen_Ioo.preimage hM.continuous)
    have h₁ : interior P ∩ M ⁻¹' Ioo A B ⊆ {p | N p = M p ∧ fderiv ℝ N p = fderiv ℝ M p} := by
      refine fun p hp =>
        ⟨(h p (interior_subset hp.1) _ hp.2).1 rfl, Filter.EventuallyEq.fderiv_eq ?_⟩
      filter_upwards [hU.mem_nhds hp] with p' hp'
      exact (h p' (interior_subset hp'.1) _ hp'.2).1 rfl
    have h₂ : IsClosed {p | N p = M p ∧ fderiv ℝ N p = fderiv ℝ M p} :=
      (isClosed_eq hN.continuous hM.continuous).inter
        (isClosed_eq (hN.continuous_fderiv (by simp)) (hM.continuous_fderiv (by simp)))
    refine closure_minimal h₁ h₂ ?_
    by_cases hqI : M q ∈ Ioo A B
    · exact subset_closure ⟨hMP q hq hqM.2, hqI⟩
    · have hr := rM q (by
        by_contra! H
        exact hqI ⟨lt_of_le_of_ne hqM.1 (Ne.symm H.1), lt_of_le_of_ne hqM.2 H.2⟩)
      exact isOpen_interior.inter_closure ⟨hMP q hq hqM.2,
        mem_closure_preimage_Ioo hM.continuous hAB hqM hr⟩
  have h' : ∀ q ∈ P, ∀ t ∈ Ioo A B, N q = t ↔ M q = t := fun q hq t ht => (h q hq t ht).symm
  have e (q) (hq : q ∈ P) : M q ∈ Icc A B ∨ N q ∈ Icc A B → N q = M q := by
    rintro (h₁ | h₁)
    · exact (key hM hN hMP rM h hq h₁).1
    · exact (key hN hM hNP rN h' hq h₁).1.symm
  refine ⟨fun q hq hqM => (key hM hN hMP rM h hq hqM).1, fun q hq hqM => ?_, fun q hq hqM =>
    lt_of_forall_eq hP hM.continuous hN.continuous hAB hMP e hq hqM, fun q hq hqM => ?_⟩
  · exact (key hM hN hMP rM h hq hqM).2 ▸ (hN.differentiable (by simp) q).hasFDerivAt
  · by_contra! hB
    rcases lt_or_ge (N q) A with h₁ | h₁
    · exact ((lt_of_forall_eq hP hN.continuous hM.continuous hAB hNP
        (fun q hq h => (e q hq h.symm).symm) hq h₁).trans hAB).not_gt hqM
    · exact (e q hq (.inr ⟨h₁, hB⟩)).trans_gt hqM |>.not_ge hB

end AdditionalLemmas.CircleCore

end
