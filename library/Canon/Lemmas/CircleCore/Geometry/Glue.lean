/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.Levels
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Surfaces put into a sheet

A surface is put into a part of a sheet `t₁ = m - r x`. Where both are above a level, or both below
it, the result is so too.

## Main results

* `AdditionalLemmas.CircleCore.exists_glue`: the surface with the sheet outside.
* `AdditionalLemmas.CircleCore.IsGlued.agree`: it agrees with the surface up to a level that the sheet
  does not reach.
-/

open HigherFusion Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {P K : Set (ℝ × ℝ)} {M u : ℝ × ℝ → ℝ} {m r : ℝ}

/-- The height `u` is `M` over `K`, the sheet `t₁ = m - r x` outside `P`, and between both
elsewhere. -/
structure IsGlued (P K : Set (ℝ × ℝ)) (M : ℝ × ℝ → ℝ) (m r : ℝ) (u : ℝ × ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ u
  eq : ∀ q ∈ K, u q = M q
  eq_sheet : ∀ q ∉ P, u q = m - r * q.1
  mem : ∀ q, ∃ w ∈ Icc (0 : ℝ) 1, u q = (m - r * q.1) + w * (M q - (m - r * q.1))

/-- **A surface in a sheet.** -/
theorem exists_glue (hM : ContDiff ℝ ∞ M) (hK : IsClosed K) (hKP : K ⊆ interior P) (m r : ℝ) :
    ∃ u, IsGlued P K M m r u := by
  obtain ⟨χ, h1, h0, hχ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (n := ⊤) 𝓘(ℝ, ℝ × ℝ) hK hKP
  have hl : ContDiff ℝ ∞ fun q : ℝ × ℝ => m - r * q.1 := by fun_prop
  refine ⟨fun q => (m - r * q.1) + χ q * (M q - (m - r * q.1)),
    hl.add (χ.contMDiff.contDiff.mul (hM.sub hl)), fun q hq => ?_, fun q hq => ?_,
    fun q => ⟨χ q, hχ q, rfl⟩⟩
  · have h2 : χ q = 1 := h1.self_of_nhdsSet q hq
    rw [h2]
    ring
  · rw [h0 q hq]
    ring

theorem IsGlued.lt (h : IsGlued P K M m r u) {q : ℝ × ℝ} {c : ℝ} (h1 : m - r * q.1 < c)
    (h2 : M q < c) : u q < c := by
  obtain ⟨w, hw, e⟩ := h.mem q
  exact e ▸ (convex_Iio c).add_smul_sub_mem h1 h2 hw

theorem IsGlued.gt (h : IsGlued P K M m r u) {q : ℝ × ℝ} {c : ℝ} (h1 : c < m - r * q.1)
    (h2 : c < M q) : c < u q := by
  obtain ⟨w, hw, e⟩ := h.mem q
  exact e ▸ (convex_Ioi c).add_smul_sub_mem h1 h2 hw

/-- **The surface in a sheet agrees** with the given one up to a level that the sheet has not
reached. -/
theorem IsGlued.agree (h : IsGlued P K M m r u) (hM : Differentiable ℝ M) {A B : ℝ} (hAB : A ≤ B)
    (hB : ∀ q ∈ P, M q ≤ B → q ∈ interior K) (hs : ∀ q ∈ P, q ∉ K → B < m - r * q.1) :
    Agree P M A B u where
  eq q hq hM := h.eq q (interior_subset (hB q hq hM.2))
  hasFDerivAt q hq hq' := (hM q).hasFDerivAt.congr_of_eventuallyEq
    (Filter.eventually_of_mem (mem_interior_iff_mem_nhds.1 (hB q hq hq'.2)) h.eq)
  lt q hq hM := (h.eq q (interior_subset (hB q hq (hM.le.trans hAB)))).trans_lt hM
  gt q hq hM := by
    by_cases hK : q ∈ K
    · exact hM.trans_eq (h.eq q hK).symm
    · exact h.gt (hs q hq hK) hM

end AdditionalLemmas.CircleCore

end
