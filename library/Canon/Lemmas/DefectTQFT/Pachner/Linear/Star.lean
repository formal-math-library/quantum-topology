/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Induction

/-!
# Starring an inner simplex by linear Pachner moves

* `DefectTQFT.Linear.eventually_moves_star`: the star of a simplex is joined to the cone over its
  boundary from a point in general position near a point inside the simplex.
-/

open Finset Module Filter Topology

namespace DefectTQFT.Linear

noncomputable section

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Finset E}

/-- An affine function with given values at independent points. -/
theorem exists_affineMap_eq (h : AffineIndependent ℝ ((↑) : s → E)) (c : E → ℝ) :
    ∃ φ : E →ᵃ[ℝ] ℝ, ∀ x ∈ s, φ x = c x := by
  let r : E → E × ℝ := fun v => (v, 1)
  have h' : LinearIndependent ℝ fun v : s => r v := by
    rw [linearIndependent_iff_weights]
    intro d hd
    refine affineIndependent_iff_weights.1 h d ?_ ?_
    · simpa [r, Prod.snd_sum] using congrArg Prod.snd hd
    · simpa [r, Prod.fst_sum] using congrArg Prod.fst hd
  obtain ⟨ψ, hψ⟩ := exists_dual_eq h' c
  refine ⟨(ψ ∘ₗ LinearMap.inl ℝ E ℝ).toAffineMap + AffineMap.const ℝ E (ψ (0, 1)), fun x hx => ?_⟩
  rw [← hψ x hx]
  have : r x = LinearMap.inl ℝ E ℝ x + (0, 1) := by simp [r]
  rw [this, map_add]
  rfl

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

/-- The star of a simplex `A` with the point `x` inside is joined to the cone over its boundary from
each point near `x` in general position.  The simplex may be a vertex, which is moved then. -/
theorem eventually_moves_star {A : Finset E} {x : E} (hx : IsInner A x)
    {L : Chain E} (hbd : bd L = 0)
    (hL : ∀ s ∈ L.support, Disjoint A s ∧ (A ∪ s).card = finrank ℝ E + 1 ∧
      AffineIndependent ℝ ((↑) : ↥(A ∪ s) → E))
    (hside : ∀ s ∈ L.support, ∀ t ∈ L.support, ∀ v ∈ s, ∀ u ∈ t, s.erase v = t.erase u → v ≠ u →
      ∃ φ : E →ᵃ[ℝ] ℝ, (∀ y ∈ A ∪ s.erase v, φ y = 0) ∧ 0 < φ v ∧ φ u < 0)
    {Y : Set (Finset E)} (hY : Y.Finite) (hT : ∀ s ∈ (join (simplex A) L).support, s ∉ Y)
    (hxY : ∀ s ∈ Y, x ∉ s) :
    ∀ᶠ w in 𝓝 x ⊓ residual E,
      Moves Y (join (simplex A) L) (join (simplex {w}) (join (bd (simplex A)) L)) := by
  classical
  obtain rfl | hL0 := eq_or_ne L 0
  · simp only [map_zero]
    exact .of_forall fun _ => .refl
  obtain ⟨s₀, hs₀⟩ := Finsupp.support_nonempty_iff.2 hL0
  have hAi : AffineIndependent ℝ ((↑) : A → E) := (hL s₀ hs₀).2.2.mono subset_union_left
  obtain ⟨a, ha, ha₁, hax⟩ := hx
  have hA : A.Nonempty := nonempty_of_sum_ne_zero (ha₁.trans_ne one_ne_zero)
  set S := vectorSpan ℝ (A : Set E) with hS
  let r : E →ᵃ[ℝ] E ⧸ S := S.mkQ.toAffineMap - AffineMap.const ℝ E (S.mkQ x)
  have hr : ∀ y, r y = S.mkQ (y - x) := fun y => (map_sub S.mkQ y x).symm
  -- affine functions that vanish on `A`
  have hφx : ∀ φ : E →ᵃ[ℝ] ℝ, (∀ y ∈ A, φ y = 0) → φ x = 0 := fun φ hφ => by
    rw [← hax, map_sum_smul_of_sum_eq_one φ ha₁]
    exact sum_eq_zero fun y hy => by rw [hφ y hy, mul_zero]
  have hφ : ∀ φ : E →ᵃ[ℝ] ℝ, (∀ y ∈ A, φ y = 0) → ∃ ψ : Dual ℝ (E ⧸ S), ∀ y, ψ (r y) = φ y := by
    intro φ hφ
    refine ⟨S.liftQ φ.linear (Submodule.span_le.2 ?_), fun y => ?_⟩
    · rintro _ ⟨y, hy, z, hz, rfl⟩
      change φ.linear (y -ᵥ z) = 0
      rw [φ.linearMap_vsub, hφ y hy, hφ z hz, vsub_self]
    · rw [hr]
      change φ.linear (y -ᵥ x) = φ y
      rw [φ.linearMap_vsub, hφx φ hφ, vsub_eq_sub, sub_zero]
  have hdim : finrank ℝ (E ⧸ S) + A.card = finrank ℝ E + 1 := by
    have h₁ := S.finrank_quotient_add_finrank
    have h₂ := hAi.finrank_vectorSpan (n := A.card - 1)
      (by rw [Fintype.card_coe, Nat.sub_add_cancel hA.card_pos])
    rw [Subtype.range_coe_subtype] at h₂
    have h₃ := hA.card_pos
    change finrank ℝ S = _ at h₂
    omega
  have hF : IsFan r L := by
    refine ⟨hbd, fun s hs => ?_, fun s hs => ?_, fun s hs t ht v hv u hu h hne => ?_⟩
    · have h₁ := (hL s hs).2.1
      rw [card_union_of_disjoint (hL s hs).1] at h₁
      omega
    · refine linearIndependent_iff_weights.2 fun c hc v hv => ?_
      obtain ⟨φ, h₁⟩ := exists_affineMap_eq (hL s hs).2.2 fun y => if y = v then 1 else 0
      obtain ⟨ψ, hψ⟩ := hφ φ fun y hy => (h₁ y (mem_union_left _ hy)).trans
        (if_neg (ne_of_mem_of_not_mem hy (disjoint_right.1 (hL s hs).1 hv)))
      have h₂ := congrArg ψ hc
      simp only [map_sum, map_smul, hψ, map_zero, smul_eq_mul] at h₂
      rwa [sum_congr rfl fun y hy => by rw [h₁ y (mem_union_right _ hy)], sum_eq_single_of_mem v hv
        fun y _ hy => by rw [if_neg hy, mul_zero], if_pos rfl, mul_one] at h₂
    · obtain ⟨φ, h₁, h₂, h₃⟩ := hside s hs t ht v hv u hu h hne
      obtain ⟨ψ, hψ⟩ := hφ φ fun y hy => h₁ y (mem_union_left _ hy)
      simp only [← hψ] at h₁ h₂ h₃
      exact ⟨ψ, fun y hy => h₁ y (mem_union_right _ hy), h₂, h₃⟩
  have hs₁ : ∀ F ∈ (simplex A).support, F = A := fun F hF => by
    rwa [Finsupp.support_single _ one_ne_zero, mem_singleton] at hF
  have hC : IsConvexBall r x (simplex A) := by
    refine ⟨by rw [hr, sub_self, map_zero], fun F hF y hy => ?_, fun F hF => ?_, fun F hF => ?_,
      ⟨0, fun F hF => ⟨0, fun _ _ => rfl, fun F' hF' y hy hyF => ?_⟩⟩, fun s hs => ?_⟩
    · have h₁ : y - x = ∑ v ∈ A, a v • (y - v) := by
        simp only [smul_sub, sum_sub_distrib, ← sum_smul, ha₁, one_smul, hax]
      rw [hr, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, h₁]
      exact S.sum_mem fun v hv => S.smul_mem _
        (vsub_mem_vectorSpan ℝ (mem_coe.2 (hs₁ F hF ▸ hy)) (mem_coe.2 hv))
    · rw [hs₁ F hF, add_comm, hdim]
    · rwa [hs₁ F hF]
    · exact (hyF ((hs₁ F hF).symm ▸ hs₁ F' hF' ▸ hy)).elim
    · obtain ⟨F, hF, q, hq, rfl⟩ := exists_of_mem_support_bd hs
      obtain rfl := hs₁ F hF
      obtain ⟨φ, h₁⟩ := exists_affineMap_eq hAi fun y => if y = q then 1 else 0
      refine ⟨φ, fun y hy => ?_, ?_, fun F' hF' y hy => ?_⟩
      · rw [h₁ y (mem_of_mem_erase hy), if_neg (mem_erase.1 hy).1]
      · rw [← hax, map_sum_smul_of_sum_eq_one φ ha₁, sum_congr rfl fun y hy => by rw [h₁ y hy]]
        simpa [hq] using ha q hq
      · obtain rfl := hs₁ F' hF'
        rw [h₁ y hy]
        refine ⟨by split_ifs <;> norm_num, fun h => ?_⟩
        rw [if_pos ((erase_inj _ hy).1 h)]
        exact one_pos
  have hxA : x ∈ A → A = {x} := fun h => by
    by_contra hA₁
    obtain ⟨q, hq, hqx⟩ : ∃ q ∈ A, q ≠ x := by
      by_contra! h'
      exact hA₁ (eq_singleton_iff_unique_mem.2 ⟨h, h'⟩)
    obtain ⟨φ, h₁⟩ := exists_affineMap_eq hAi fun y => if y = q then 1 else 0
    have h₂ := map_sum_smul_of_sum_eq_one φ ha₁
    rw [hax, h₁ x h, if_neg hqx.symm, sum_congr rfl fun y hy => by rw [h₁ y hy]] at h₂
    exact (ha q hq).ne (by simpa [hq] using h₂)
  have hC' : IsConvexBall r x (join (simplex {x}) (bd (simplex A))) := by
    by_cases h : x ∈ A
    · rw [hxA h, bd_simplex, sum_singleton, erase_singleton, join_simplex,
        if_pos (disjoint_empty_right _), union_empty]
      exact hxA h ▸ hC
    · exact hC.cone fun F hF => (hs₁ F hF).symm ▸ h
  refine moves_join_cone hC hC' hF hY hT fun s hs h => ?_
  rcases hs with hs | hs | hs
  · obtain ⟨F, hF, q, hq, rfl⟩ := exists_of_mem_support_bd hs
    obtain rfl := hs₁ F hF
    have h' := hxA (mem_of_mem_erase h)
    rw [h'] at hq
    exact (mem_erase.1 h).1 (mem_singleton.1 hq).symm
  · exact hF.ne_zero s hs x h (by rw [hr, sub_self, map_zero])
  · exact hxY s hs h

end

end DefectTQFT.Linear
