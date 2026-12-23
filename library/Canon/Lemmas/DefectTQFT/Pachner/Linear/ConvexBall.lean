/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Fan
import Canon.Lemmas.DefectTQFT.Pachner.Linear.GeneralPosition
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Height
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic

/-!
# Convex balls and regular fans

* `DefectTQFT.Linear.IsConvexBall`: regular triangulations of convex bodies.
* `DefectTQFT.Linear.moves_join_cone_of_isRegular`: their join with a regular fan is joined to a
  cone.
-/

open Finset Module Filter Topology

namespace DefectTQFT.Linear

noncomputable section

/-- The coefficients of a boundary. -/
theorem bd_apply {V : Type*} [DecidableEq V] (x : Chain V) (s : Finset V) :
    bd x s = ∑ t ∈ x.support, if ∃ q ∈ t, t.erase q = s then x t else 0 := by
  rw [bd, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  refine sum_congr rfl fun t _ => ?_
  rw [← bd_simplex, Finsupp.smul_apply, bd_simplex_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- In a cycle, a wall of one simplex is a wall of another. -/
theorem exists_erase_eq_of_bd_eq_zero {V : Type*} [DecidableEq V] {x : Chain V} (hx : bd x = 0)
    {s : Finset V} (hs : s ∈ x.support) {v : V} (hv : v ∈ s) :
    ∃ t ∈ x.support, t ≠ s ∧ ∃ u ∈ t, t.erase u = s.erase v := by
  by_contra! h
  have := congrArg (fun y => y (s.erase v)) hx
  rw [bd_apply, sum_eq_single_of_mem s hs fun t ht hts => if_neg ?_, if_pos ⟨v, hv, rfl⟩] at this
  · exact Finsupp.mem_support_iff.1 hs this
  · exact fun ⟨u, hu, hu'⟩ => h t ht hts u hu hu'

/-- The simplices of a join of chains whose vertices are told apart by `p`. -/
theorem mem_support_join {V : Type*} [DecidableEq V] {x y : Chain V} (p : V → Prop)
    [DecidablePred p] (hx : ∀ t ∈ x.support, ∀ v ∈ t, p v) (hy : ∀ t ∈ y.support, ∀ v ∈ t, ¬p v)
    {s : Finset V} : s ∈ (join x y).support ↔
      s.filter p ∈ x.support ∧ s.filter (¬p ·) ∈ y.support := by
  rw [Finsupp.mem_support_iff, join_apply_of_forall p hx hy, mul_ne_zero_iff,
    Finsupp.mem_support_iff, Finsupp.mem_support_iff]

theorem union_mem_support_join {V : Type*} [DecidableEq V] {x y : Chain V} (p : V → Prop)
    [DecidablePred p] (hx : ∀ t ∈ x.support, ∀ v ∈ t, p v) (hy : ∀ t ∈ y.support, ∀ v ∈ t, ¬p v)
    {t u : Finset V} (ht : t ∈ x.support) (hu : u ∈ y.support) : t ∪ u ∈ (join x y).support := by
  rw [mem_support_join p hx hy, filter_union, filter_union, filter_true_of_mem (hx t ht),
    filter_false_of_mem (hy u hu), filter_true_of_mem (hy u hu),
    filter_false_of_mem fun v hv h => h (hx t ht v hv), union_empty, empty_union]
  exact ⟨ht, hu⟩

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]

/-- The simplices of `C` lie in the zeros of `r`, where they have top dimension.  They are the
linear pieces of a convex function, and their outer walls are in the boundary of the convex hull
and are seen from `w₀`. -/
structure IsConvexBall (r : E →ᵃ[ℝ] N) (w₀ : E) (C : Chain E) : Prop where
  map_center : r w₀ = 0
  map_eq_zero : ∀ F ∈ C.support, ∀ x ∈ F, r x = 0
  card_eq : ∀ F ∈ C.support, F.card + finrank ℝ N = finrank ℝ E + 1
  affineIndependent : ∀ F ∈ C.support, AffineIndependent ℝ ((↑) : F → E)
  convex : ∃ h : E → ℝ, ∀ F ∈ C.support, ∃ a : E →ᵃ[ℝ] ℝ, (∀ x ∈ F, a x = h x) ∧
    ∀ F' ∈ C.support, ∀ x ∈ F', x ∉ F → a x < h x
  wall : ∀ s ∈ (bd C).support, ∃ φ : E →ᵃ[ℝ] ℝ, (∀ x ∈ s, φ x = 0) ∧ 0 < φ w₀ ∧
    ∀ F ∈ C.support, ∀ x ∈ F, 0 ≤ φ x ∧ (F.erase x = s → 0 < φ x)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ N] in
theorem IsFan.ne_zero {r : E →ᵃ[ℝ] N} {L : Chain E} (hL : IsFan r L) :
    ∀ s ∈ L.support, ∀ v ∈ s, ¬r v = 0 := fun s hs v hv =>
  (hL.linearIndependent s hs).ne_zero ⟨v, hv⟩

omit [FiniteDimensional ℝ N] in
/-- The join of a regular convex ball and a regular fan is joined to a cone. -/
theorem moves_join_cone_of_isRegular {r : E →ᵃ[ℝ] N} {w₀ : E} {C L : Chain E}
    (hC : IsConvexBall r w₀ C) (hL : IsFan r L) (hL' : IsRegular r L) {Y : Set (Finset E)}
    (hY : Y.Finite) (hCL : ∀ s ∈ (join C L).support, s ∉ Y) (hw : ∀ s ∈ Y, w₀ ∉ s) :
    ∀ᶠ w in 𝓝 w₀ ⊓ residual E, Moves Y (join C L) (join (simplex {w}) (join (bd C) L)) := by
  classical
  obtain ⟨h, hh⟩ := hC.convex
  choose! a ha ha' using hh
  obtain ⟨H, m, hm, hm'⟩ := hL'
  have hsupp : ∀ {s}, s ∈ (join C L).support ↔
      s.filter (r · = 0) ∈ C.support ∧ s.filter (¬r · = 0) ∈ L.support :=
    mem_support_join _ hC.map_eq_zero hL.ne_zero
  have hcard : ∀ s ∈ (join C L).support, s.card = finrank ℝ E + 1 := fun s hs => by
    rw [← card_filter_add_card_filter_not (r · = 0), hL.card_eq _ (hsupp.1 hs).2,
      hC.card_eq _ (hsupp.1 hs).1]
  have hind : ∀ s ∈ (join C L).support, AffineIndependent ℝ ((↑) : s → E) := fun s hs => by
    have := affineIndependent_union (r := r) (hC.map_eq_zero _ (hsupp.1 hs).1)
      (hC.affineIndependent _ (hsupp.1 hs).1) (hL.linearIndependent _ (hsupp.1 hs).2)
    rwa [filter_union_filter_not_eq] at this
  -- the correction that takes an affine function to zero at the vertices off the ball
  have hψ : ∀ (s : Finset E) (f : E → ℝ), s ∈ (join C L).support →
      ∃ ψ : Dual ℝ N, ∀ x ∈ s, r x ≠ 0 → ψ (r x) = f x := fun s f hs => by
    obtain ⟨ψ, hψ⟩ := exists_dual_eq (hL.linearIndependent _ (hsupp.1 hs).2) f
    exact ⟨ψ, fun x hx hx' => hψ x (mem_filter.2 ⟨hx, hx'⟩)⟩
  choose! ψ hψ' using fun s => hψ s (a (s.filter (r · = 0)))
  -- a large factor for the heights off the ball
  have hK : ∀ᶠ K : ℝ in atTop, ∀ s ∈ (join C L).support, ∀ t ∈ L.support, ∀ x ∈ t,
      m (s.filter (¬r · = 0)) (r x) < H x → a (s.filter (r · = 0)) x - ψ s (r x) <
        K * (H x - m (s.filter (¬r · = 0)) (r x)) := by
    refine (eventually_all_finset _).2 fun s _ => (eventually_all_finset _).2 fun t _ =>
      (eventually_all_finset _).2 fun x _ => eventually_imp_distrib_left.2 fun hx => ?_
    exact (tendsto_id.atTop_mul_const (sub_pos.2 hx)).eventually_gt_atTop _
  obtain ⟨K, hK⟩ := hK.exists
  set A : Finset E → E →ᵃ[ℝ] ℝ := fun s => a (s.filter (r · = 0)) +
    (K • m (s.filter (¬r · = 0)) - ψ s).toAffineMap.comp r with hA
  have hA' : ∀ s x, A s x = a (s.filter (r · = 0)) x +
      (K * m (s.filter (¬r · = 0)) (r x) - ψ s (r x)) := fun s x => by simp [hA]
  have hAe : ∀ s ∈ (join C L).support, ∀ x ∈ s, A s x = if r x = 0 then h x else K * H x := by
    intro s hs x hx
    rw [hA']
    split_ifs with hr
    · rw [hr, map_zero, map_zero, mul_zero, sub_zero, add_zero,
        ha _ (hsupp.1 hs).1 x (mem_filter.2 ⟨hx, hr⟩)]
    · rw [hψ' s hs x hx hr, hm _ (hsupp.1 hs).2 x (mem_filter.2 ⟨hx, hr⟩)]
      ring
  have hAlt : ∀ F ∈ (join C L).support, ∀ F' ∈ (join C L).support, ∀ q ∈ F, ∀ q' ∈ F',
      F.erase q = F'.erase q' → q ≠ q' →
      (∀ x ∈ F.erase q, A F x = A F' x) ∧ A F q' < A F' q' := by
    intro F hF F' hF' q hq q' hq' hqq hne
    have hq'F : q' ∉ F := fun h => notMem_erase q' F' (hqq ▸ mem_erase.2 ⟨hne.symm, h⟩)
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [hAe F hF x (mem_of_mem_erase hx), hAe F' hF' x (mem_of_mem_erase (hqq ▸ hx))]
    rw [hAe F' hF' q' hq', hA']
    split_ifs with hr
    · rw [hr, map_zero, map_zero, mul_zero, sub_zero, add_zero]
      exact ha' _ (hsupp.1 hF).1 _ (hsupp.1 hF').1 q' (mem_filter.2 ⟨hq', hr⟩)
        fun h => hq'F (mem_filter.1 h).1
    · have h₁ : (F.filter (r · = 0)).erase q = F'.filter (r · = 0) := by
        rw [← filter_erase, hqq, filter_erase]
        exact erase_eq_of_notMem fun h => hr (mem_filter.1 h).2
      have h₂ : ¬r q = 0 := fun h => by
        have h₃ := card_erase_of_mem (mem_filter.2 ⟨hq, h⟩ : q ∈ F.filter (r · = 0))
        have h₄ := card_pos.2 ⟨q, (mem_filter.2 ⟨hq, h⟩ : q ∈ F.filter (r · = 0))⟩
        have h₅ := hC.card_eq _ (hsupp.1 hF).1
        have h₆ := hC.card_eq _ (hsupp.1 hF').1
        rw [h₁] at h₃
        omega
      have h₃ : (F.filter (¬r · = 0)).erase q = (F'.filter (¬r · = 0)).erase q' := by
        rw [← filter_erase, hqq, filter_erase]
      have := hK F hF _ (hsupp.1 hF').2 q' (mem_filter.2 ⟨hq', hr⟩)
        (hm' _ (hsupp.1 hF).2 _ (hsupp.1 hF').2 q (mem_filter.2 ⟨hq, h₂⟩) q'
          (mem_filter.2 ⟨hq', hr⟩) h₃ hne)
      linarith
  have hout : ∀ᶠ w in 𝓝 w₀, ∀ F ∈ (join C L).support, ∀ q ∈ F,
      (∀ F' ∈ (join C L).support, F.erase q ⊆ F' → F' = F) →
      ∃ φ : E →ᵃ[ℝ] ℝ, (∀ x ∈ F.erase q, φ x = 0) ∧ 0 < φ q ∧ 0 < φ w := by
    refine (eventually_all_finset _).2 fun F hF => (eventually_all_finset _).2 fun q hq =>
      eventually_imp_distrib_left.2 fun hout => ?_
    have hout' : ∀ s ∈ C.support, ∀ t ∈ L.support, F.erase q ⊆ s ∪ t →
        s = F.filter (r · = 0) ∧ t = F.filter (¬r · = 0) := fun s hs t ht hsub => by
      rw [← hout _ (union_mem_support_join (r · = 0) hC.map_eq_zero hL.ne_zero hs ht) hsub]
      rw [filter_union, filter_union, filter_true_of_mem (hC.map_eq_zero s hs),
        filter_false_of_mem (hL.ne_zero t ht), filter_true_of_mem (hL.ne_zero t ht),
        filter_false_of_mem fun v hv h => h (hC.map_eq_zero s hs v hv), union_empty, empty_union]
      exact ⟨rfl, rfl⟩
    obtain ⟨φ, h₁, h₂, h₃⟩ : ∃ φ : E →ᵃ[ℝ] ℝ,
        (∀ x ∈ F.erase q, φ x = 0) ∧ 0 < φ q ∧ 0 < φ w₀ := by
      by_cases hr : r q = 0
      · obtain ⟨φ, h₁, h₂, h₃⟩ := hC.wall ((F.filter (r · = 0)).erase q) <| by
          rw [Finsupp.mem_support_iff, bd_apply, sum_eq_single_of_mem _ (hsupp.1 hF).1
            fun t ht hne => if_neg ?_, if_pos ⟨q, mem_filter.2 ⟨hq, hr⟩, rfl⟩]
          · exact Finsupp.mem_support_iff.1 (hsupp.1 hF).1
          rintro ⟨u, hu, htu⟩
          refine hne (hout' t ht _ (hsupp.1 hF).2 fun x hx => ?_).1
          by_cases hx' : r x = 0
          · exact mem_union_left _ (mem_of_mem_erase (htu ▸ mem_erase.2 ⟨(mem_erase.1 hx).1,
              mem_filter.2 ⟨mem_of_mem_erase hx, hx'⟩⟩ : x ∈ t.erase u))
          · exact mem_union_right _ (mem_filter.2 ⟨mem_of_mem_erase hx, hx'⟩)
        obtain ⟨χ, hχ⟩ := hψ F φ hF
        refine ⟨φ - χ.toAffineMap.comp r, fun x hx => ?_, ?_, ?_⟩
        · by_cases hx' : r x = 0
          · simpa [hx'] using h₁ x (mem_erase.2 ⟨(mem_erase.1 hx).1,
              mem_filter.2 ⟨mem_of_mem_erase hx, hx'⟩⟩)
          · simp [hχ x (mem_of_mem_erase hx) hx']
        · simpa [hr] using (h₃ _ (hsupp.1 hF).1 q (mem_filter.2 ⟨hq, hr⟩)).2 rfl
        · simpa [hC.map_center] using h₂
      · obtain ⟨t, ht, hne, u, hu, htu⟩ := exists_erase_eq_of_bd_eq_zero hL.bd_eq_zero
          (hsupp.1 hF).2 (mem_filter.2 ⟨hq, hr⟩)
        refine (hne (hout' _ (hsupp.1 hF).1 t ht fun x hx => ?_).2).elim
        by_cases hx' : r x = 0
        · exact mem_union_left _ (mem_filter.2 ⟨mem_of_mem_erase hx, hx'⟩)
        · exact mem_union_right _ (mem_of_mem_erase (htu ▸ mem_erase.2 ⟨(mem_erase.1 hx).1,
            mem_filter.2 ⟨mem_of_mem_erase hx, hx'⟩⟩ : x ∈ t.erase u))
    filter_upwards [φ.continuous_of_finiteDimensional.continuousAt.eventually (lt_mem_nhds h₃)]
      with w hw using ⟨φ, h₁, h₂, hw⟩
  have hspan : ∀ᶠ w in residual E, ∀ F ∈ (join C L).support, ∀ q ∈ F,
      w ∉ affineSpan ℝ (F.erase q : Set E) := by
    refine (eventually_all_finset _).2 fun F hF => (eventually_all_finset _).2 fun q hq =>
      eventually_notMem_residual fun h => ?_
    have h₁ : AffineIndependent ℝ ((↑) : F.erase q → E) := (hind F hF).mono (erase_subset q F)
    have h₂ := h₁.affineSpan_eq_top_iff_card_eq_finrank_add_one.1
      (by rw [Subtype.range_coe_subtype]; exact h)
    have h₃ := card_erase_of_mem hq
    have h₄ := hcard F hF
    simp only [Fintype.card_coe] at h₂
    omega
  have hwY : ∀ᶠ w in 𝓝 w₀, ∀ s ∈ Y, w ∉ s := (eventually_all_finite hY).2 fun s hs =>
    s.finite_toSet.isClosed.isOpen_compl.mem_nhds (hw s hs)
  filter_upwards [hout.filter_mono inf_le_left, hspan.filter_mono inf_le_right,
    hwY.filter_mono inf_le_left] with w h₁ h₂ h₃
  have := moves_cone (Y := Y) A (fun F hF => ⟨hcard F hF, hind F hF⟩) hAlt h₂ h₁
    fun F hF => ⟨hCL F hF, fun q _ hq => h₃ _ hq (mem_insert_self _ _)⟩
  rwa [bd_join, hL.bd_eq_zero, map_zero, add_zero] at this

end

end DefectTQFT.Linear
