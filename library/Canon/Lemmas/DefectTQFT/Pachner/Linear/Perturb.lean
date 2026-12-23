/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Moving one vertex a little keeps linear Pachner moves

* `DefectTQFT.Linear.Moves.eventually`.
-/

open Finset Module Filter Topology

namespace DefectTQFT.Linear

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

/-- The simplex `s` with `w` for its vertex `w₀`. -/
def replace (w₀ w : E) (s : Finset E) : Finset E := s.image (Function.update id w₀ w)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem replace_erase {w₀ w : E} {s : Finset E} (h : Set.InjOn (Function.update id w₀ w) s) {q : E}
    (hq : q ∈ s) :
    replace w₀ w (s.erase q) = (replace w₀ w s).erase (Function.update id w₀ w q) := by
  rw [replace, erase_eq, image_sdiff_of_injOn h (singleton_subset_iff.2 hq), image_singleton,
    ← erase_eq, replace]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A point that is moved a little meets none of finitely many others. -/
theorem eventually_injOn_update (w₀ : E) (P : Finset E) :
    ∀ᶠ w in 𝓝 w₀, Set.InjOn (Function.update id w₀ w) P := by
  have h : ∀ᶠ w in 𝓝 w₀, w ∉ (P.erase w₀ : Set E) :=
    (P.erase w₀).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [h] with w hw x hx y hy hxy
  by_contra hne
  rcases eq_or_ne x w₀ with rfl | hx₀
  · rw [Function.update_self, Function.update_of_ne (Ne.symm hne), id] at hxy
    exact hw (mem_coe.2 (mem_erase.2 ⟨hxy ▸ Ne.symm hne, hxy ▸ hy⟩))
  · rw [Function.update_of_ne hx₀, id] at hxy
    rcases eq_or_ne y w₀ with rfl | hy₀
    · rw [Function.update_self] at hxy
      exact hw (mem_coe.2 (mem_erase.2 ⟨hxy ▸ hne, hxy ▸ hx⟩))
    · rw [Function.update_of_ne hy₀, id] at hxy
      exact hne hxy

omit [FiniteDimensional ℝ E] in
/-- An independent face stays one when a vertex is moved a little. -/
theorem eventually_affineIndependent {s : Finset E}
    (h : AffineIndependent ℝ ((↑) : s → E)) (w₀ : E) :
    ∀ᶠ w in 𝓝 w₀, AffineIndependent ℝ ((↑) : replace w₀ w s → E) := by
  have hcont : Continuous fun w (x : s) => Function.update id w₀ w (x : E) :=
    continuous_pi fun x => (continuous_apply (x : E)).comp
      ((continuous_const (y := id)).update w₀ continuous_id)
  have hopen := (isOpen_setOfPred_affineIndependent (𝕜 := ℝ) (E := E) (ι := s)).preimage hcont
  have h₀ : Function.update id w₀ w₀ = (id : E → E) := Function.update_eq_self w₀ id
  filter_upwards [hopen.mem_nhds (by simpa [h₀] using h)] with w hw
  have hr : Set.range (fun x : s => Function.update id w₀ w (x : E)) = replace w₀ w s := by
    ext x
    simp [replace]
  have := AffineIndependent.range hw
  rw [hr] at this
  exact this

omit [FiniteDimensional ℝ E] in
/-- The affine relation of `Q` annihilates affine functions. -/
theorem IsCircuit.sum_mul_map_eq_zero {Q : Finset E} {c : E → ℝ} (h : IsCircuit Q c)
    (f : E →ᵃ[ℝ] ℝ) : ∑ q ∈ Q, c q * f q = 0 := by
  have h₁ : ∑ q ∈ Q, c q * f.linear q = 0 := by
    simp_rw [← smul_eq_mul, ← map_smul]
    rw [← map_sum, h.sum_smul_eq_zero, map_zero]
  rw [f.decomp]
  simp only [Pi.add_apply, mul_add, sum_add_distrib, h₁, ← sum_mul, h.sum_eq_zero, zero_mul,
    add_zero]

/-- When a vertex of `Q` is moved a little, the affine relation keeps its signs. -/
theorem IsCircuit.eventually {Q : Finset E} {c : E → ℝ} (h : IsCircuit Q c) (w₀ : E) :
    ∀ᶠ w in 𝓝 w₀, ∃ c', IsCircuit (replace w₀ w Q) c' ∧
      ∀ q ∈ Q, 0 < c' (Function.update id w₀ w q) ↔ 0 < c q := by
  by_cases hw₀ : w₀ ∈ Q
  swap
  · refine .of_forall fun w => ⟨c, ?_, fun q hq => ?_⟩
    · rwa [replace, image_congr (g := id), image_id]
      exact fun q hq => Function.update_of_ne (ne_of_mem_of_not_mem hq hw₀) _ _
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hq hw₀), id]
  · have hcard : Fintype.card (Q.erase w₀) = finrank ℝ E + 1 := by
      rw [Fintype.card_coe, card_erase_of_mem hw₀, h.card_eq]
      rfl
    let B : AffineBasis (Q.erase w₀) ℝ E :=
      ⟨(↑), h.affineIndependent w₀ hw₀,
        (h.affineIndependent w₀ hw₀).affineSpan_eq_top_iff_card_eq_finrank_add_one.2 hcard⟩
    have hB (q : Q.erase w₀) : -c w₀ * B.coord q w₀ = c q := by
      have h₁ := h.sum_mul_map_eq_zero (B.coord q)
      rw [← add_sum_erase _ _ hw₀, ← sum_coe_sort (Q.erase w₀)] at h₁
      have h₂ (x : Q.erase w₀) : B.coord q x = if q = x then 1 else 0 := B.coord_apply q x
      simp only [h₂, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true] at h₁
      linarith
    have hsign (q : Q.erase w₀) : ∀ᶠ w in 𝓝 w₀, -c w₀ * B.coord q w ≠ 0 ∧
        (0 < -c w₀ * B.coord q w ↔ 0 < c q) := by
      have hcont : ContinuousAt (fun w => -c w₀ * B.coord q w) w₀ :=
        (continuous_const.mul (continuous_barycentric_coord B q)).continuousAt
      rw [ContinuousAt, hB] at hcont
      rcases (h.ne_zero q (mem_of_mem_erase q.2)).lt_or_gt with hq | hq
      · filter_upwards [hcont.eventually_lt_const hq] with w hw
        exact ⟨hw.ne, iff_of_false hw.not_gt hq.not_gt⟩
      · filter_upwards [hcont.eventually_const_lt hq] with w hw
        exact ⟨hw.ne', iff_of_true hw hq⟩
    filter_upwards [eventually_all.2 hsign, eventually_injOn_update w₀ Q,
      (eventually_all_finset Q).2 fun q hq => eventually_affineIndependent
        (h.affineIndependent q hq) w₀] with w hw hinj hind
    let c' (x : E) : ℝ := if hx : x ∈ Q.erase w₀ then -c w₀ * B.coord ⟨x, hx⟩ w else c w₀
    have hc' : c' (Function.update id w₀ w w₀) = c w₀ := by
      refine dif_neg fun h' => ?_
      rw [Function.update_self] at h'
      have := hinj (mem_of_mem_erase h') hw₀ (by
        rw [Function.update_of_ne (ne_of_mem_erase h'), Function.update_self, id])
      exact ne_of_mem_erase h' this
    have hc'' (q : Q.erase w₀) : c' (Function.update id w₀ w q) = -c w₀ * B.coord q w := by
      rw [Function.update_of_ne (ne_of_mem_erase q.2)]
      exact dif_pos q.2
    have hc₀ (q : E) (hq : q ∈ Q) : c' (Function.update id w₀ w q) ≠ 0 ∧
        (0 < c' (Function.update id w₀ w q) ↔ 0 < c q) := by
      rcases eq_or_ne q w₀ with rfl | hq₀
      · rw [hc']
        exact ⟨h.ne_zero q hq, .rfl⟩
      · exact hc'' ⟨q, mem_erase.2 ⟨hq₀, hq⟩⟩ ▸ hw ⟨q, mem_erase.2 ⟨hq₀, hq⟩⟩
    refine ⟨c', ⟨?_, ?_, ?_, ?_, ?_⟩, fun q hq => ?_⟩
    · rw [replace, card_image_of_injOn hinj, h.card_eq]
    · rw [replace, sum_image hinj, ← add_sum_erase _ _ hw₀, ← sum_coe_sort (Q.erase w₀)]
      simp only [hc', hc'', ← mul_sum, B.sum_coord_apply_eq_one]
      ring
    · rw [replace, sum_image hinj, ← add_sum_erase _ _ hw₀, ← sum_coe_sort (Q.erase w₀)]
      have (q : Q.erase w₀) : Function.update id w₀ w (q : E) = B q :=
        Function.update_of_ne (ne_of_mem_erase q.2) _ _
      simp only [hc', hc'']
      simp only [mul_smul, ← smul_sum, sum_neg_distrib, this, B.linear_combination_coord_eq_self,
        Function.update_self, neg_smul, add_neg_cancel]
    · simpa [replace] using fun q hq => (hc₀ q hq).1
    · intro _ hq'
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hq'
      exact replace_erase hinj hq ▸ hind q hq
    · exact (hc₀ q hq).2

/-- A move stays one when a vertex is moved a little. -/
theorem IsMove.eventually {Y : Set (Finset E)} (hY : Y.Finite) {T T' : Chain E} (h : IsMove Y T T')
    (w₀ : E) : ∀ᶠ w in 𝓝 w₀, IsMove (replace w₀ w '' Y) (T.mapDomain (replace w₀ w))
      (T'.mapDomain (replace w₀ w)) := by
  obtain ⟨Q, c, hc, hQ, rfl⟩ := h
  let P : Finset (Finset E) := insert Q (T.support ∪ hY.toFinset)
  filter_upwards [hc.eventually w₀, eventually_injOn_update w₀ (P.biUnion id)]
    with w ⟨c', hc', hcc'⟩ hP
  have hinj : Set.InjOn (replace w₀ w) (P.biUnion id).powerset := image_injOn_powerset_of_injOn hP
  have hPs {s : Finset E} (hs : s ∈ P) : s ⊆ P.biUnion id := subset_biUnion_of_mem id hs
  have hQP := hPs (mem_insert_self Q _)
  have hQinj := hP.mono (coe_subset.2 hQP)
  refine ⟨replace w₀ w Q, c', hc', fun _ hq' => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 hq'
    have hqP : Q.erase q ∈ (P.biUnion id).powerset := mem_powerset.2 ((erase_subset q Q).trans hQP)
    rw [← replace_erase hQinj hq]
    refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, hsq⟩
      exact (hQ q hq).1 (hinj (mem_powerset.2 (hPs (by simp [P, hs]))) hqP hsq ▸ hs)
    · have hT : (T.support : Set (Finset E)) ⊆ (P.biUnion id).powerset := fun s hs =>
        mem_powerset.2 (hPs (mem_insert_of_mem (mem_union_left _ hs)))
      rw [Finsupp.mapDomain_apply' _ _ hT hinj hqP, (hQ q hq).2]
      simp only [hcc' q hq]
  · rw [Finsupp.mapDomain_add, bd_simplex, bd_simplex, Finsupp.mapDomain_finsetSum, replace,
      sum_image hQinj]
    congr 1
    refine sum_congr rfl fun q hq => ?_
    rw [Finsupp.mapDomain_single, replace_erase hQinj hq, replace]

/-- A chain of moves stays one when a vertex is moved a little. -/
theorem Moves.eventually {Y : Set (Finset E)} (hY : Y.Finite) {T T' : Chain E} (h : Moves Y T T')
    (w₀ : E) : ∀ᶠ w in 𝓝 w₀, Moves (replace w₀ w '' Y) (T.mapDomain (replace w₀ w))
      (T'.mapDomain (replace w₀ w)) := by
  induction h with
  | refl => exact .of_forall fun _ => .refl
  | tail _ h ih => filter_upwards [ih, h.eventually hY w₀] with w using .tail

end

end DefectTQFT.Linear
