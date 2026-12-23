/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.Carried
import Canon.Lemmas.DefectTQFT.Bord.IsoComp
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# General points

Independent tuples of vectors have positive combinations with sum one that lie in no span of
fewer vectors of given finite sets.

## Main results

* `DefectTQFT.StratifiedComplex.exists_isGeneralPoint`;
* `DefectTQFT.StratifiedComplex.frameDet_ne_zero_of_isGeneralPoint`.
-/

open Finset

noncomputable section

namespace DefectTQFT.StratifiedComplex

variable {k : ℕ}

/-- Finitely many proper subspaces miss a point of the open simplex. -/
theorem exists_pos_forall_notMem [NeZero k] (U : Finset (Submodule ℝ (Fin k → ℝ)))
    (hU : ∀ u ∈ U, u ≠ ⊤) :
    ∃ a : Fin k → ℝ, (∀ i, 0 < a i) ∧ ∑ i, a i = 1 ∧ ∀ u ∈ U, a ∉ u := by
  classical
  have hdense : Dense (⋂ u ∈ U, ((u : Set (Fin k → ℝ))ᶜ)) := by
    induction U using Finset.induction with
    | empty => simp
    | insert u U _ ih =>
      rw [Finset.set_biInter_insert]
      refine Dense.inter_of_isOpen_left ?_ (ih fun v hv => hU v (mem_insert_of_mem hv))
        (Submodule.closed_of_finiteDimensional u).isOpen_compl
      refine interior_eq_empty_iff_dense_compl.1 (Set.not_nonempty_iff_eq_empty.1 fun h => ?_)
      exact hU u (mem_insert_self u U) (u.eq_top_of_nonempty_interior' h)
  obtain ⟨a, ha, hau⟩ := hdense.exists_mem_open
    (isOpen_set_pi Set.finite_univ fun i _ => isOpen_Ioi (a := (0 : ℝ)))
    ⟨fun _ => 1, fun i _ => Set.mem_Ioi.2 one_pos⟩
  have hpos : ∀ i, 0 < a i := fun i => hau i (Set.mem_univ i)
  have hsum : 0 < ∑ i, a i := sum_pos (fun i _ => hpos i) univ_nonempty
  refine ⟨(∑ i, a i)⁻¹ • a, fun i => mul_pos (inv_pos.2 hsum) (hpos i), ?_, fun u hu h => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, inv_mul_cancel₀ hsum.ne']
  · exact Set.mem_iInter₂.1 ha u hu ((Submodule.smul_mem_iff u (inv_ne_zero hsum.ne')).1 h)

/-- One positive combination with sum one of two independent tuples gives two general points. -/
theorem exists_isGeneralPoint [NeZero k] {q r : Fin k → ℕ → ℝ} (hq : LinearIndependent ℝ q)
    (hr : LinearIndependent ℝ r) {P R : Set (ℕ → ℝ)} (hP : P.Finite) (hR : R.Finite) :
    ∃ a : Fin k → ℝ, (∀ i, 0 < a i) ∧ ∑ i, a i = 1 ∧
      IsGeneralPoint (∑ i, a i • q i) P k ∧ IsGeneralPoint (∑ i, a i • r i) R k := by
  classical
  let U (p : Fin k → ℕ → ℝ) (S : Finset (ℕ → ℝ)) : Finset (Submodule ℝ (Fin k → ℝ)) :=
    (S.powerset.filter fun T => T.card < k).image fun T : Finset (ℕ → ℝ) =>
      (Submodule.span ℝ (T : Set (ℕ → ℝ))).comap (Fintype.linearCombination ℝ p)
  have hU : ∀ p, LinearIndependent ℝ p → ∀ S, ∀ u ∈ U p S, u ≠ ⊤ := fun p hp S u hu htop => by
    obtain ⟨T, hT, rfl⟩ := mem_image.1 hu
    have hsub : Set.range p ⊆ Submodule.span ℝ (T : Set (ℕ → ℝ)) := by
      rintro _ ⟨i, rfl⟩
      have h := htop ▸ (Submodule.mem_top : Pi.single i (1 : ℝ) ∈ _)
      simpa [Submodule.mem_comap, Fintype.linearCombination_apply_single] using h
    have h1 := Submodule.finrank_mono (Submodule.span_le.2 hsub)
    rw [finrank_span_eq_card hp, Fintype.card_fin] at h1
    exact absurd (h1.trans (finrank_span_finset_le_card T)) (not_le.2 (mem_filter.1 hT).2)
  obtain ⟨a, ha, hsum, hau⟩ := exists_pos_forall_notMem (U q hP.toFinset ∪ U r hR.toFinset)
    fun u hu => (mem_union.1 hu).elim (hU q hq _ u) (hU r hr _ u)
  refine ⟨a, ha, hsum, fun T hT hc h => ?_, fun T hT hc h => ?_⟩
  · refine hau _ (mem_union_left _ (mem_image.2 ⟨T, mem_filter.2 ⟨mem_powerset.2 fun x hx =>
      hP.mem_toFinset.2 (hT hx), hc⟩, rfl⟩)) ?_
    simpa [Submodule.mem_comap, Fintype.linearCombination_apply] using h
  · refine hau _ (mem_union_right _ (mem_image.2 ⟨T, mem_filter.2 ⟨mem_powerset.2 fun x hx =>
      hR.mem_toFinset.2 (hT hx), hc⟩, rfl⟩)) ?_
    simpa [Submodule.mem_comap, Fintype.linearCombination_apply] using h

/-- A tuple that covers a general point is non-degenerate. -/
theorem frameDet_ne_zero_of_isGeneralPoint {t : Finset ℕ} (ht : t.card = k) {y : ℕ → ℝ}
    {P : Set (ℕ → ℝ)} (hgen : IsGeneralPoint y P k) {p : Fin k → ℕ → ℝ} (hp : ∀ i, p i ∈ P)
    (hpt : ∀ i, ∀ v ∉ t, p i v = 0) {a : Fin k → ℝ} (ha : ∑ i, a i • p i = y) :
    frameDet t ht p ≠ 0 := by
  classical
  refine frameDet_ne_zero ht hpt (linearIndependent_iff_notMem_span.2 fun i hi => ?_)
  refine hgen ((univ.erase i).image p) ?_ ?_ ?_
  · intro x hx
    obtain ⟨j, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    exact hp j
  · have h1 := card_image_le (s := univ.erase i) (f := p)
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at h1
    have := i.pos
    omega
  · have hset : p '' (Set.univ \ {i}) = ↑((univ.erase i).image p) := by
      rw [coe_image, coe_erase, coe_univ]
    rw [hset] at hi
    rw [← ha]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    rcases eq_or_ne j i with rfl | hj
    · exact hi
    · exact Submodule.subset_span (mem_coe.2 (mem_image_of_mem p
        (mem_erase.2 ⟨hj, mem_univ j⟩)))

end DefectTQFT.StratifiedComplex
