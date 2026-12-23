/-
The states of bounded order are the limits of regular functionals of bounded order.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.RegularFunctional.Closure
import Canon.FieldTheoryResults.BVBFV.BoundedOrder

/-!
# States of bounded order as limits of regular functionals

The order of a term is twice its power of `ħ` plus the number of its fields.  The states of bounded
order are the limits of those combinations of regular functionals whose orders have one lower bound.

## Main results

* `FieldTheoryResults.BVBFV.exists_mem_span_coeff_eq_ite`: the part of a formal sum up to a weight.
* `FieldTheoryResults.BVBFV.mem_boundedOrderStates_iff_forall_exists_mem_span`: the states of bounded order.
-/

open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

/-- The part of a formal sum up to a weight and a power of `ħ` is a combination of members of `S`
with Laurent series as coefficients. -/
theorem exists_mem_span_coeff_eq_ite {X : Type*} {S : Submodule ℂ (X → ℂ)} {wt : X → ℤ}
    (hwt : ∀ x, 0 ≤ wt x) (hS : ∀ w, ∀ H ∈ S, (fun x => if wt x = w then H x else 0) ∈ S)
    {F : X → LaurentSeries ℂ} (hF : ∀ w : ℤ, ∃ e₀ : ℤ, ∀ e : ℤ, ∃ H ∈ S, (e < e₀ → H = 0) ∧
      ∀ x, wt x = w → (F x).coeff e = H x) (w e : ℤ) :
    ∃ G ∈ Submodule.span (LaurentSeries ℂ)
        ((fun (H : X → ℂ) x => (HahnSeries.C (H x) : LaurentSeries ℂ)) '' S),
      ∀ x e', (G x).coeff e' = if wt x ≤ w ∧ e' ≤ e then (F x).coeff e' else 0 := by
  choose e₀ H hH h0 h1 using hF
  refine ⟨∑ v ∈ Finset.Icc 0 w, ∑ k ∈ Finset.Icc (e₀ v) e, (HahnSeries.single k (1 : ℂ)) •
    fun x => HahnSeries.C (if wt x = v then H v k x else 0), Submodule.sum_mem _ fun v _ =>
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨_, hS v _ (hH v k), rfl⟩), fun x e' => ?_⟩
  have h2 (k : ℤ) (c : ℂ) : (HahnSeries.single k (1 : ℂ) * HahnSeries.C c).coeff e' =
      if e' = k then c else 0 := by
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero, one_mul]
    split_ifs with h
    · rw [h, HahnSeries.coeff_single_same]
    · exact HahnSeries.coeff_single_of_ne h
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, HahnSeries.coeff_sum, h2,
    Finset.sum_ite_eq]
  by_cases hx : wt x ≤ w
  · rw [Finset.sum_eq_single_of_mem (wt x) (Finset.mem_Icc.2 ⟨hwt x, hx⟩) fun v _ hv => by
      simp [hv.symm], h1 _ _ x rfl]
    simp only [Finset.mem_Icc, if_true, hx, true_and]
    by_cases he : e' ≤ e
    · by_cases h3 : e₀ (wt x) ≤ e'
      · rw [if_pos ⟨h3, he⟩, if_pos he]
      · rw [if_neg fun h => h3 h.1, if_pos he, h0 _ _ (not_le.1 h3), Pi.zero_apply]
    · rw [if_neg fun h => he h.2, if_neg he]
  · rw [if_neg fun h => hx h.1]
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [if_neg fun h : wt x = v => hx (h.trans_le (Finset.mem_Icc.1 hv).2), ite_self]

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ} [T2Space N] [CompactSpace N]
  {oN : Manifold.Orientation (𝓡 n) N}

/-- **The states of bounded order are the limits of regular functionals of bounded order**: there is
a number `c` such that, up to any weight of the fields and any power of `ħ`, the functional agrees
with a combination of regular functionals, with Laurent series in `ħ` as coefficients, all of whose
terms have order at least `c`. -/
theorem mem_boundedOrderStates_iff_forall_exists_mem_span [Finite ι] [Finite ρ]
    {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ} :
    F ∈ boundedOrderStates ι ρ aPart deg oN ↔
      ∃ c : ℤ, ∀ w e : ℤ, ∃ G ∈ Submodule.span (LaurentSeries ℂ)
          ((fun (H : List (compositeSpace n N ι ρ aPart deg).Point → ℂ) l =>
            (HahnSeries.C (H l) : LaurentSeries ℂ)) '' regularFunctionals ι ρ aPart deg oN),
        (∀ l e', 2 * e' + listWeight l < c → (G l).coeff e' = 0) ∧
          ∀ l, listWeight l ≤ w → ∀ e' ≤ e, (F l).coeff e' = (G l).coeff e' := by
  refine ⟨fun ⟨hF, c, hc⟩ => ⟨c, fun w e => ?_⟩, fun ⟨c, h⟩ => ⟨?_, c, fun l e he => ?_⟩⟩
  · have hwt : ∀ l : List (compositeSpace n N ι ρ aPart deg).Point, 0 ≤ listWeight l := fun l =>
      List.sum_nonneg fun a ha => by
        obtain ⟨⟨b | b, -⟩, -, rfl⟩ := List.mem_map.1 ha
        exacts [zero_le_one, Int.natCast_nonneg _]
    obtain ⟨G, hG, h⟩ := exists_mem_span_coeff_eq_ite hwt
      (fun w _ hH => indicator_mem_regularFunctionals w hH)
      (mem_stateSpace_iff_isFormalSum.1 hF) w e
    refine ⟨G, hG, fun l e' he => ?_, fun l hl e' he => ?_⟩
    · rw [h, hc l e' he, ite_self]
    · rw [h, if_pos ⟨hl, he⟩]
  · exact mem_stateSpace_iff_forall_exists_mem_span.2 fun w e =>
      let ⟨G, hG, _, hF⟩ := h w e
      ⟨G, hG, hF⟩
  · obtain ⟨G, -, hG, hF⟩ := h (listWeight l) e
    rw [hF l le_rfl e le_rfl, hG l e he]

end FieldTheoryResults.BVBFV

end
