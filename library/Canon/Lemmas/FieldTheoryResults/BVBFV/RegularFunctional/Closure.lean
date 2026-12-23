/-
The states of a BF-like theory are the limits of its regular functionals.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.RegularFunctional.States
import Canon.Lemmas.FieldTheoryResults.BVBFV.RegularFunctional.Weights

/-!
# States as limits of regular functionals

The space of states is the closure of the span of the regular functionals over the formal Laurent
series in `ħ`: up to any weight of the fields and any order in `ħ`, a state agrees with a member of
the span.

## Main results

* `FieldTheoryResults.BVBFV.isFormalSum_iff_forall_exists_mem_span`: formal sums.
* `FieldTheoryResults.BVBFV.mem_stateSpace_iff_forall_exists_mem_span`: the states.
-/

open scoped Manifold ContDiff
open _root_.BVBFV

noncomputable section

namespace FieldTheoryResults.BVBFV

section Span

variable {X : Type*} {S : Submodule ℂ (X → ℂ)}

/-- The coefficients of a combination of members of `S` with Laurent series as coefficients. -/
theorem exists_coeff_eq_of_mem_span {G : X → LaurentSeries ℂ}
    (hG : G ∈ Submodule.span (LaurentSeries ℂ)
      ((fun (H : X → ℂ) x => (HahnSeries.C (H x) : LaurentSeries ℂ)) '' S)) :
    ∃ e₀ : ℤ, ∀ e : ℤ, ∃ H ∈ S, (e < e₀ → H = 0) ∧ ∀ x, (G x).coeff e = H x := by
  obtain ⟨m, f, g, rfl⟩ := Submodule.mem_span_set'.1 hG
  choose H hH hg using fun i => (g i).2
  obtain ⟨e₀, he₀⟩ := (Set.finite_range fun i => (f i).order).bddBelow
  refine ⟨e₀, fun e => ⟨∑ i, (f i).coeff e • H i, S.sum_mem fun i _ => S.smul_mem _ (hH i),
    fun he => Finset.sum_eq_zero fun i _ => ?_, fun x => ?_⟩⟩
  · rw [HahnSeries.coeff_eq_zero_of_lt_order (he.trans_le (he₀ ⟨i, rfl⟩)), zero_smul]
  · simp [← hg, Finset.sum_apply]

/-- Up to a weight and an order a formal sum is such a combination. -/
theorem exists_mem_span_coeff_eq {wt : X → ℤ} (hwt : ∀ x, 0 ≤ wt x)
    (hS : ∀ w, ∀ H ∈ S, (fun x => if wt x = w then H x else 0) ∈ S) {F : X → LaurentSeries ℂ}
    (hF : ∀ w : ℤ, ∃ e₀ : ℤ, ∀ e : ℤ, ∃ H ∈ S, (e < e₀ → H = 0) ∧
      ∀ x, wt x = w → (F x).coeff e = H x) (w e : ℤ) :
    ∃ G ∈ Submodule.span (LaurentSeries ℂ)
        ((fun (H : X → ℂ) x => (HahnSeries.C (H x) : LaurentSeries ℂ)) '' S),
      ∀ x, wt x ≤ w → ∀ e' ≤ e, (F x).coeff e' = (G x).coeff e' := by
  choose e₀ H hH h0 h1 using hF
  refine ⟨∑ v ∈ Finset.Icc 0 w, ∑ k ∈ Finset.Icc (e₀ v) e, (HahnSeries.single k (1 : ℂ)) •
    fun x => HahnSeries.C (if wt x = v then H v k x else 0), Submodule.sum_mem _ fun v _ =>
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨_, hS v _ (hH v k), rfl⟩), fun x hx e' he' => ?_⟩
  have h2 (k : ℤ) (c : ℂ) : (HahnSeries.single k (1 : ℂ) * HahnSeries.C c).coeff e' =
      if e' = k then c else 0 := by
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero, one_mul]
    split_ifs with h
    · rw [h, HahnSeries.coeff_single_same]
    · exact HahnSeries.coeff_single_of_ne h
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, HahnSeries.coeff_sum, h2]
  rw [Finset.sum_eq_single_of_mem (wt x) (Finset.mem_Icc.2 ⟨hwt x, hx⟩) fun v _ hv => by
    simp [hv.symm], Finset.sum_ite_eq, if_pos rfl, h1 _ _ x rfl]
  split_ifs with h3
  · rfl
  · rw [h0 _ _ (not_le.1 fun h => h3 (Finset.mem_Icc.2 ⟨h, he'⟩)), Pi.zero_apply]

end Span

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

/-- **Formal sums** of members of a space of functionals that contains their parts of every weight
are the limits of their combinations with Laurent series in `ħ` as coefficients. -/
theorem isFormalSum_iff_forall_exists_mem_span
    {S : Submodule ℂ (List (compositeSpace n N ι ρ aPart deg).Point → ℂ)}
    (hS : ∀ w, ∀ H ∈ S, (fun l => if listWeight l = w then H l else 0) ∈ S)
    {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ} :
    IsFormalSum S F ↔ ∀ w e : ℤ, ∃ G ∈ Submodule.span (LaurentSeries ℂ)
        ((fun (H : List (compositeSpace n N ι ρ aPart deg).Point → ℂ) l =>
          (HahnSeries.C (H l) : LaurentSeries ℂ)) '' S),
      ∀ l, listWeight l ≤ w → ∀ e' ≤ e, (F l).coeff e' = (G l).coeff e' := by
  refine ⟨fun h w e => exists_mem_span_coeff_eq (fun l => List.sum_nonneg fun a ha => ?_) hS h w e,
    fun h w => ?_⟩
  · obtain ⟨⟨b | b, -⟩, -, rfl⟩ := List.mem_map.1 ha
    exacts [zero_le_one, Int.natCast_nonneg _]
  obtain ⟨G, hG, h1⟩ := h w 0
  obtain ⟨e₀, h2⟩ := exists_coeff_eq_of_mem_span hG
  refine ⟨min e₀ 0, fun e => ?_⟩
  by_cases he : e < min e₀ 0
  · refine ⟨0, S.zero_mem, fun _ => rfl, fun l hl => ?_⟩
    obtain ⟨H, -, h3, h4⟩ := h2 e
    rw [h1 l hl.le e (he.le.trans (min_le_right _ _)), h4, h3 (he.trans_le (min_le_left _ _))]
  · obtain ⟨G', hG', h5⟩ := h w e
    obtain ⟨e₁, h6⟩ := exists_coeff_eq_of_mem_span hG'
    obtain ⟨H, hH, -, h7⟩ := h6 e
    exact ⟨H, hH, fun h => absurd h he, fun l hl => (h5 l hl.le e le_rfl).trans (h7 l)⟩

variable [T2Space N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 n) N}

/-- **The states are the closure of the span of the regular functionals** over the formal Laurent
series in `ħ`: a functional is a state exactly when it agrees with a member of this span up to any
weight of the fields and any order in `ħ`. -/
theorem mem_stateSpace_iff_forall_exists_mem_span [Finite ι] [Finite ρ]
    {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ} :
    F ∈ stateSpace ι aPart ρ deg oN ↔ ∀ w e : ℤ, ∃ G ∈ Submodule.span (LaurentSeries ℂ)
        ((fun (H : List (compositeSpace n N ι ρ aPart deg).Point → ℂ) l =>
          (HahnSeries.C (H l) : LaurentSeries ℂ)) '' regularFunctionals ι ρ aPart deg oN),
      ∀ l, listWeight l ≤ w → ∀ e' ≤ e, (F l).coeff e' = (G l).coeff e' :=
  mem_stateSpace_iff_isFormalSum.trans
    (isFormalSum_iff_forall_exists_mem_span fun w _ hH => indicator_mem_regularFunctionals w hH)

end FieldTheoryResults.BVBFV

end
