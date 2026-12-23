/-
Gaussian averages on the variables of two pieces of a glued manifold.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Closed
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamPairing.OuterVariables

/-!
# Gaussian averages on the variables of two pieces

A functional is the Gaussian average of another one if at each order the truncated averages agree
with it in the end.  On a glued manifold the variables of the two pieces are enough.

## Main results

* `BVBFV.isSeriesExpectation_iff_eventually`: averages as limits of truncated ones.
* `BVBFV.isSeriesExpectation_of_outer`: **the variables of the pieces are enough.**

This file contains lemmas and auxiliary definitions only.
-/

open Filter Set
open scoped Manifold ContDiff
open QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section Algebra

variable {m : ℕ} {de : Fin m → ℤ} {q : Matrix (Fin m) (Fin m) ℝ} {W : GradedSpace.{0}}
  {g : List (W.prod (lineSpace de)).Point → StateRing} {Ψ : List W.Point → StateRing}

/-- **Gaussian averages as limits**: at each order the contractions end, and the truncated averages
agree in the end. -/
theorem isSeriesExpectation_iff_eventually : IsSeriesExpectation de q W g Ψ ↔ ∀ l K,
    ∀ᶠ N in atTop, PowerSeries.coeff K ((seriesContraction de q W)^[N] g
        (l.map (parameter de W))) = 0 ∧
      PowerSeries.coeff K (Ψ l) = PowerSeries.coeff K (truncatedExpectation de q W N g l) := by
  refine ⟨fun h l K => (eventually_atTop.2 ?_).and (eventually_coeff_truncatedExpectation h l K),
    fun h l K => ?_⟩
  · obtain ⟨B, hB⟩ := (h l K).1.bddAbove
    exact ⟨B + 1, fun N hN => by_contra fun h' => absurd (hB h') (by omega)⟩
  · obtain ⟨B, hB⟩ := eventually_atTop.1 (h l K)
    have h0 : ∀ j, PowerSeries.coeff K ((seriesContraction de q W)^[j] g
        (l.map (parameter de W))) ≠ 0 → j ∈ Finset.range B := fun j hj =>
      Finset.mem_range.2 (by_contra fun h' => hj (hB j (not_lt.1 h')).1)
    refine ⟨(Finset.range B).finite_toSet.subset h0, ?_⟩
    rw [(hB B le_rfl).2, finsum_eq_finsetSum_of_support_subset _ (s := Finset.range B)
      fun j hj => h0 j (right_ne_zero_of_mul hj), truncatedExpectation, map_sum]
    exact Finset.sum_congr rfl fun j _ => PowerSeries.coeff_C_mul _ _ _

/-- Iterated contractions keep formal functionals. -/
theorem iterate_seriesContraction_mem (hg : g ∈ formalFunctions _ StateRing) (j : ℕ) :
    (seriesContraction de q W)^[j] g ∈ formalFunctions _ StateRing := by
  induction j with
  | zero => exact hg
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact seriesContraction_mem ih

/-- A formal functional on parameters is formal. -/
theorem restrict_parameter_mem (hg : g ∈ formalFunctions _ StateRing) :
    (fun l : List W.Point => g (l.map (parameter de W))) ∈ formalFunctions W StateRing := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩ <;>
    simp only [List.map_append, List.map_cons]
  exacts [hg.1 (pre.map (parameter de W)) (post.map (parameter de W)) (Sum.inl i) v v',
    hg.2.1 (pre.map (parameter de W)) (post.map (parameter de W)) (Sum.inl i) c v,
    hg.2.2 (pre.map (parameter de W)) (post.map (parameter de W)) (parameter de W x)
      (parameter de W y)]

end Algebra

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M} {ι ρ₁ ρ₂ : Type}
  {deg₁ : ρ₁ → ℕ} {deg₂ : ρ₂ → ℕ} {m : ℕ} {de : Fin m → ℤ} {q : Matrix (Fin m) (Fin m) ℝ}

/-- **A Gaussian average on a glued manifold** is one if it is on variables of the first piece
followed by variables of the second. -/
theorem isSeriesExpectation_of_outer
    {g : List ((compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).prod
      (lineSpace de)).Point → StateRing}
    {Ψ : List (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point → StateRing}
    (hg : g ∈ formalFunctions _ StateRing) (hΨ : Ψ ∈ formalFunctions _ StateRing)
    (h : ∀ (a : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point)
      (c : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point),
      (∀ x ∈ a, IsOffSeam G.seam₁ x) → (∀ x ∈ c, IsOffSeam G.seam₂ x) → ∀ K,
        ∀ᶠ N in atTop, PowerSeries.coeff K ((seriesContraction de q _)^[N] g
            ((a.map (leftOuter G) ++ c.map (rightOuter G)).map (parameter de _))) = 0 ∧
          PowerSeries.coeff K (Ψ (a.map (leftOuter G) ++ c.map (rightOuter G))) =
            PowerSeries.coeff K (truncatedExpectation de q _ N g
              (a.map (leftOuter G) ++ c.map (rightOuter G)))) :
    IsSeriesExpectation de q _ g Ψ := by
  have hj : ∀ N, (fun l => (seriesContraction de q _)^[N] g (l.map (parameter de _))) ∈
      formalFunctions (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)) StateRing :=
    fun N => restrict_parameter_mem (iterate_seriesContraction_mem hg N)
  have hN := fun N => truncatedExpectation_mem (q := q) hg N
  refine isSeriesExpectation_iff_eventually.2 fun l => ?_
  refine induction_on_outer (G := G) (p := fun l => ∀ K, ∀ᶠ N in atTop,
    PowerSeries.coeff K ((seriesContraction de q _)^[N] g (l.map (parameter de _))) = 0 ∧
      PowerSeries.coeff K (Ψ l) = PowerSeries.coeff K (truncatedExpectation de q _ N g l))
    (fun pre post x y h K => (h K).mono fun N h => ?_)
    (fun pre post i v v' h h' K => ((h K).and (h' K)).mono fun N h => ?_) h l
  · have hs : ∀ f ∈ formalFunctions (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart
        (Sum.elim deg₂ deg₁)) StateRing, PowerSeries.coeff K (f (pre ++ y :: x :: post)) =
          (((_ * _ : ℤ).negOnePow : ℤˣ) : ℤ) • PowerSeries.coeff K (f (pre ++ x :: y :: post)) :=
      fun f hf => by rw [hf.2.2, koszulSign, ← zsmul_eq_mul, map_zsmul]
    exact ⟨(hs _ (hj N)).trans ((congrArg _ h.1).trans (smul_zero _)),
      (hs _ hΨ).trans ((congrArg _ h.2).trans (hs _ (hN N)).symm)⟩
  · have hs : ∀ f ∈ formalFunctions (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart
        (Sum.elim deg₂ deg₁)) StateRing, PowerSeries.coeff K (f (pre ++ ⟨i, v + v'⟩ :: post)) =
          PowerSeries.coeff K (f (pre ++ ⟨i, v⟩ :: post)) +
            PowerSeries.coeff K (f (pre ++ ⟨i, v'⟩ :: post)) :=
      fun f hf => by rw [hf.1, map_add]
    exact ⟨(hs _ (hj N)).trans ((congrArg₂ _ h.1.1 h.2.1).trans (add_zero _)),
      (hs _ hΨ).trans ((congrArg₂ _ h.1.2 h.2.2).trans (hs _ (hN N)).symm)⟩

end BVBFV
