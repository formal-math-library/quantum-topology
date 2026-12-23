/-
BV pushforwards of series with a nondegenerate quadratic exponent.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.Average
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.FrameAverage
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.FrameLines

/-!
# Existence of BV pushforwards

A series with a quadratic exponent over `ħ` has a pushforward over every Lagrangian subspace on
which the exponent is nondegenerate.

## Main results

* `FieldTheoryResults.BVBFV.HasExponent.exists_isFrameAverage`: averages along frames.
* `FieldTheoryResults.BVBFV.HasExponent.exists_isSeriesPushforward`: pushforwards.
-/

open scoped Manifold ContDiff
open BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ']
  {deg : ρ → ℕ} {deg' : ρ' → ℕ} {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ}
  {L : Submodule ℝ (Bool × ι × ρ → ℝ)} {m : ℕ} {de : Fin m → ℤ}
  {e f : Fin m → Bool × ι × ρ → ℝ} {q : Matrix (Fin m) (Fin m) ℝ}
  {A F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}

omit [Fintype ρ'] in
/-- **Averages exist** along frames on whose lines the exponent is nondegenerate. -/
theorem HasExponent.exists_isFrameAverage (hA : HasExponent IsResidual A F)
    (h0 : PowerSeries.coeff 0 (F []) ≠ 0) (hL : IsLagrangianFrame n deg M L de e f)
    (hq : ∀ r s, BVBFV.comap (fibreMap n aPart deg deg' de e M) A
      [unitLine de _ r, unitLine de _ s] = actionCoeff (q r s)) (hdet : q.det ≠ 0) :
    ∃ Ψ : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing,
      IsFrameAverage M L F Ψ de e f q := by
  have h := hA.restrict (M := M) (e := e) (de := de) (deg' := deg')
  have hq' : ∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r ∧ (de r + de s ≠ 0 → q r s = 0) := by
    refine fun r s => ⟨actionCoeff_injective ?_, fun hrs => actionCoeff_injective ?_⟩
    · rw [koszulSign_smul_actionCoeff, ← hq, ← hq]
      exact h.mem.2.2 [] [] (unitLine de _ r) (unitLine de _ s)
    · rw [← hq, map_zero]
      exact h.hasDegree _ (by
        rw [GradedSpace.listDegree, List.map_cons, List.map_singleton, List.sum_pair]
        exact hrs)
  have hF := (mul_exp_frameFactor (deg' := deg') (F := F) (M := M) (e := e)
    fun r s => (hq' r s).2).symm
  have h2 : ∀ r s, PowerSeries.coeff 0
      (frameFactor deg' de F M e q [unitLine de _ r, unitLine de _ s]) = 0 := fun r s => by
    obtain ⟨R, -, -, hR, hg⟩ := h.exists_factor hq' hF
    have h3 : (BVBFV.comap (fibreMap n aPart deg deg' de e M) A -
        seriesQuadratic de q (compositeSpace n N ι ρ' aPart deg'))
          [unitLine de _ r, unitLine de _ s] = 0 := by
      rw [Pi.sub_apply, hq, actionCoeff_apply, sub_eq_zero]
      simp [seriesQuadratic]
    rw [hg, mul_exp_pair fun a => ?_, h3, zero_mul, zero_add]
    · exact hR _ (by simp) (by simpa using ⟨trivial, trivial⟩)
    · rw [Pi.sub_apply, h.eq_zero [a] (by simp), seriesQuadratic_eq_zero de _ _ [a] (by simp),
        sub_zero]
  obtain ⟨Ψ, hΨ⟩ := (h.hasShortLists_lines (fun _ => isMarked_of_isLine) (by rwa [comap_nil]) hq' h2
    hF).exists_isSeriesExpectation (q := q)
  exact ⟨Ψ, hL, hq', hdet, h2, hΨ⟩

/-- **Pushforwards exist** over Lagrangian subspaces on which the exponent is nondegenerate. -/
theorem HasExponent.exists_isSeriesPushforward (hA : HasExponent IsResidual A F)
    (hF : F ∈ formalFunctions _ StateRing) (h0 : PowerSeries.coeff 0 (F []) ≠ 0)
    (hM : IsSymplecticEmbedding n deg deg' M) (hL : IsLagrangianFrame n deg M L de e f)
    (hq : ∀ r s, BVBFV.comap (fibreMap n aPart deg deg' de e M) A
      [unitLine de _ r, unitLine de _ s] = actionCoeff (q r s)) (hdet : q.det ≠ 0)
    (heven : Even (Fintype.card {r // Even (de r)})) :
    ∃ Φ, IsSeriesPushforward n aPart deg deg' M L F Φ := by
  obtain ⟨Ψ, hΨ⟩ := hA.exists_isFrameAverage h0 hL hq hdet
  obtain ⟨σ, hσ⟩ := GluedState.exists_matching_frame hM.linearIndependent hM.1 hL.2.1 hL.2.2.1
    hL.2.2.2.1 hL.2.2.2.2
  exact ⟨_, isSeriesPushforward_iff.2 ⟨hF, hM, Ψ, _, _, (isFibreIntegral_iff_average hF).2
    ⟨m, de, e, f, σ, q, hΨ, fun x => by rw [hσ], heven, rfl⟩, rfl⟩⟩

end FieldTheoryResults.BVBFV
