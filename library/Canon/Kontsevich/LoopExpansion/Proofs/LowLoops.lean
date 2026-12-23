/-
The loop parts of degree zero and one of the logarithm of the framed integral of a knot.
-/
import Canon.Kontsevich.LoopExpansion.Proofs.OneLoop
import Canon.Lemmas.LinkPoly.SymmetrizedAlexanderKnot
import Canon.Lemmas.PowerSeries.LogOf
import Canon.Lemmas.SkeinStructure.Interface.OpenIntegral

/-!
# The loop parts of degree at most one

For a knot with framing zero, the part without loops of `log χ⁻¹ I^fr(K)` vanishes, and the part
with one loop is a series of wheels with rational coefficients and without constant term. The
series is only shown to exist; the one built in the proof comes from the Alexander polynomial.

## Main results

* `SkeinStructure.LoopExpansion.openIntegral_lowLoops`: the constant term, the splitting by loops,
  the vanishing of the trees and the rational series of wheels.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Kontsevich Jacobi
open scoped Manifold

/-- The final framed integral of a knot with framing zero has no term of degree one. -/
theorem finalFramedIntegral_zero_apply_one
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    (finalFramedIntegral K 0 1 : ChordDiagram.Space ℂ 1) = 0 := by
  rw [finalFramedIntegral_apply_one]
  simp

/-- **The loop parts of degree at most one of `log χ⁻¹ I^fr(K)`.** The constant term is `1`, the
logarithm is the sum of its loop parts, the part without loops vanishes, and the part with one
loop is a series of wheels with rational coefficients and without constant term. -/
theorem openIntegral_lowLoops
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.IsMorse) :
    GradedCompletion.component _ 0 (openIntegral K) = 1 ∧
      (∀ d, GradedCompletion.component _ d (GradedCompletion.log (openIntegral K)) =
        ∑ n ∈ Finset.range (d + 1),
          GradedCompletion.component _ d
            (loopPart ℂ n (GradedCompletion.log (openIntegral K)))) ∧
      loopPart ℂ 0 (GradedCompletion.log (openIntegral K)) = 0 ∧
      ∃ g : PowerSeries ℚ, PowerSeries.constantCoeff g = 0 ∧ ∀ d,
        GradedCompletion.component _ d (loopPart ℂ 1 (GradedCompletion.log (openIntegral K))) =
          ((PowerSeries.coeff d g : ℚ) : ℂ) • wheel ℂ d := by
  obtain ⟨h0, hsum, hzero, c, hc0, hc, -, hw⟩ :=
    Kontsevich.LoopExpansion.oneLoop_symmetrizationInverse (finalFramedIntegral_apply_zero K 0)
      (isComulSquare_finalFramedIntegral hK 0) (finalFramedIntegral_zero_apply_one K)
  obtain ⟨A, hA, -⟩ :=
    Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement K.toSphere
  rw [Kontsevich.LoopExpansion.mk_conwayWeight_eq_alexander hK hA] at hc
  set f : PowerSeries ℚ :=
    MelvinMorton.hDivExpHalfSub * LaurentPolynomial.expExpansion 1 A with hf_def
  have hf : PowerSeries.constantCoeff f = 1 := by
    rw [hf_def, map_mul, MelvinMorton.constantCoeff_hDivExpHalfSub,
      LaurentPolynomial.constantCoeff_expExpansion_eq_eval₂, hA.2.2, Int.cast_one, one_mul]
  have hlog := PowerSeries.constantCoeff_logOf hf
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' hlog
  have hc' : c = PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.logOf f) := by
    refine Kontsevich.LoopExpansion.eq_of_exp_subst_eq hc0 ?_ (hc.trans ?_)
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hlog, map_zero]
    · rw [← PowerSeries.map_exp (algebraMap ℚ ℂ)]
      exact ((congrArg (PowerSeries.map (algebraMap ℚ ℂ))
        (PowerSeries.exp_subst_logOf hf)).symm.trans (PowerSeries.map_subst hs (PowerSeries.exp ℚ)))
  rw [SkeinStructure.openIntegral_eq K hK]
  refine ⟨h0, hsum, hzero, PowerSeries.C (-(1 / 2)) * PowerSeries.logOf f, ?_, fun d => ?_⟩
  · rw [map_mul, hlog, mul_zero]
  · refine (hw d).trans ?_
    rw [hc', PowerSeries.coeff_map, PowerSeries.coeff_C_mul]
    push_cast
    simp

end SkeinStructure.LoopExpansion
