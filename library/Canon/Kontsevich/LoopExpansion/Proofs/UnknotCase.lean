/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Kontsevich.LoopExpansion.Proofs.RationalLoops
import Canon.Lemmas.Kontsevich.Wheels.Formula
import Canon.Lemmas.SkeinStructure.Interface.OpenIntegral
import Canon.Lemmas.SkeinStructure.LoopExpansion.Rational.Kernel

/-!
# The loop expansion of the unknot

A crossing change presentation of a knot without rings is the case of the unknot.  There the open
integral is the wheels element, which has rational coefficients, no part with two or more loops,
and the denominator one, the determinant of the empty matrix.

## Main results

* `SkeinStructure.LoopExpansion.component_openIntegral_of_unknot`: the open integral.
* `SkeinStructure.LoopExpansion.exists_rational_of_wheels`: rationality.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Kontsevich Jacobi
open scoped Manifold

variable {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- **The open integral of the unknot has rational coefficients**: it is the wheels element. -/
theorem component_openIntegral_of_unknot (hK : K.IsMorse) (hO : K.IsotopicB Knot.unknot) (d : ℕ) :
    GradedCompletion.component _ d (openIntegral K) =
      baseChange (algebraMap ℚ ℂ) _ (GradedCompletion.component _ d (wheelsElement ℚ)) := by
  rw [baseChange_component_wheelsElement, SkeinStructure.openIntegral_eq K hK,
    ofCompletedChordSpace_finalFramedIntegral_eq_wheels K hK hO]
  exact congrArg _ (LinearEquiv.symm_apply_apply
    (LinearEquiv.ofBijective (completedSymmetrization ℂ)
      (completedSymmetrization_bijective ℂ)) _)

/-- The wheels element has no part with two or more loops. -/
theorem loopComponent_wheelsElement_eq_zero {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    loopComponent ℚ n (GradedCompletion.component _ d (wheelsElement ℚ)) = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [component_zero_wheelsElement, OpenSpace.one_def, loopComponent_of, if_neg]
    rintro ⟨⟨⟨v | l⟩, -⟩, -⟩
    · exact v.elim
    · exact l.elim
  · rw [loopComponent_component_wheelsElement ℚ n hd, if_neg (by omega)]

/-- **Rationality where the open integral is that of the unknot.** For `n ≥ 2` the part with `n`
loops is the empty sum of marked graphs over the Alexander polynomial. -/
theorem exists_rational_of_wheels (hK : K.IsMorse)
    (hg : ∀ d, GradedCompletion.component _ d (openIntegral K) =
      baseChange (algebraMap ℚ ℂ) _ (GradedCompletion.component _ d (wheelsElement ℚ)))
    {Δ : LaurentPolynomial ℤ}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.toSphere.complement Δ)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ (r : ℕ) (M : Fin r → MarkedOpenDiagram ℂ),
      (∀ i, (M i).IsLoopGraph n) ∧
      (∀ i e, ∃ p : LaurentPolynomial ℚ,
        (M i).series e * LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℂ))
            (PowerSeries.isUnit_exp ℂ).unit Δ =
          LaurentPolynomial.eval₂ (algebraMap ℚ (PowerSeries ℂ))
            (PowerSeries.isUnit_exp ℂ).unit p) ∧
      ∀ d, GradedCompletion.component _ d
          (loopPart ℂ n (GradedCompletion.log (openIntegral K))) =
        ∑ i, ((M i).expand.1 d : OpenSpace ℂ) := by
  refine exists_rational_of_rationalLoops hK hΔ
    (g := fun d => GradedCompletion.component _ d (wheelsElement ℚ))
    hg (W := (0 : Matrix (Fin 0) (Fin 0) _))
    (fun i => i.elim0) (A := 0) (Subsingleton.elim _ _) (D := 0) (fun i => i.elim0)
    (fun d hd => ?_) (P := ⊥)
    (fun s hs => ⟨0, by rw [(Submodule.mem_bot ℚ).1 hs, zero_mul, map_zero]⟩) ?_
  · rw [loopComponent_component_wheelsElement ℚ 1 hd, if_pos rfl]
    simp [Matrix.trace]
  · rw [show (fun d => loopComponent ℚ n
        (GradedCompletion.component _ d (wheelsElement ℚ))) = 0
      from funext (loopComponent_wheelsElement_eq_zero hn)]
    exact zero_mem _

end SkeinStructure.LoopExpansion

end
