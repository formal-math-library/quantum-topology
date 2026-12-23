/-
Rationality from the loop parts with rational coefficients.
-/
import Canon.Kontsevich.LoopExpansion.Proofs.LinkingMatrix
import Canon.Kontsevich.LoopExpansion.Proofs.LowLoops
import Canon.Lemmas.SkeinStructure.LoopExpansion.Closed.Propagator
import Canon.Lemmas.SkeinStructure.LoopExpansion.LogLoops
import Canon.Lemmas.SkeinStructure.LoopExpansion.Rational.OpenIntegral

/-!
# Rationality from the loop parts over the rational numbers

The loop parts of the logarithm of the open integral are those of the integral itself, and these
come from a series of open diagrams with rational coefficients.  When that series has, at one
loop, the wheels of the unknot and the closed chains of a linking matrix and, at `n` loops, marked
graphs over the determinant of that matrix, the `n`-loop part is rational over the Alexander
polynomial.

## Main results

* `SkeinStructure.LoopExpansion.component_loopPart_log_openIntegral`: the logarithm may be left
  out.
* `SkeinStructure.LoopExpansion.exists_rational_of_rationalLoops`: rationality.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Kontsevich Jacobi Matrix
open scoped Manifold

/-- The loop parts of the logarithm of the open integral are those of the open integral. -/
theorem component_loopPart_log_openIntegral
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse)
    (n d : ℕ) :
    GradedCompletion.component _ d (loopPart ℂ n (GradedCompletion.log (openIntegral K))) =
      loopComponent ℂ n (GradedCompletion.component _ d (openIntegral K)) := by
  have h0 := (openIntegral_lowLoops K hK).1
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [loopPart, GradedCompletion.component_mapL, GradedCompletion.component_zero_log, map_zero,
      h0, OpenSpace.one_def, loopComponent_of, if_neg]
    rintro ⟨⟨⟨v | l⟩, -⟩, -⟩
    · exact v.elim
    · exact l.elim
  · exact component_loopPart_log n h0 hd

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Rationality from the rational loop parts.** -/
theorem exists_rational_of_rationalLoops
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse)
    {Δ : LaurentPolynomial ℤ}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.toSphere.complement Δ)
    {g : ℕ → OpenSpace ℚ}
    (hg : ∀ d, GradedCompletion.component _ d (openIntegral K) =
      baseChange (algebraMap ℚ ℂ) _ (g d))
    {W : Matrix ι ι (LaurentPolynomial ℚ)} (hW : ∀ i j, LaurentPolynomial.invert (W i j) = W j i)
    {A : Matrix ι ι ℚ}
    (hA : A * W.map (LaurentPolynomial.eval₂ (RingHom.id ℚ) 1) = -1)
    {D : Matrix ι ι (PowerSeries ℚ)}
    (hD : ∀ i j, D i j = expHom (W i j) -
      PowerSeries.C (LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 (W i j)))
    (hone : ∀ d, 0 < d → loopComponent ℚ 1 (g d) =
      (modifiedBernoulli d + 1 / 2 * ∑ j ∈ Finset.range d, ((j + 1 : ℕ) : ℚ)⁻¹ *
        PowerSeries.coeff d ((A.map PowerSeries.C * D) ^ (j + 1)).trace) • wheel ℚ d)
    {n : ℕ} {P : Submodule ℚ (PowerSeries ℚ)}
    (hP : ∀ s ∈ P, ∃ p, s * expHom W.det = expHom p)
    (hn : (fun d => loopComponent ℚ n (g d)) ∈ loopGraphSpan n P) :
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
  have hparts : ∀ l d, GradedCompletion.component _ d
      (loopPart ℂ l (GradedCompletion.log (openIntegral K))) =
        baseChange (algebraMap ℚ ℂ) _ (loopComponent ℚ l (g d)) := fun l d => by
    rw [component_loopPart_log_openIntegral hK, hg, baseChange_loopComponent]
  set φ := (algebraMap ℚ ℂ)
  set A' : Matrix ι ι ℂ := A.map φ
  set D' : Matrix ι ι (PowerSeries ℂ) := D.map (PowerSeries.map φ)
  refine exists_rational_of_linkingMatrix hK hΔ hW (A := A') (D := D') ?_ (fun i j => ?_)
    (fun d => ?_) ?_
  · have h := congrArg (fun M : Matrix ι ι ℚ => M.map φ) hA
    rw [Matrix.map_mul, Matrix.map_map] at h
    refine h.trans ?_
    rw [← RingHom.mapMatrix_apply, map_neg, map_one]
  · simp only [D', Matrix.map_apply, hD, map_sub, PowerSeries.map_C]
    rw [map_rational_laurentExp]
    rfl
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [component_loopPart_log_openIntegral hK, (openIntegral_lowLoops K hK).1,
        OpenSpace.one_def, loopComponent_of, if_neg, Finset.range_zero, Finset.sum_empty,
        mul_zero, add_zero, modifiedBernoulli_zero, Rat.cast_zero, zero_smul]
      rintro ⟨⟨⟨v | l⟩, -⟩, -⟩
      · exact v.elim
      · exact l.elim
    · rw [hparts, hone d hd, map_smulₛₗ, wheel, baseChange_of]
      refine congrArg (· • wheel ℂ d) ?_
      have htr : ∀ j : ℕ, ((A'.map PowerSeries.C * D') ^ j).trace =
          PowerSeries.map φ ((A.map PowerSeries.C * D) ^ j).trace := fun j => by
        have e : A'.map PowerSeries.C * D' =
            (PowerSeries.map φ).mapMatrix (A.map PowerSeries.C * D) := by
          rw [map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_map]
          congr 1
          ext a b : 2
          simp
        rw [e, ← map_pow]
        simp [Matrix.trace, map_sum]
      simp only [htr, PowerSeries.coeff_map, map_add, map_mul, map_sum, map_inv₀,
        map_natCast, map_one, map_ofNat, Nat.cast_add, Nat.cast_one, one_div]
      rfl
  · rw [show (fun d => GradedCompletion.component _ d
        (loopPart ℂ n (GradedCompletion.log (openIntegral K)))) =
      fun d => baseChange φ _ (loopComponent ℚ n (g d)) from funext (hparts n)]
    refine baseChange_mem_loopGraphSpan φ (fun s hs => ?_) hn
    rw [← map_rational_laurentExp W.det]
    exact map_mem_fractionMarks (hP s hs)

end SkeinStructure.LoopExpansion

end
