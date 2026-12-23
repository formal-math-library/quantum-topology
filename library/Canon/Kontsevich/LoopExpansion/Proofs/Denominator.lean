/-
The denominator of the higher loop parts is the Alexander polynomial.
-/
import Canon.Kontsevich.LoopExpansion.Proofs.LowLoops
import Canon.Lemmas.RingTheory.PowerSeries.ExpExpansion
import Canon.Lemmas.SkeinStructure.Interface.OpenIntegral
import Canon.Lemmas.SkeinStructure.LoopExpansion.MarkedSpan

/-!
# The denominator of the higher loop parts

Whatever presentation computes the part with one loop of `log χ⁻¹ I^fr(K)` as wheels weighted by
the logarithm of `q (e ^ x) / q (1)`, up to the wheels of the unknot, has `q = q (1) A` for the
Alexander polynomial `A`, as the weights of the wheels determine the logarithm.  So marks with
the denominator `q (e ^ x)` are marks with the denominator `A (e ^ x)`, and rationality of the
higher loop parts follows from membership in the span of the graphs with such marks.

## Main results

* `SkeinStructure.LoopExpansion.exp_subst_wheelWeights`: the wheels determine `A`.
* `SkeinStructure.LoopExpansion.laurentExp_eq_of_wheelWeights`: the polynomial `q` is `q (1) A`.
* `SkeinStructure.LoopExpansion.fractionMarks_eq_of_wheelWeights`: the marks agree.
* `SkeinStructure.LoopExpansion.exists_rational_of_denominator`: rationality from the span.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Kontsevich Jacobi
open scoped Manifold

variable {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
  {A : LaurentPolynomial ℤ}

/-- The weights of the wheels of the part with one loop determine the Alexander polynomial. -/
theorem exp_subst_wheelWeights (hK : K.IsMorse)
    (hA : Alexander.IsNormalizedAlexanderPolynomial K.toSphere.complement A) {a : ℕ → ℂ}
    (ha0 : a 0 = 0) (ha : ∀ d, Odd d → a d = 0)
    (hw : ∀ d, GradedCompletion.component _ d
      (loopPart ℂ 1 (GradedCompletion.log (openIntegral K))) = a d • wheel ℂ d) :
    (PowerSeries.exp ℂ).subst (PowerSeries.mk fun d => -2 * a d) =
      PowerSeries.map (algebraMap ℚ ℂ)
        (MelvinMorton.hDivExpHalfSub * LaurentPolynomial.expExpansion 1 A) := by
  rw [← Kontsevich.LoopExpansion.mk_conwayWeight_eq_alexander hK hA]
  have h0 : (finalFramedIntegral K 0 0 : ChordDiagram.Space ℂ 1) = 1 :=
    finalFramedIntegral_apply_zero K 0
  have hG := isComulSquare_finalFramedIntegral hK 0
  rw [SkeinStructure.openIntegral_eq K hK] at hw
  set g := symmetrizationInverse (ofCompletedChordSpace ℂ (finalFramedIntegral K 0)) with hg
  have hg0 : GradedCompletion.component _ 0 g = 1 := component_zero_symmetrizationInverse h0
  have hX := component_log_symmetrizationInverse_mem_connectedSpan h0 hG
  have hX1 : GradedCompletion.component _ 1 (GradedCompletion.log g) = 0 := by
    rw [GradedCompletion.component_one_log]
    have hbij : Function.Bijective (symmetrizationAt ℂ () (fun _ => SiteKind.asterisk)
        (fun _ => SiteKind.circle) (Or.inr ⟨Or.inl rfl, rfl⟩)
        (fun t ht => absurd (Subsingleton.elim t ()) ht)) :=
      symmetrizationAt_bijective_of_circle ⟨Or.inl rfl, rfl⟩ _
        (fun t ht => absurd (Subsingleton.elim t ()) ht)
    apply hbij.1
    rw [symmetrizationAt_component_symmetrizationInverse, finalFramedIntegral_zero_apply_one,
      map_zero, map_zero]
  have hexp := mk_conwayWeight_completedSymmetrization_exp hX hX1 ha0 ha hw
  rw [GradedCompletion.exp_log hg0] at hexp
  refine hexp.symm.trans ?_
  unfold Kontsevich.LoopExpansion.conwayWeights
  congr 1
  funext d
  rw [completedSymmetrization, GradedCompletion.component_mapL,
    symmetrizationAt_component_symmetrizationInverse]

/-- If the weights of the wheels are those of the unknot times `q (e ^ x) / q (1)`, then
`q (e ^ x)` is `q (1)` times `A (e ^ x)`. -/
theorem laurentExp_eq_of_wheelWeights (hK : K.IsMorse)
    (hA : Alexander.IsNormalizedAlexanderPolynomial K.toSphere.complement A) {a : ℕ → ℂ}
    (ha0 : a 0 = 0) (ha : ∀ d, Odd d → a d = 0)
    (hw : ∀ d, GradedCompletion.component _ d
      (loopPart ℂ 1 (GradedCompletion.log (openIntegral K))) = a d • wheel ℂ d)
    {q : LaurentPolynomial ℚ}
    (hq : ((LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 q : ℚ) : ℂ) •
        (PowerSeries.exp ℂ).subst (PowerSeries.mk fun d => -2 * a d) =
      PowerSeries.map (algebraMap ℚ ℂ) MelvinMorton.hDivExpHalfSub * laurentExp q) :
    laurentExp q = ((LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 q : ℚ) : ℂ) •
      LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℂ))
        (PowerSeries.isUnit_exp ℂ).unit A := by
  rw [exp_subst_wheelWeights hK hA ha0 ha hw, map_mul,
    Kontsevich.LoopExpansion.map_expExpansion_one, ← mul_smul_comm] at hq
  refine (mul_left_cancel₀ (fun h => ?_) hq).symm
  have h1 := congrArg PowerSeries.constantCoeff h
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, MelvinMorton.constantCoeff_hDivExpHalfSub,
    map_one, map_zero] at h1
  exact one_ne_zero h1

/-- A rational multiple of the denominator gives the same marks. -/
theorem fractionMarks_smul {c : ℚ} (hc : c ≠ 0) (b : PowerSeries ℂ) :
    fractionMarks ((c : ℂ) • b) = fractionMarks b := by
  have key : ∀ (e : ℚ) (x : PowerSeries ℂ), fractionMarks x ≤ fractionMarks ((e : ℂ) • x) :=
    fun e x s hs => by
    obtain ⟨p, hp⟩ := mem_fractionMarks.1 hs
    refine mem_fractionMarks.2 ⟨LaurentPolynomial.C e * p, ?_⟩
    rw [mul_smul_comm, hp, map_mul, laurentExp, LaurentPolynomial.eval₂_C, ← Algebra.smul_def,
      Rat.cast_smul_eq_qsmul]
  refine le_antisymm ?_ (key c b)
  have h := key c⁻¹ ((c : ℂ) • b)
  rwa [smul_smul, ← Rat.cast_mul, inv_mul_cancel₀ hc, Rat.cast_one, one_smul] at h

/-- Marks with the denominator `q (e ^ x)` are marks with the denominator `A (e ^ x)`. -/
theorem fractionMarks_eq_of_wheelWeights (hK : K.IsMorse)
    (hA : Alexander.IsNormalizedAlexanderPolynomial K.toSphere.complement A) {a : ℕ → ℂ}
    (ha0 : a 0 = 0) (ha : ∀ d, Odd d → a d = 0)
    (hw : ∀ d, GradedCompletion.component _ d
      (loopPart ℂ 1 (GradedCompletion.log (openIntegral K))) = a d • wheel ℂ d)
    {q : LaurentPolynomial ℚ} (hq1 : LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 q ≠ 0)
    (hq : ((LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 q : ℚ) : ℂ) •
        (PowerSeries.exp ℂ).subst (PowerSeries.mk fun d => -2 * a d) =
      PowerSeries.map (algebraMap ℚ ℂ) MelvinMorton.hDivExpHalfSub * laurentExp q) :
    fractionMarks (laurentExp q) =
      fractionMarks (LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℂ))
        (PowerSeries.isUnit_exp ℂ).unit A) := by
  rw [laurentExp_eq_of_wheelWeights hK hA ha0 ha hw hq, fractionMarks_smul hq1]

/-- **Rationality with the denominator of a presentation.** If the part with `n` loops is in the
span of the graphs with marks `p (e ^ x) / q (e ^ x)`, where `q` is read off the part with one
loop, its marks can be taken with the denominator `A (e ^ x)`. -/
theorem exists_rational_of_denominator (hK : K.IsMorse)
    (hA : Alexander.IsNormalizedAlexanderPolynomial K.toSphere.complement A) {a : ℕ → ℂ}
    (ha0 : a 0 = 0) (ha : ∀ d, Odd d → a d = 0)
    (hw : ∀ d, GradedCompletion.component _ d
      (loopPart ℂ 1 (GradedCompletion.log (openIntegral K))) = a d • wheel ℂ d)
    {q : LaurentPolynomial ℚ} (hq1 : LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 q ≠ 0)
    (hq : ((LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 q : ℚ) : ℂ) •
        (PowerSeries.exp ℂ).subst (PowerSeries.mk fun d => -2 * a d) =
      PowerSeries.map (algebraMap ℚ ℂ) MelvinMorton.hDivExpHalfSub * laurentExp q)
    {n : ℕ} (hn : (fun d => GradedCompletion.component _ d
        (loopPart ℂ n (GradedCompletion.log (openIntegral K)))) ∈
      loopGraphSpan n (fractionMarks (laurentExp q))) :
    ∃ (r : ℕ) (M : Fin r → MarkedOpenDiagram ℂ),
      (∀ i, (M i).IsLoopGraph n) ∧
      (∀ i e, ∃ p : LaurentPolynomial ℚ,
        (M i).series e * LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℂ))
            (PowerSeries.isUnit_exp ℂ).unit A =
          LaurentPolynomial.eval₂ (algebraMap ℚ (PowerSeries ℂ))
            (PowerSeries.isUnit_exp ℂ).unit p) ∧
      ∀ d, GradedCompletion.component _ d
          (loopPart ℂ n (GradedCompletion.log (openIntegral K))) =
        ∑ i, ((M i).expand.1 d : OpenSpace ℂ) := by
  rw [fractionMarks_eq_of_wheelWeights hK hA ha0 ha hw hq1 hq] at hn
  obtain ⟨r, M, hM, hS, hval⟩ := exists_family_of_mem_loopGraphSpan hn
  exact ⟨r, M, hM, fun i e => mem_fractionMarks.1 (hS i e), hval⟩

end SkeinStructure.LoopExpansion
