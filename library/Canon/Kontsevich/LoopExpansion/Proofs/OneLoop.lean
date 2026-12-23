/-
The part with one loop of the logarithm of the integral of a knot.
-/
import Canon.Lemmas.ColoredJones.SphereKnot
import Canon.Lemmas.Jacobi.OneLoop.GroupLike
import Canon.Lemmas.Kontsevich.ConwayWeights

/-!
# The part with one loop of the logarithm of the integral of a knot

For a group-like series of chord diagrams that begins with `1` and has no term of degree one, the
logarithm of its preimage under the symmetrization is a series of connected diagrams, and its
part with one loop is `-1/2` of the wheels weighted by the logarithm of the series of the
Alexander–Conway weights.  For the integral of a knot the latter is `h / (e^{h/2} - e^{-h/2})`
times the Alexander polynomial at `e^h`, for the normalised integral the polynomial alone.

## Main results

* `Kontsevich.LoopExpansion.oneLoop_symmetrizationInverse`: the part with one loop.
* `Kontsevich.LoopExpansion.mk_conwayWeight_eq_alexander`,
  `Kontsevich.LoopExpansion.mk_conwayWeight_normalized_eq_alexander`: the weights of the two
  normalisations.
-/

noncomputable section

open ChordDiagram Jacobi LaurentPolynomial
open scoped Manifold

namespace Kontsevich.LoopExpansion

/-- The exponential of power series without constant term is injective. -/
theorem eq_of_exp_subst_eq {c c' : PowerSeries ℂ} (hc : PowerSeries.constantCoeff c = 0)
    (hc' : PowerSeries.constantCoeff c' = 0)
    (h : (PowerSeries.exp ℂ).subst c = (PowerSeries.exp ℂ).subst c') : c = c' := by
  have e := congrArg (PowerSeries.derivative ℂ) h
  rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hc),
    PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hc'),
    PowerSeries.derivative_exp, h] at e
  refine PowerSeries.derivative.ext (mul_left_cancel₀ (fun h0 => ?_) e) (hc.trans hc'.symm)
  have h1 := congrArg PowerSeries.constantCoeff h0
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, map_zero,
    PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hc'),
    finsum_eq_single _ 0 fun n hn => ?_] at h1
  · simp at h1
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hc', zero_pow hn, smul_zero]

/-- Evaluation at the exponential is the expansion at `T = e ^ h`. -/
theorem map_expExpansion_one (A : LaurentPolynomial ℤ) :
    PowerSeries.map (algebraMap ℚ ℂ) (expExpansion 1 A) =
      LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℂ))
        (PowerSeries.isUnit_exp ℂ).unit A := by
  have hu : Units.map (PowerSeries.map (algebraMap ℚ ℂ)).toMonoidHom (PowerSeries.expUnitB 1) =
      (PowerSeries.isUnit_exp ℂ).unit := by
    refine Units.ext ?_
    change PowerSeries.map _ (PowerSeries.rescale 1 _) = PowerSeries.exp ℂ
    rw [PowerSeries.rescale_one, RingHom.id_apply, PowerSeries.map_exp]
  induction A using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n a =>
    simp only [map_mul, LaurentPolynomial.expExpansion, LaurentPolynomial.eval₂_T,
      eq_intCast, map_intCast, ← hu, ← map_zpow, Units.coe_map]
    rfl

/-- **The weights of the integral of a knot.** -/
theorem mk_conwayWeight_eq_alexander {K : (Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace
    ℝ (Fin 3)) 1)} (hK : K.IsMorse) {A : LaurentPolynomial ℤ}
    (hA : Alexander.IsNormalizedAlexanderPolynomial K.toSphere.complement A) :
    conwayWeights (finalFramedIntegral K 0) = PowerSeries.map (algebraMap ℚ ℂ)
      (MelvinMorton.hDivExpHalfSub * expExpansion 1 A) := by
  obtain ⟨m, w, hw⟩ := ColoredJones.exists_isClosure_mk K
  have : NeZero m := ⟨Nat.one_le_iff_ne_zero.1 (ColoredJones.one_le_of_isClosure hw)⟩
  rw [conwayWeights_finalFramedIntegral hK hw,
    MelvinMorton.alexanderConwaySeries_eq_of_isClosure w K hw,
    (Alexander.isNormalizedAlexanderPolynomial_iff_of_isClosure (Knot.Link.IsotopicB.refl _) hw
      A).mp hA]

/-- **The weights of the normalised integral of a knot.** -/
theorem mk_conwayWeight_normalized_eq_alexander {K : (Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) 1)} (hK : K.IsMorse)
    {A : LaurentPolynomial ℤ}
    (hA : Alexander.IsNormalizedAlexanderPolynomial K.toSphere.complement A) :
    conwayWeights (finalFramedIntegral K 0 * Ring.inverse (finalFramedIntegral hump 0)) =
      PowerSeries.map (algebraMap ℚ ℂ) (expExpansion 1 A) := by
  have hH := conwayWeights_hump
  have h := mk_conwayWeight_eq_alexander hK hA
  have hu : IsUnit (finalFramedIntegral hump 0) :=
    ChordDiagram.Space.Completed.isUnit_of_apply_zero _ (finalFramedIntegral_apply_zero hump 0)
  rw [← mul_one (finalFramedIntegral K 0), ← Ring.inverse_mul_cancel _ hu, ← mul_assoc,
    conwayWeights_mul, hH, map_mul, mul_comm (PowerSeries.map _ MelvinMorton.hDivExpHalfSub)] at h
  refine mul_right_cancel₀ (fun h0 => ?_) h
  have h1 := congrArg (PowerSeries.coeff 0) (hH.trans h0)
  rw [conwayWeights, PowerSeries.coeff_mk, finalFramedIntegral_apply_zero, ofChordSpace_one,
    ClosedSpace.one_def, conwayWeight_of_card_eq_zero ℂ _ rfl, map_zero] at h1
  exact one_ne_zero h1

/-- **The part with one loop of a group-like series of chord diagrams.** -/
theorem oneLoop_symmetrizationInverse {G : ChordDiagram.Space.Completed ℂ 1}
    (h0 : (G 0 : ChordDiagram.Space ℂ 1) = 1)
    (hG : ChordDiagram.Space.Completed.IsComulSquare G)
    (h1 : (G 1 : ChordDiagram.Space ℂ 1) = 0) :
    let g := symmetrizationInverse (ofCompletedChordSpace ℂ G)
    GradedCompletion.component _ 0 g = 1 ∧
      (∀ d, GradedCompletion.component _ d (GradedCompletion.log g) =
        ∑ n ∈ Finset.range (d + 1),
          GradedCompletion.component _ d (loopPart ℂ n (GradedCompletion.log g))) ∧
      loopPart ℂ 0 (GradedCompletion.log g) = 0 ∧
      ∃ c : PowerSeries ℂ, PowerSeries.constantCoeff c = 0 ∧
        (PowerSeries.exp ℂ).subst c = conwayWeights G ∧
        (∀ d, Odd d → PowerSeries.coeff d c = 0) ∧
        ∀ d, GradedCompletion.component _ d (loopPart ℂ 1 (GradedCompletion.log g)) =
          (-(1 / 2 : ℂ) * PowerSeries.coeff d c) • wheel ℂ d := by
  intro g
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
    rw [symmetrizationAt_component_symmetrizationInverse, h1, map_zero, map_zero]
  refine ⟨hg0, component_eq_sum_loopPart hX, loopPart_zero_eq_zero hX hX1, ?_⟩
  obtain ⟨a, ha0, ha, hw⟩ := exists_loopPart_one_eq_wheels hX
  have hexp := mk_conwayWeight_completedSymmetrization_exp hX hX1 ha0 ha hw
  rw [GradedCompletion.exp_log hg0] at hexp
  refine ⟨PowerSeries.mk fun d => -2 * a d, ?_, ?_, fun d hd => ?_, fun d => ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, ha0, mul_zero]
  · refine hexp.symm.trans ?_
    unfold conwayWeights
    congr 1
    funext d
    rw [completedSymmetrization, GradedCompletion.component_mapL,
      symmetrizationAt_component_symmetrizationInverse]
  · rw [PowerSeries.coeff_mk, ha d hd, mul_zero]
  · rw [hw d, PowerSeries.coeff_mk]
    congr 1
    ring

end Kontsevich.LoopExpansion

end
