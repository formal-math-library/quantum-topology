import Canon.Kontsevich.LoopExpansion.Proofs.OneLoop
import Canon.Kontsevich.LoopExpansion.Statements
import Canon.Lemmas.Alexander.ConwayNormalized
import Canon.Lemmas.Knot.AlgebraicallySlice.SquareDeterminant
import Canon.Lemmas.LaurentPolynomial.SeifertAssociated
import Canon.Lemmas.LaurentPolynomial.SeifertDeterminant
import Canon.Lemmas.LevineTristram.SeifertAlexander
import Canon.Lemmas.LinkPoly.SymmetrizedAlexanderKnot
import Canon.Lemmas.PowerSeries.LogOf
import Canon.Lemmas.RingTheory.PowerSeries.ExpExpansion
import Canon.Lemmas.ShortProofs.LoopExpansion.Normalisations
import Canon.Lemmas.SkeinStructure.Interface.OpenIntegral
import Canon.Lemmas.SkeinStructure.LoopExpansion.LogConnected

/-!
# Proof: the part with one loop is given by the Alexander polynomial

The part with one loop of the logarithm of the integral consists of wheels, which the series of
Alexander–Conway weights determines; on the integral that series is given by the Alexander
polynomial, which depends on a Seifert matrix only up to S-equivalence.

## Main results

* `Kontsevich.loopPart_one_eq_wheels_alexander_proved`
* `Kontsevich.LoopExpansion.exists_common_normalizedAlexanderPolynomial`: S-equivalent Seifert
  matrices give one normalised Alexander polynomial.
* `Kontsevich.LoopExpansion.eq_map_logOf`: a series whose exponential is rational is the
  logarithm of that series.
* `Kontsevich.LoopExpansion.exists_exp_completedSymmetrization_eq`: the logarithm for the
  product of diagrams on a circle has the same parts of loop degree at most one.
* `Kontsevich.LoopExpansion.loopPart_one_eq_of_conwayWeights_eq`: the weights determine the part
  with one loop.
-/

open scoped Manifold
open Metric Jacobi LaurentPolynomial

noncomputable section

namespace Kontsevich

namespace LoopExpansion

/-- **Knots with S-equivalent Seifert matrices have one normalised Alexander polynomial.** -/
theorem exists_common_normalizedAlexanderPolynomial
    {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {r s : ℕ}
    {V : Matrix (Fin r) (Fin r) ℤ} {W : Matrix (Fin s) (Fin s) ℤ}
    (hV : Knot.IsSphereSeifertMatrix K V) (hW : Knot.IsSphereSeifertMatrix K' W)
    (h : V.IsSEquivalent W) :
    ∃ A : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement A ∧
      Alexander.IsNormalizedAlexanderPolynomial K'.complement A := by
  obtain ⟨⟨A, hA, hn⟩, hdet⟩ := Knot.exists_det_seifert_eq_mapDomain hV
  obtain ⟨⟨A', hA', hn'⟩, hdet'⟩ := Knot.exists_det_seifert_eq_mapDomain hW
  refine ⟨A, ⟨hA, hn⟩, ?_⟩
  let φ := AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (2 : ℤ))
  have key : ∀ {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) (B : ℤ[T;T⁻¹]),
      φ B = ((T 1 : ℤ[T;T⁻¹]) • S.map C - (T (-1) : ℤ[T;T⁻¹]) • S.transpose.map C).det →
      Associated (φ B) (φ S.seifertAlexander) := by
    intro n S B hB
    refine Associated.trans ?_ ((Matrix.associated_seifertAlexander S).map φ)
    rw [hB]
    refine ⟨(isUnit_T (R := ℤ) (Fintype.card (Fin n))).unit, ?_⟩
    rw [IsUnit.unit_spec, mul_comm, Matrix.T_mul_det_seifert]
    rfl
  obtain ⟨j, hj⟩ := h.exists_seifertAlexander_eq
  have hassoc : Associated (φ A) (φ A') := by
    refine (key V A (hdet A hA hn)).trans (Associated.trans ?_ (key W A' (hdet' A' hA' hn')).symm)
    refine ⟨((isUnit_T (R := ℤ) j).map φ).unit, ?_⟩
    rw [IsUnit.unit_spec, ← map_mul, mul_comm, ← hj]
  have hnorm : ∀ B : ℤ[T;T⁻¹], Alexander.IsConwayNormalized B →
      Alexander.IsConwayNormalized (φ B) := fun B hB =>
    ⟨(invert_mapDomain_two_mul B).trans (congrArg φ hB.1),
      (Alexander.eval₂_one_mapDomain_two_mul B).trans hB.2⟩
  have hAA' : A = A' :=
    mapDomain_two_mul_injective ((hnorm A hn).eq_of_associated (hnorm A' hn') hassoc)
  exact hAA' ▸ ⟨hA', hn'⟩

/-- A series without constant term whose exponential is the complexification of a rational series
`f` is the complexification of the logarithm of `f`. -/
theorem eq_map_logOf {f : PowerSeries ℚ} {c : PowerSeries ℂ}
    (hc0 : PowerSeries.constantCoeff c = 0)
    (hc : (PowerSeries.exp ℂ).subst c = PowerSeries.map (algebraMap ℚ ℂ) f) :
    c = PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.logOf f) := by
  have hF : PowerSeries.constantCoeff (PowerSeries.map (algebraMap ℚ ℂ) f) = 1 :=
    hc ▸ PowerSeries.constantCoeff_exp_subst hc0
  have hf : PowerSeries.constantCoeff f = 1 := by
    refine (algebraMap ℚ ℂ).injective ?_
    rw [map_one, ← hF, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map]
  rw [eq_of_exp_subst_eq hc0 (PowerSeries.constantCoeff_logOf hF)
    (hc.trans (PowerSeries.exp_subst_logOf hF).symm)]
  ext d
  rw [PowerSeries.coeff_map, PowerSeries.coeff_logOf hF, PowerSeries.coeff_logOf hf,
    map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, Algebra.algebraMap_self, RingHom.id_apply,
    show (algebraMap ℚ ℂ) (PowerSeries.coeff d ((f - 1) ^ k)) =
      PowerSeries.coeff d ((PowerSeries.map (algebraMap ℚ ℂ) f - 1) ^ k) by
      rw [← PowerSeries.coeff_map, map_pow, map_sub, map_one]]

/-- At `t = e ^ h` a symmetric Laurent polynomial has no odd terms. -/
theorem coeff_expSubstB_eq_zero {A : LaurentPolynomial ℤ} (hA : invert A = A)
    {d : ℕ} (hd : Odd d) : PowerSeries.coeff d (expSubstB A) = 0 := by
  have h := congrArg (PowerSeries.coeff d) (rescale_expExpansion (-1) 1 A)
  rw [mul_one, ← expExpansion_invert_eq, hA, PowerSeries.coeff_rescale, hd.neg_one_pow,
    neg_one_mul, neg_eq_iff_add_eq_zero] at h
  change PowerSeries.coeff d (expExpansion 1 A) = 0
  linarith

/-- Two group-like series with the same weights have the same part with one loop. -/
theorem loopPart_one_eq_of_conwayWeights_eq {G H : ChordDiagram.Space.Completed ℂ 1}
    (hG0 : (G 0 : ChordDiagram.Space ℂ 1) = 1)
    (hG : ChordDiagram.Space.Completed.IsComulSquare G)
    (hG1 : (G 1 : ChordDiagram.Space ℂ 1) = 0) (hH0 : (H 0 : ChordDiagram.Space ℂ 1) = 1)
    (hH : ChordDiagram.Space.Completed.IsComulSquare H)
    (hH1 : (H 1 : ChordDiagram.Space ℂ 1) = 0) (h : conwayWeights G = conwayWeights H) :
    loopPart ℂ 1 (GradedCompletion.log (symmetrizationInverse (ofCompletedChordSpace ℂ G))) =
      loopPart ℂ 1 (GradedCompletion.log (symmetrizationInverse (ofCompletedChordSpace ℂ H))) := by
  obtain ⟨-, -, -, c, hc0, hc, -, hw⟩ := oneLoop_symmetrizationInverse hG0 hG hG1
  obtain ⟨-, -, -, c', hc0', hc', -, hw'⟩ := oneLoop_symmetrizationInverse hH0 hH hH1
  obtain rfl : c = c' := eq_of_exp_subst_eq hc0 hc0' (hc.trans (h.trans hc'.symm))
  exact GradedCompletion.ext fun d => (hw d).trans (hw' d).symm

/-- A part of positive loop degree has at most as many legs as trivalent vertices. -/
theorem loopComponent_mem_eulerFiltration_zero {n : ℕ} (hn : 1 ≤ n) (x : OpenSpace ℂ) :
    loopComponent ℂ n x ∈ SkeinStructure.LoopExpansion.eulerFiltration ℂ
      (fun _ : Unit => SiteKind.asterisk) 0 := by
  have hx : x ∈ Submodule.span ℂ
      (Set.range (TangleSpace.of ℂ (fun _ : Unit => SiteKind.asterisk))) := by
    rw [TangleSpace.span_range_of]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, rfl⟩ := hx
    rw [loopComponent_of]
    split_ifs with h
    · exact SkeinStructure.LoopExpansion.of_mem_eulerFiltration (by have := h.2; omega)
    · exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- The normalised integral is the exponential, for the product of diagrams on a circle, of the
symmetrization of a series of connected open diagrams that has the same parts of loop degree at
most one as the logarithm for the disjoint union. -/
theorem exists_exp_completedSymmetrization_eq
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse) :
    ∃ X, GradedCompletion.exp (completedSymmetrization ℂ X) =
        completedSymmetrization ℂ (normalizedOpenIntegral K) ∧
      (∀ d, GradedCompletion.component _ d X =
        ∑ n ∈ Finset.range (d + 1), GradedCompletion.component _ d (loopPart ℂ n X)) ∧
      loopPart ℂ 0 X = 0 ∧
      loopPart ℂ 1 X = loopPart ℂ 1 (GradedCompletion.log (normalizedOpenIntegral K)) := by
  obtain ⟨h0, hG⟩ := isComulSquare_finalFramedIntegral_mul_inverse hK
  have h1 := finalFramedIntegral_mul_inverse_apply_one_eq_zero K
  set G := finalFramedIntegral K 0 * Ring.inverse (finalFramedIntegral hump 0)
  have hχ : ∀ y, completedSymmetrization ℂ (symmetrizationInverse y) = y :=
    (LinearEquiv.ofBijective (completedSymmetrization ℂ)
      (completedSymmetrization_bijective ℂ)).apply_symm_apply
  set X := symmetrizationInverse (GradedCompletion.log (ofCompletedChordSpace ℂ G)) with hXdef
  have hX := SkeinStructure.LoopExpansion.component_symmetrizationInverse_log_mem_connectedSpan
    h0 hG
  have hg0 : GradedCompletion.component _ 0 (ofCompletedChordSpace ℂ G) = 1 := by
    rw [component_ofCompletedChordSpace, h0, ofChordSpace_one]
  have hX1 : GradedCompletion.component _ 1 X = 0 := by
    apply (symmetrizationAt_bijective_of_circle (k := ℂ) (s := ())
      (κ := fun _ : Unit => SiteKind.asterisk) (κ' := fun _ : Unit => SiteKind.circle)
      ⟨Or.inl rfl, rfl⟩ (fun t ht => absurd (Subsingleton.elim t ()) ht)
      (fun t ht => absurd (Subsingleton.elim t ()) ht)).1
    have h := congrArg (GradedCompletion.component _ 1)
      (hχ (GradedCompletion.log (ofCompletedChordSpace ℂ G)))
    rw [completedSymmetrization, GradedCompletion.component_mapL,
      GradedCompletion.component_one_log, component_ofCompletedChordSpace, h1, map_zero] at h
    rw [map_zero]
    exact h
  have hzero : loopPart ℂ 0 X = 0 := loopPart_zero_eq_zero hX hX1
  refine ⟨X, ?_, component_eq_sum_loopPart hX, hzero, ?_⟩
  · rw [hXdef, hχ, GradedCompletion.exp_log hg0, SkeinStructure.normalizedOpenIntegral_eq K hK,
      hχ]
  rw [← ShortProofs.LoopExpansion.loopPart_one_openLogIntegral hK,
    SkeinStructure.LoopExpansion.openLogIntegral_eq_wheelingEquiv_symm K hK]
  refine GradedCompletion.ext fun d => ?_
  rw [component_loopPart, component_loopPart]
  refine (ShortProofs.LoopExpansion.loopComponent_component_wheelingEquiv_symm le_rfl ?_).symm
  rw [component_eq_sum_loopPart hX d]
  refine Submodule.sum_mem _ fun n _ => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hzero, map_zero]
    exact Submodule.zero_mem _
  · rw [component_loopPart]
    exact loopComponent_mem_eulerFiltration_zero hn _

end LoopExpansion

open LoopExpansion

/-- **The one-loop part is given by the Alexander polynomial**, proved.

Route: the logarithm is connected since the integral is group-like
(`Kontsevich.component_log_symmetrizationInverse_mem_connectedSpan`), its one-loop part consists of
wheels (`Jacobi.exists_loopPart_one_eq_wheels`), and the Alexander–Conway weight system sees only
them (`Jacobi.mk_conwayWeight_completedSymmetrization_exp`) and gives the Alexander polynomial on
the integral (`Kontsevich.LoopExpansion.mk_conwayWeight_normalized_eq_alexander`): the weights and
the Conway polynomial have the same skein relation as functions of a braid that closes to the knot
(`Kontsevich.LoopExpansion.conwayWeights_finalFramedIntegral`), and the Wheels formula gives the
weights of the unknot (`Kontsevich.LoopExpansion.conwayWeights_hump`).
In the equivalent form on the circle, inverse wheeling takes one logarithm to the other and changes
no part with at most one loop (`Kontsevich.LoopExpansion.exists_exp_completedSymmetrization_eq`).
All this is read on a Morse knot isotopic to the given one, which has the same integral
(`Kontsevich.finalFramedIntegral_eq_of_isotopic_of_isMorse`) and the same Alexander polynomial, that
of one closed braid (`Alexander.isNormalizedAlexanderPolynomial_iff_of_isClosure`).
Departure: the formula is cited from Kricker, who reads it off surgery on a link round an unknot.
The results behind that are not used: neither the invariance of the integral under surgery, nor the
value of the Hopf link, nor the Alexander polynomial as the determinant of a linking matrix.  The
skein relation of the Conway polynomial takes their place, and no rationality of the higher loop
parts is needed.
Catalogue: qt-thm-w-one-loop-part-of-the-kontsevich-integral-is-the -/
theorem loopPart_one_eq_wheels_alexander_proved
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    GradedCompletion.component _ 0 (normalizedOpenIntegral K) = 1 ∧
      (∀ d, GradedCompletion.component _ d (GradedCompletion.log (normalizedOpenIntegral K)) =
        ∑ n ∈ Finset.range (d + 1),
          GradedCompletion.component _ d
            (loopPart ℂ n (GradedCompletion.log (normalizedOpenIntegral K)))) ∧
      loopPart ℂ 0 (GradedCompletion.log (normalizedOpenIntegral K)) = 0 ∧
      (∃! A : LaurentPolynomial ℤ,
        Alexander.IsNormalizedAlexanderPolynomial K.toSphere.complement A) ∧
      ∀ A : LaurentPolynomial ℤ,
        Alexander.IsNormalizedAlexanderPolynomial K.toSphere.complement A →
        PowerSeries.constantCoeff (LaurentPolynomial.expSubstB A) = 1 ∧
          (∀ d, Odd d → PowerSeries.coeff d (LaurentPolynomial.expSubstB A) = 0 ∧
            PowerSeries.coeff d (PowerSeries.logOf (LaurentPolynomial.expSubstB A)) = 0) ∧
          (∀ d, GradedCompletion.component _ d
              (loopPart ℂ 1 (GradedCompletion.log (normalizedOpenIntegral K))) =
            (-(1 / 2 : ℂ) *
              ((PowerSeries.coeff d (PowerSeries.logOf (LaurentPolynomial.expSubstB A)) : ℚ) :
                ℂ)) • wheel ℂ d) ∧
          ∃ X, GradedCompletion.exp (completedSymmetrization ℂ X) =
              completedSymmetrization ℂ (normalizedOpenIntegral K) ∧
            (∀ d, GradedCompletion.component _ d X =
              ∑ n ∈ Finset.range (d + 1), GradedCompletion.component _ d (loopPart ℂ n X)) ∧
            loopPart ℂ 0 X = 0 ∧
            ∀ d, GradedCompletion.component _ d (loopPart ℂ 1 X) =
              (-(1 / 2 : ℂ) *
                ((PowerSeries.coeff d (PowerSeries.logOf (LaurentPolynomial.expSubstB A)) : ℚ) :
                  ℂ)) • wheel ℂ d := by
  obtain ⟨K', hiso, hK⟩ := K.exists_isotopic_isMorse
  obtain ⟨hN0, hN⟩ := isComulSquare_finalFramedIntegral_mul_inverse hK
  obtain ⟨h0, hsum, hzero, c, hc0, hc, hodd, hw⟩ :=
    oneLoop_symmetrizationInverse hN0 hN (finalFramedIntegral_mul_inverse_apply_one_eq_zero K')
  have hKK' : normalizedOpenIntegral K = normalizedOpenIntegral K' := by
    have m := (framedLinkIntegral.morsePosition ⟨K, 0⟩).2
    rw [SkeinStructure.normalizedOpenIntegral_eq K' hK, normalizedOpenIntegral, framedLinkIntegral,
      finalFramedIntegral_eq_of_isotopic_of_isMorse m.2 hK (m.1.symm.trans hiso)]
  rw [hKK', SkeinStructure.normalizedOpenIntegral_eq K' hK]
  refine ⟨h0, hsum, hzero,
    Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement K.toSphere, fun A hA => ?_⟩
  obtain ⟨_, _, hw'⟩ := ColoredJones.exists_isClosure_mk K
  have he : (PowerSeries.exp ℂ).subst c = PowerSeries.map (algebraMap ℚ ℂ) (expSubstB A) :=
    hc.trans (mk_conwayWeight_normalized_eq_alexander hK
      ((Alexander.isNormalizedAlexanderPolynomial_iff_of_isClosure hiso.toSphere hw' A).2
        ((Alexander.isNormalizedAlexanderPolynomial_iff_of_isClosure (.refl _) hw' A).1 hA)))
  have h1 : PowerSeries.constantCoeff (expSubstB A) = 1 := by
    refine (algebraMap ℚ ℂ).injective ?_
    rw [map_one, ← PowerSeries.constantCoeff_exp_subst hc0, he,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map]
  have hco : ∀ d, PowerSeries.coeff d c =
      ((PowerSeries.coeff d (PowerSeries.logOf (expSubstB A)) : ℚ) : ℂ) := fun d => by
    rw [eq_map_logOf hc0 he, PowerSeries.coeff_map, eq_ratCast]
  obtain ⟨X, hexp, hXsum, hX0, hX1⟩ := exists_exp_completedSymmetrization_eq hK
  rw [SkeinStructure.normalizedOpenIntegral_eq K' hK] at hexp hX1
  exact ⟨h1, fun d hd => ⟨coeff_expSubstB_eq_zero hA.2.1 hd,
    Rat.cast_eq_zero.1 ((hco d).symm.trans (hodd d hd))⟩, fun d => by rw [hw d, hco d],
    X, hexp, hXsum, hX0, fun d => by rw [hX1, hw d, hco d]⟩

end Kontsevich

end
