/-
The two-loop part of the Kontsevich integral of a knot: proof.
-/
import Canon.Kontsevich.LoopExpansion.Proofs.Rationality
import Canon.Lemmas.FurtherTheorems.LoopExpansion.ThetaSpan
import Canon.FurtherTheorems.LoopExpansion.Statements

/-!
# Proof: the two-loop part is carried by theta graphs

By the theorem of Kricker the part with two loops is a sum of marked trivalent graphs with two
vertices.  These are sums of theta graphs, and the Laurent polynomials in their marks become
polynomials when all three marks are multiplied by a power of `e ^ x`.

## Main results

* `FurtherTheorems.LoopExpansion.exists_thetaGraph_loopPart_two_proved`
-/

open scoped Manifold
open Jacobi

noncomputable section

namespace FurtherTheorems.LoopExpansion

open SkeinStructure.LoopExpansion

section Fractions

variable {A : LaurentPolynomial ℤ}

/-- The series `A (e ^ x)` with complex coefficients. -/
abbrev complexExp (A : LaurentPolynomial ℤ) : PowerSeries ℂ :=
  PowerSeries.map (algebraMap ℚ ℂ) (LaurentPolynomial.expSubstB A)

/-- The series `A (e ^ x)` is that of a rational Laurent polynomial. -/
theorem exists_laurentExp_eq (A : LaurentPolynomial ℤ) :
    ∃ B : LaurentPolynomial ℚ, complexExp A = laurentExp B := by
  obtain ⟨B, hB, -⟩ := laurentExp_intCast A
  exact ⟨B, (Kontsevich.LoopExpansion.map_expExpansion_one A).trans hB⟩

/-- The constant term of `A (e ^ x)` is `A (1)`. -/
theorem constantCoeff_expSubstB (hA : LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 A = 1) :
    PowerSeries.constantCoeff (LaurentPolynomial.expSubstB A) = 1 := by
  rw [LaurentPolynomial.expSubstB, LaurentPolynomial.constantCoeff_expExpansion_eq_eval₂, hA,
    Int.cast_one]

/-- Symmetric fractions: `p (e ^ x) / A (e ^ x)` at `- x`. -/
theorem rescale_mem_fractionMarks (hA : LaurentPolynomial.invert A = A) {s : PowerSeries ℂ}
    (hs : s ∈ fractionMarks (complexExp A)) :
    PowerSeries.rescale (-1) s ∈ fractionMarks (complexExp A) := by
  obtain ⟨p, hp⟩ := hs
  have h : PowerSeries.rescale (-1) (complexExp A) = complexExp A := by
    have h1 : PowerSeries.rescale (-1) (LaurentPolynomial.expSubstB A) =
        LaurentPolynomial.expSubstB A := by
      rw [LaurentPolynomial.rescale_expSubst, ← LaurentPolynomial.expExpansion_invert_eq, hA]
      rfl
    ext d
    have h2 := congrArg (fun f => algebraMap ℚ ℂ (PowerSeries.coeff d f)) h1
    simpa [PowerSeries.coeff_rescale, PowerSeries.coeff_map] using h2
  refine ⟨LaurentPolynomial.invert p, ?_⟩
  rw [← rescale_laurentExp, ← hp, map_mul, h]

/-- The constant term of a fraction with `A (1) = 1` is such a fraction. -/
theorem constantCoeff_mem_fractionMarks (hA : LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 A = 1)
    {s : PowerSeries ℂ} (hs : s ∈ fractionMarks (complexExp A)) :
    PowerSeries.C (PowerSeries.constantCoeff s) ∈ fractionMarks (complexExp A) := by
  obtain ⟨p, hp⟩ := hs
  obtain ⟨B, hB⟩ := exists_laurentExp_eq A
  have h1 : PowerSeries.constantCoeff (complexExp A) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_expSubstB hA, map_one]
  have h := congrArg PowerSeries.constantCoeff hp
  rw [map_mul, h1, mul_one, constantCoeff_laurentExp] at h
  refine ⟨LaurentPolynomial.C (LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 p) * B, ?_⟩
  rw [map_mul, ← hB, h, laurentExp, LaurentPolynomial.eval₂_C,
    IsScalarTower.algebraMap_apply ℚ ℂ (PowerSeries ℂ)]
  rfl

/-- Finitely many such fractions become fractions of polynomials when they are multiplied by a power
of `e ^ x`. -/
theorem exists_polynomial_marks (hA : LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 A = 1)
    {g : Fin 3 → PowerSeries ℂ} (hg : ∀ j, g j ∈ fractionMarks (complexExp A)) :
    ∃ (N : ℕ) (p : Fin 3 → Polynomial ℚ), ∀ j, PowerSeries.exp ℂ ^ N * g j =
      PowerSeries.map (algebraMap ℚ ℂ) (Polynomial.aeval (PowerSeries.exp ℚ) (p j) *
        (LaurentPolynomial.expSubstB A)⁻¹) := by
  choose q hq using hg
  choose n p hp using fun j => LaurentPolynomial.exists_T_pow (q j)
  refine ⟨∑ j, n j, fun j => p j * Polynomial.X ^ (∑ j, n j - n j), fun j => ?_⟩
  have hinv : complexExp A * PowerSeries.map (algebraMap ℚ ℂ) (LaurentPolynomial.expSubstB A)⁻¹ =
      1 := by
    rw [← map_mul, PowerSeries.mul_inv_cancel _ (by
      rw [constantCoeff_expSubstB hA]
      exact one_ne_zero), map_one]
  have hpj : PowerSeries.map (algebraMap ℚ ℂ) (Polynomial.aeval (PowerSeries.exp ℚ)
      (p j * Polynomial.X ^ (∑ j, n j - n j))) =
        PowerSeries.exp ℂ ^ (∑ j, n j) * laurentExp (q j) := by
    have h1 : Polynomial.toLaurent (p j * Polynomial.X ^ (∑ j, n j - n j)) =
        Polynomial.toLaurent (Polynomial.X ^ ∑ j, n j) * q j := by
      have h2 : n j ≤ ∑ j, n j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      rw [map_mul, hp, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_X_pow, mul_assoc,
        ← LaurentPolynomial.T_add, ← Nat.cast_add, Nat.add_sub_cancel' h2, mul_comm]
    have h2 := congrArg laurentExp h1
    rw [laurentExp_toLaurent, map_mul laurentExp, laurentExp_toLaurent, map_pow,
      Polynomial.aeval_X] at h2
    rw [← h2, Polynomial.aeval_def, Polynomial.hom_eval₂, PowerSeries.map_exp, Polynomial.aeval_def]
    exact congrArg (fun f => Polynomial.eval₂ f _ _) (Subsingleton.elim _ _)
  rw [map_mul, hpj, ← hq, mul_assoc, mul_assoc, hinv, mul_one]

end Fractions

/-- A graph with two vertices has no term of degree zero. -/
theorem expand_zero {M : MarkedOpenDiagram ℂ} (hM : Fintype.card M.V + 2 = 2 * 2) :
    (M.expand.1 0 : OpenSpace ℂ) = 0 := by
  refine Finset.sum_eq_zero fun n hn => ?_
  have := (Finset.mem_filter.1 hn).2
  omega

attribute [local instance 2000] chartedSpaceSelf in
/-- **The two-loop part is carried by theta graphs**, proved.

Route: the source refers to the rationality theorem of Kricker, which is
`Kontsevich.exists_rational_loopPart_proved`: the part with two loops is a sum of trivalent graphs
with two vertices, whose edges are marked by Laurent polynomials in `e ^ x` over `A (e ^ x)`.  That
theta graphs suffice and that the numerators can be polynomials is proved here.  Two loops joined
by an edge are theta graphs by the relation IHX, as only the constant coefficient counts on the
joining edge: `FurtherTheorems.LoopExpansion.closedValue_mem_thetaSpan`.  The three marks of a theta
graph may be multiplied by a power of `e ^ x`, by the Kirchhoff law at a vertex:
`FurtherTheorems.LoopExpansion.expand_thetaGraph_mul_exp`. -/
theorem exists_thetaGraph_loopPart_two_proved
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    GradedCompletion.component _ 0 (Kontsevich.openIntegral K) = 1 ∧
      (∀ d, GradedCompletion.component _ d (GradedCompletion.log (Kontsevich.openIntegral K)) =
        ∑ n ∈ Finset.range (d + 1), GradedCompletion.component _ d
          (loopPart ℂ n (GradedCompletion.log (Kontsevich.openIntegral K)))) ∧
      (∃! A : LaurentPolynomial ℤ,
        Alexander.IsNormalizedAlexanderPolynomial K.toSphere.complement A) ∧
      ∀ A : LaurentPolynomial ℤ,
        Alexander.IsNormalizedAlexanderPolynomial K.toSphere.complement A →
        PowerSeries.constantCoeff (LaurentPolynomial.expSubstB A) = 1 ∧
          ∃ (r : ℕ) (p : Fin r → Fin 3 → Polynomial ℚ), ∀ d,
            GradedCompletion.component _ d
                (loopPart ℂ 2 (GradedCompletion.log (Kontsevich.openIntegral K))) =
              ∑ i, ((thetaGraph fun j => PowerSeries.map (algebraMap ℚ ℂ)
                (Polynomial.aeval (PowerSeries.exp ℚ) (p i j) *
                  (LaurentPolynomial.expSubstB A)⁻¹)).expand.1 d : OpenSpace ℂ) := by
  obtain ⟨h0, hsum, hex, hall⟩ := Kontsevich.exists_rational_loopPart_proved K
  refine ⟨h0, hsum, hex, fun A hA => ⟨constantCoeff_expSubstB hA.2.2, ?_⟩⟩
  obtain ⟨r, M, hM, hmarks, hval⟩ := hall A hA 2 le_rfl
  let S : AddSubgroup (PowerSeries ℂ) := (fractionMarks (complexExp A)).toAddSubgroup
  have hS : ∀ i e, (M i).series e ∈ S := fun i e => by
    obtain ⟨p, hp⟩ := hmarks i e
    exact ⟨p, (congrArg _ (Kontsevich.LoopExpansion.map_expExpansion_one A)).trans hp⟩
  have hmem : (fun d => ∑ i, ((M i).expand.1 (1 + d) : OpenSpace ℂ)) ∈ thetaSpan S := by
    rw [← Finset.sum_fn Finset.univ fun i d => ((M i).expand.1 (1 + d) : OpenSpace ℂ)]
    refine sum_mem fun i _ => ?_
    let p : GaussianParts.LegPairs Empty := ⟨id, fun _ => rfl⟩
    obtain ⟨G, f, hf, hv⟩ := exists_eq_closedValue (hM i) p
    simp only [hv]
    refine closedValue_mem_thetaSpan p (fun s => constantCoeff_mem_fractionMarks hA.2.2) G
      fun h => ?_
    obtain ⟨e, h1 | h1⟩ := hf h
    · rw [h1.1, h1.2, map_one, mul_one]
      exact hS i e
    · rw [h1.1, h1.2, one_mul]
      exact rescale_mem_fractionMarks hA.2.1 (hS i e)
  obtain ⟨r', g, hg, hF⟩ := exists_family_of_mem_thetaSpan hmem
  choose N p hp using fun i => exists_polynomial_marks hA.2.2 (hg i)
  refine ⟨r', p, fun d => (hval d).trans ?_⟩
  simp only [← hp]
  rcases d with _ | d
  · rw [Finset.sum_eq_zero fun i _ => expand_zero (hM i).2]
    exact (Finset.sum_eq_zero fun i _ => expand_zero (M := thetaGraph _) rfl).symm
  · rw [add_comm d 1]
    exact (hF d).trans (Finset.sum_congr rfl fun i _ =>
      (expand_thetaGraph_mul_exp (g i) (N i) d).symm)

end FurtherTheorems.LoopExpansion

end
