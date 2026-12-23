/-
The operators of refined Chern–Simons theory at a level and the values of words.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Level
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Refined Chern–Simons theory at a level

In every basis of Macdonald polynomials conjugation by `S` is `σ = τ₊ τ₋⁻¹ τ₊` and conjugation by
`T⁻¹` is `τ₋`, so the same word in `S`, `T⁻¹` carries `P_μ(X)` to the element of a word in
`σ`, `τ₋`, and the vacuum expectation of that is the specialisation of the value of the word.

## Main results

* `DAHA.TypeA.exists_refined_operators`: `S` and `T` of a basis with their conjugations.
* `DAHA.TypeA.refined_word_value`: the vacuum expectation of a word.
-/

noncomputable section

open MvPolynomial

namespace DAHA.TypeA

/-- A specialised Macdonald polynomial has the values of the generic one as coefficients. -/
theorem IsMacdonaldSpecialization.isRationalValue_coeff {n : ℕ} {r v : ℂˣ} {μ : YoungDiagram}
    {Q : Laurent ℂ n} (hQ : IsMacdonaldSpecialization r v μ Q)
    {R V : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
    (hR : (R : FractionRing (MvPolynomial (Fin 2) ℚ)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0))
    (hV : (V : FractionRing (MvPolynomial (Fin 2) ℚ)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1))
    {G : Laurent (FractionRing (MvPolynomial (Fin 2) ℚ)) n}
    (hG : IsMacdonaldPolynomial (R ^ 2) V μ G) (a : Exponent n) :
    IsRationalValue ![(r : ℂ), (v : ℂ)] (G.coeff a) (Q.coeff a) := by
  obtain ⟨R', V', G', hR', hV', hG', hval⟩ := hQ
  obtain rfl : R' = R := Units.ext (hR'.trans hR.symm)
  obtain rfl : V' = V := Units.ext (hV'.trans hV.symm)
  rw [hG.unique (independentParameters_sq_variables hR hV) hG']
  exact hval a

variable {n k β : ℕ} {r v : ℂˣ} {B : Finset YoungDiagram} {P : B → Laurent ℂ n}
  {b : Module.Basis B ℂ (TorusSpace n r v)}

/-- **The operators `S` and `T` of a basis** with their conjugations and the first row of `S`. -/
theorem exists_refined_operators (hb : IsTorusBasis k r v B P b) (hL : IsRefinedLevel n k β r v)
    (hroot : r ^ ((k + β * (n + 1)) * (k + β)) = 1)
    [NeZero (k + β * (n + 1))] :
    ∃ S T : (Module.End ℂ (TorusSpace n r v))ˣ,
      S.val = refinedS hL hb ∧ T.val = refinedT hL hb ∧
      (∀ H ∈ finiteHeckeCentralizer n r v, ∀ A, ActsOnTorusSpace H A →
        ActsOnTorusSpace (tauWord n r v sigmaWord H) (S.val * A * (S⁻¹).val) ∧
          ActsOnTorusSpace (tauWord n r v (FreeGroup.of 1) H) ((T⁻¹).val * A * T.val)) ∧
      ∀ f : symmetricLaurent ℂ n,
        b.coord ⟨⊥, hb.bot_mem⟩ (S.val (Submodule.Quotient.mk f)) =
          evalRho v (f : Laurent ℂ n) := by
  obtain ⟨E, hE⟩ := hL.exists_pointEigenvectors
  obtain ⟨S, a, F, hS, hF, hSF, hrow⟩ := exists_refinedS_unit hb hL hE
  obtain ⟨T, a', W, hT, hW, hTW⟩ := exists_refinedT_unit hb hL hroot hE
  exact ⟨S, T, hS, hT, fun H hH A hA =>
    ⟨actsOnTorusSpace_sigma hL.beta_pos hL.lt_order hL.isPrimitiveRoot_sq hL.sq_root hE hF hSF
      hH hA,
    actsOnTorusSpace_tauMinus hL.beta_pos hL.lt_order hL.isPrimitiveRoot_sq hL.sq_root hE
      (hL.gaussian_periodic hroot) hL.gaussian_scalar hW hTW hH
        (by rwa [mul_inv_cancel, scaleHom_one])⟩, hrow⟩

/-- **The vacuum expectation of a word is the specialised value of the word.** -/
theorem refined_word_value (hL : IsRefinedLevel n k β r v) [NeZero (k + β * (n + 1))]
    (hb : IsTorusBasis k r v B P b) {S T : (Module.End ℂ (TorusSpace n r v))ˣ}
    (hS : S.val = refinedS hL hb)
    (hact : ∀ H ∈ finiteHeckeCentralizer n r v, ∀ A, ActsOnTorusSpace H A →
      ActsOnTorusSpace (tauWord n r v sigmaWord H) (S.val * A * (S⁻¹).val) ∧
        ActsOnTorusSpace (tauWord n r v (FreeGroup.of 1) H) ((T⁻¹).val * A * T.val))
    (hrow : ∀ f : symmetricLaurent ℂ n,
      b.coord ⟨⊥, hb.bot_mem⟩ (S.val (Submodule.Quotient.mk f)) = evalRho v (f : Laurent ℂ n))
    {R V : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
    (hR : (R : FractionRing (MvPolynomial (Fin 2) ℚ)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0))
    (hV : (V : FractionRing (MvPolynomial (Fin 2) ℚ)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1))
    {μ : YoungDiagram} {G : Laurent (FractionRing (MvPolynomial (Fin 2) ℚ)) n} {Q : Laurent ℂ n}
    (hG : IsMacdonaldPolynomial (R ^ 2) V μ G) (hQ : IsMacdonaldSpecialization r v μ Q)
    (hn : μ.colLen 0 ≤ n + 1) (hgap : μ.rowLen 0 ≤ μ.rowLen n + k) :
    evalRho v Q ≠ 0 ∧ ∃ A, ActsOnTorusSpace (scaledOfLaurent Q) A ∧
      ∀ h : FreeGroup (Fin 2),
        ActsOnTorusSpace
            (tauWord n r v (FreeGroup.lift ![sigmaWord, FreeGroup.of 1] h) (scaledOfLaurent Q))
            ((FreeGroup.lift ![S, T⁻¹] h).val * A * ((FreeGroup.lift ![S, T⁻¹] h)⁻¹).val) ∧
          IsRationalValue ![(r : ℂ), (v : ℂ)]
            (scaledEvaluation n (R ^ 2) 1 V
              (tauWord n R V (FreeGroup.lift ![sigmaWord, FreeGroup.of 1] h) (scaledOfLaurent G)))
            (b.coord ⟨⊥, hb.bot_mem⟩ (refinedS hL hb (((FreeGroup.lift ![S, T⁻¹] h).val * A *
              ((FreeGroup.lift ![S, T⁻¹] h)⁻¹).val) (Submodule.Quotient.mk 1))) /
                b.coord ⟨⊥, hb.bot_mem⟩ (refinedS hL hb (Submodule.Quotient.mk 1))) := by
  have hpe := hQ.isPointEigenvector hL hn hgap
  obtain ⟨E, hE⟩ := hL.exists_pointEigenvectors
  have hC : scaledOfLaurent Q ∈ finiteHeckeCentralizer n r v :=
    ofLaurent_mem_finiteHeckeCentralizer (mem_symmetricLaurent.2 hpe.1)
  obtain ⟨A, hA⟩ :=
    exists_actsOnTorusSpace hL.beta_pos hL.lt_order hL.isPrimitiveRoot_sq hL.sq_root hE hC
  refine ⟨hpe.2.1, A, hA, fun h => ?_⟩
  have hX := actsOnTorusSpace_lift hL.beta_pos hL.lt_order hL.isPrimitiveRoot_sq hL.sq_root hE
    (w := ![sigmaWord, FreeGroup.of 1]) (X := ![S, T⁻¹]) (fun i H hH A' hA' => ?_) h _ hC A hA
  · refine ⟨hX, ?_⟩
    obtain ⟨g, hg, hXg⟩ := hX 1
    have hR' : IsRationalValue ![(r : ℂ), (v : ℂ)]
        (R : FractionRing (MvPolynomial (Fin 2) ℚ)) r :=
      hR ▸ isRationalValue_X ![(r : ℂ), (v : ℂ)] 0
    have hV' : IsRationalValue ![(r : ℂ), (v : ℂ)]
        (V : FractionRing (MvPolynomial (Fin 2) ℚ)) v :=
      hV ▸ isRationalValue_X ![(r : ℂ), (v : ℂ)] 1
    convert isRationalValue_evaluation_tauWord hR' hV' (hQ.isRationalValue_coeff hR hV hG)
      (FreeGroup.lift ![sigmaWord, FreeGroup.of 1] h) using 1
    rw [← hS, hXg, hrow, hrow, Subalgebra.coe_one, map_one, div_one, hg,
      Subalgebra.coe_one]
    rfl
  · fin_cases i
    · exact (hact H hH A' hA').1
    · simpa using (hact H hH A' hA').2

end DAHA.TypeA

end
