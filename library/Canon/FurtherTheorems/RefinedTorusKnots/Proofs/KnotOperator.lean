/-
Proof that the refined Chern–Simons invariants of torus knots are those of the double affine Hecke
algebra.
-/
import Canon.Lemmas.FurtherTheorems.RefinedTorusKnots.ModularValue
import Canon.Lemmas.FurtherTheorems.RefinedTorusKnots.OperatorOfWord
import Canon.Lemmas.FurtherTheorems.RefinedTorusKnots.Superpolynomial
import Canon.FurtherTheorems.RefinedTorusKnots.Statements

/-!
# Refined Chern–Simons invariants and the double affine Hecke algebra: proof

The proof of `FurtherTheorems.RefinedTorusKnots.torusKnotElement_eq_knotOperator`.
-/

noncomputable section

open DAHA.TypeA FurtherNotions.RefinedTorusKnots

namespace FurtherTheorems.RefinedTorusKnots

/-- Proof of `FurtherTheorems.RefinedTorusKnots.torusKnotElement_eq_knotOperator`.

Route: the published proof.  Conjugation by `S` and `T⁻¹` is the action of `σ` and `τ₋` on the
spherical algebra (`exists_refined_operators`), so the knot operator of `T(m, l)` is that of the
image of `P_μ(X)` under a word (`isKnotOperator_iff_actsOnTorusSpace`), which is `P_(m,l)` up to the
unit of the spherical algebra and the factor of the `Y_j` (`isTorusKnotElement_iff_smul`); and
`⟨1| S` is the evaluation (`vacuumExpectation_eq_evaluation`), which is the value of the
superpolynomial (`isDAHASuperpolynomial_iff_evaluation`).  The facts cited there are proved here:
the unit exists (`exists_spherical_unit`), `P_(m,l)` does not depend on the word
(`scalarTauWord_ofLaurent_eq`), the space has a basis of Macdonald polynomials
(`exists_isTorusBasis`), and `SL(2, ℤ)` acts by `S` and `T` (`exists_torus_representation`).
Departure: that action is derived from the one by conjugation, whose scalars are removed with
roots. -/
theorem torusKnotElement_eq_knotOperator_proved {n k β : ℕ} {r v : ℂˣ}
    (hL : IsRefinedLevel n k β r v)
    (hr : r ^ ((k + β * (n + 1)) * (k + β)) = 1) {m l : ℤ} (hml : IsCoprime m l) :
    (∃ (B : Finset YoungDiagram) (P : B → Laurent ℂ n) (b : Module.Basis B ℂ (TorusSpace n r v)),
      IsTorusBasis k r v B P b) ∧
    ∀ (B : Finset YoungDiagram) (P : B → Laurent ℂ n) (b : Module.Basis B ℂ (TorusSpace n r v))
      (hb : IsTorusBasis k r v B P b),
      (∀ μ : YoungDiagram, μ.colLen 0 ≤ n + 1 → μ.rowLen 0 ≤ k → μ ∈ B) ∧
      (β = 1 → ∀ μ ∈ B, μ.colLen 0 ≤ n + 1 ∧ μ.rowLen 0 ≤ k) ∧
      (∃ (ρ : Representation ℂ (Matrix.SpecialLinearGroup (Fin 2) ℤ) (TorusSpace n r v)) (c d : ℂˣ),
        ρ ModularGroup.S⁻¹ = c.val • refinedS hL hb ∧ ρ ModularGroup.T = d.val • refinedT hL hb) ∧
      ∀ μ : YoungDiagram, μ.colLen 0 ≤ n + 1 → μ.rowLen 0 ≤ k →
        ∃ (Q : Laurent ℂ n) (H : ℤ → DAHA.TypeA.Algebra n (r ^ 2) v)
          (W : Module.End ℂ (TorusSpace n r v))
          (hW : IsKnotOperator hL hb μ m l W) (x : ℤ → FractionRing (MvPolynomial (Fin 2) ℚ)),
          (∀ Q', IsMacdonaldSpecialization r v μ Q' ↔ Q' = Q) ∧
          (∀ c H', IsTorusKnotElement r v Q m l H' c ↔ H' = H c) ∧
          (∀ W', IsKnotOperator hL hb μ m l W' ↔ W' = W) ∧
          (∀ c y, IsDAHASuperpolynomial n μ m l y c ↔ y = x c) ∧
          (∀ c, ActsOnTorusSpace (H c) ((v ^ (c * l * μ.card)).val • W)) ∧
          vacuumExpectation hW = evaluation n (r ^ 2) v (H 0) ∧
          ∀ c, MvPolynomial.IsRationalValue ![(r : ℂ), (v : ℂ)] (x c)
            ((v ^ (c * (m + l) * μ.card)).val * vacuumExpectation hW) := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  obtain ⟨w, rfl, rfl⟩ : ∃ w : FreeGroup (Fin 2), (modularImage w).1 0 0 = m ∧
      (modularImage w).1 1 0 = l := (exists_sigma_minus_word_column hml).imp' _ fun _ h => h
  refine ⟨exists_isTorusBasis hL, fun B P b hb => ⟨fun μ => mem_of_rectangle hL hb,
    fun hβ μ => rectangle_of_mem hL hb hβ, exists_torus_representation hL hr hb,
    fun μ hn hk => ?_⟩⟩
  -- the Macdonald polynomial of `μ` at the level, as the value of the generic one
  obtain ⟨Q, hQ, hpe, -⟩ :=
    exists_isMacdonaldSpecialization hL hn (hk.trans (Nat.le_add_left k (μ.rowLen n)))
  obtain ⟨R, V, G, hR, hV, hG, hv⟩ := id hQ
  have hQs := mem_symmetricLaurent.2 hpe.1
  have hunique : ∀ Q', IsMacdonaldSpecialization r v μ Q' ↔ Q' = Q := fun Q' =>
    ⟨fun hQ' => by
      ext a
      exact (hQ'.isRationalValue_coeff hR hV hG a).unique (hv a), fun h => h ▸ hQ⟩
  have hQd : Q ∈ degreePart ℂ n μ.card := mem_degreePart_of_coeff fun a ha => by
    have hGa : G.coeff a ≠ 0 := fun h => ha <| (hv a).unique <| by
      rw [h]
      exact MvPolynomial.isRationalValue_zero _
    rw [(hG.triangular a hGa).2.2, partialSum, YoungDiagram.card_eq_sum hG.length_le, Nat.cast_sum]
  -- its element and its operator
  obtain ⟨e, he, h1, -, -, hact⟩ :=
    exists_spherical_unit (r := r) fun j hj => geom_sum_ne_zero hL hj
  obtain ⟨E, hE⟩ := hL.exists_pointEigenvectors
  obtain ⟨W, hW⟩ := exists_actsOnTorusSpace hL.beta_pos hL.lt_order hL.isPrimitiveRoot_sq
    hL.sq_root hE (tauWord_mem_finiteHeckeCentralizer w
      (ofLaurent_mem_finiteHeckeCentralizer (r := r) (v := v) hQs))
  have hK := (isKnotOperator_iff_actsOnTorusSpace hL hr hb hunique hQs w).2 hW
  have hWe : ActsOnTorusSpace (tauWord n r v w (ofLaurent Q) * e) W := fun f => by
    obtain ⟨g, hg, hWg⟩ := hW f
    exact ⟨g, by rw [map_mul, Module.End.mul_apply, hact f f.2, hg], hWg⟩
  have hval : evaluation n (r ^ 2) v (tauWord n r v w (ofLaurent Q) * e) =
      evaluation n (r ^ 2) v (tauWord n r v w (ofLaurent Q)) :=
    congrArg (evalRho v) (polynomialRep_mul_unit hact _)
  have hR' := hR ▸ MvPolynomial.isRationalValue_X ![(r : ℂ), (v : ℂ)] 0
  have hV' := hV ▸ MvPolynomial.isRationalValue_X ![(r : ℂ), (v : ℂ)] 1
  refine ⟨Q, _, W, hK, _, hunique,
    fun c H' => isTorusKnotElement_iff_smul hQs hQd ⟨he, h1⟩ ⟨rfl, rfl⟩ H' c, fun W' => ?_,
    fun c y => isDAHASuperpolynomial_iff_evaluation hR hV hG ⟨rfl, rfl⟩ y c, fun c f => ?_,
    (vacuumExpectation_eq_evaluation hL hb hK hWe).trans (by simp), fun c => ?_⟩
  · rw [isKnotOperator_iff_actsOnTorusSpace hL hr hb hunique hQs]
    exact ⟨fun h => actsOnTorusSpace_unique h hW, fun h => h ▸ hW⟩
  · obtain ⟨g, hg, hWg⟩ := hWe f
    exact ⟨(v ^ (c * (modularImage w).1 1 0 * μ.card)).val • g, by
      rw [map_smul, LinearMap.smul_apply, ← hg]; rfl, by rw [LinearMap.smul_apply, hWg]; rfl⟩
  · rw [vacuumExpectation_eq_evaluation hL hb hK hWe, hval, Units.val_zpow_eq_zpow_val,
      Units.val_zpow_eq_zpow_val]
    exact (hV'.zpow v.ne_zero _).mul (isRationalValue_evaluation_tauWord hR' hV' hv w)

end FurtherTheorems.RefinedTorusKnots

end
