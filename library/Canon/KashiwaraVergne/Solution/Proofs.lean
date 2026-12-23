import Canon.KashiwaraVergne.Solution.Statements
import Canon.Lemmas.KashiwaraVergne.Associator
import Canon.Lemmas.KashiwaraVergne.Descent
import Canon.Lemmas.KashiwaraVergne.SolutionOfAssociator
import Canon.Lemmas.KashiwaraVergne.TAutExp
import Canon.Lemmas.KZAssociator.Drinfeld

/-!
# Existence of symmetric solutions of the Kashiwara–Vergne problem: proof

The theorem of Alekseev and Torossian: every Drinfeld associator gives a symmetric solution of
the generalized Kashiwara–Vergne problem, and symmetric solutions exist over every field of
characteristic zero. The first part is `KV.exists_solution_of_isDrinfeldAssociator`, the steps
of the source being proved in the lemma files `Canon.Lemmas.KashiwaraVergne.AssociatorTder` (a
Drinfeld associator is the exponential of a special tangential derivation),
`PentagonInduction` (Theorem 7.1), `KVFirstEquation` and `SolutionOfPentagon`
(Proposition 7.4) and `Symmetry` (Propositions 8.5 and 9.2). For the second part, the
Knizhnik–Zamolodchikov associator gives a symmetric solution over the complex numbers, and
`Canon.Lemmas.KashiwaraVergne.Descent` brings it down to every field of characteristic zero.
`Canon.Lemmas.KashiwaraVergne.TAutExp` turns the derivations into elements of `TAut_2`.
-/

namespace KV

/-- **Existence of symmetric Kashiwara–Vergne solutions** (Alekseev–Torossian), proved. Let `K`
be a field of characteristic zero. Every Drinfeld associator `Φ` with coefficients in `K` gives
rise to a symmetric solution of the generalized Kashiwara–Vergne problem: there are a tangential
automorphism `F` in the group `TAut_2`, the exponential `F = exp u` of a tangential derivation
`u` in two variables, and a power series `a` such that `F` satisfies
`(F^{12,3})⁻¹ (F^{1,2})⁻¹ F^{2,3} F^{1,23} = Φ(t^{1,2}, t^{2,3})`, the
automorphism `F` solves the generalized Kashiwara–Vergne problem, the series `a` is a Duflo
function of `F`, and `τ(F) = F`. In particular, a symmetric solution of the generalized
Kashiwara–Vergne problem exists.

Route: the source proves its Theorem 9.2 from four results. (1) A Drinfeld associator is an
associator with values in the source's group KV₃ whose term of degree two has π = 1 / 8
(Propositions 3.3 and 9.1): here `KV.exists_tder_assocAut`. (2) Theorem 7.1: here
`KV.exists_pentagonSolution_eq`, which rests on the cohomology of `tder` (Theorem 3.1:
`KV.exists_dTwo_eq`, `KV.eq_zero_of_dTwo_eq_zero`). (3) Proposition 7.4: here
`KV.tanExp_apply_add_eq_ch` and `KV.exists_isDufloFunction`, which rest on Propositions 2.1
and 2.2 (`KV.eq_ch_of_assoc`, `KV.exists_duflo_of_cocycle`) and on the cocycle property of `j`
(`KV.jac_of_tanExp_eq_mul`); the series of Proposition 2.2 is taken without its terms of degree
`0` and `1`, which do not change the class (`KV.tr.mk_duflo_sub_terms`), so that it is the Duflo
function of the source, in `s² K[[s]]`. (4) Proposition 9.2: here `KV.tau_tanExp_eq`, from
Proposition 8.5 (`KV.pentagonSolution_tauTuple_mul`) and Proposition 7.2
(`KV.eq_of_pentagonSolution_eq`). The
four are assembled in `KV.exists_solution_of_isDrinfeldAssociator`. Departure: for the
existence of a symmetric solution the source cites Drinfeld's theorem that associators exist
over the rationals (its Theorem 9.1). Here the Knizhnik–Zamolodchikov associator, a Drinfeld
associator with complex coefficients (`Associator.isDrinfeldAssociator_phi`, carried to the
conventions of `KV.IsDrinfeldAssociator` by `KV.isDrinfeldAssociator_subst_swap_smul`), gives a
symmetric solution over the complex numbers, and `KV.exists_symmetric_solution_of_complex`
brings it down to the rationals, degree by degree, and from there to every field of
characteristic zero; the descent uses that the solutions form a torsor (Theorem 5.1 and
Proposition 8.7 of the source: `KV.isSolution_bch_of_special`). -/
theorem exists_symmetric_solution_proved {K : Type*} [Field K] [CharZero K] :
    (∀ Φ : Ass K (Fin 2), IsDrinfeldAssociator Φ →
      ∃ (F : TAut K 2) (u : tder K 2) (a : PowerSeries K),
        (∀ f : lie K (Fin 2),
          ((F : (lie K (Fin 2) ≃ₗ[K] lie K (Fin 2))ᵐᵒᵖ).unop f : Ass K (Fin 2)) =
            tanExp (u : Fin 2 → Ass K (Fin 2)) f) ∧
        pentagonSolution (u : Fin 2 → Ass K (Fin 2)) = assocAut Φ 0 1 2 ∧ IsSolution u ∧
          IsDufloFunction u a ∧
          tau (tanExp (u : Fin 2 → Ass K (Fin 2))) = tanExp (u : Fin 2 → Ass K (Fin 2))) ∧
      ∃ (F : TAut K 2) (u : tder K 2),
        (∀ f : lie K (Fin 2),
          ((F : (lie K (Fin 2) ≃ₗ[K] lie K (Fin 2))ᵐᵒᵖ).unop f : Ass K (Fin 2)) =
            tanExp (u : Fin 2 → Ass K (Fin 2)) f) ∧
        IsSolution u ∧
        tau (tanExp (u : Fin 2 → Ass K (Fin 2))) = tanExp (u : Fin 2 → Ass K (Fin 2)) := by
  refine ⟨fun Φ hΦ => ?_, ?_⟩
  · obtain ⟨u, a, h⟩ := exists_solution_of_isDrinfeldAssociator Φ hΦ
    obtain ⟨F, hF⟩ := exists_mem_TAut_eq_tanExp u
    exact ⟨F, u, a, hF, h⟩
  have hμ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hΦ := isDrinfeldAssociator_subst_swap_smul hμ Associator.isDrinfeldAssociator_phi
  obtain ⟨w, a, -, hs, -, ht⟩ := exists_solution_of_isDrinfeldAssociator _ hΦ
  obtain ⟨u, hu⟩ := exists_symmetric_solution_of_complex ⟨w, hs, ht⟩ K
  obtain ⟨F, hF⟩ := exists_mem_TAut_eq_tanExp u
  exact ⟨F, u, hF, hu⟩

end KV
