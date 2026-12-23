import Canon.KashiwaraVergne.Associator
import Canon.KashiwaraVergne.Solution
import Canon.KashiwaraVergne.TAut

/-!
# Existence of symmetric solutions of the Kashiwara–Vergne problem

The theorem of Alekseev and Torossian that every Drinfeld associator gives rise to a symmetric
solution of the generalized Kashiwara–Vergne problem, so that such solutions exist.
-/

namespace KV

/-- **Existence of symmetric Kashiwara–Vergne solutions** (Alekseev–Torossian). Let `K` be a
field of characteristic zero. Every Drinfeld associator `Φ` with coefficients in `K` gives rise
to a symmetric solution of the generalized Kashiwara–Vergne problem: there are a tangential
automorphism `F` in the group `TAut_2`, the exponential `F = exp u` of a tangential derivation
`u` in two variables, and a power series `a` such that `F` satisfies `(F^{12,3})⁻¹ (F^{1,2})⁻¹ F^{2,3} F^{1,23} = Φ(t^{1,2}, t^{2,3})`, the
automorphism `F` solves the generalized Kashiwara–Vergne problem, the series `a` is a Duflo
function of `F`, and `τ(F) = F`. In particular, a symmetric solution of the generalized
Kashiwara–Vergne problem exists.

Catalogue: qt-thm-existence-of-kashiwara-vergne-solutions
First proved or stated (we believe): Alekseev, Meinrenken (2006), On the Kashiwara–Vergne conjecture [original conjecture]; Alekseev, Torossian (2008), The Kashiwara-Vergne conjecture and Drinfeld's associators [form stated here]. -/
theorem exists_symmetric_solution {K : Type*} [Field K] [CharZero K] :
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
        tau (tanExp (u : Fin 2 → Ass K (Fin 2))) = tanExp (u : Fin 2 → Ass K (Fin 2)) :=
  sorry

end KV
