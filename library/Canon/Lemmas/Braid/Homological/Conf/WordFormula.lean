import Canon.Lemmas.Braid.Homological.Conf.LiftAction
import Canon.Lemmas.Braid.Homological.Conf.PlatAssembly
import Canon.Lemmas.LinkPoly.PlatFunctionalsLaurent

/-!
# The Jones polynomial from the lift of a word in the half twists

For `2n` standard punctures and a class on which the functionals of the rays take the values of
the torus of figure eights, the pairing of the segments between the punctures of the pairs, at
`q = x^4` and `t = -x^(-4)`, with the image of the class under the lift of a word gives the Jones
polynomial of the plat closure.

## Main results

* `Braid.Config.mul_jones_eq_specialise_pairing`: the formula.
-/

open CategoryTheory Set Metric Function AlgebraicTopology UnorderedConfigurationSpace
open LaurentPolynomial (eval₂ isUnit_T C)

namespace Braid.Config

variable {n : ℕ}

/-- **The formula for a word.** -/
theorem mul_jones_eq_specialise_pairing (hn : 1 ≤ n)
    (ε : relativeHomology ℤ (univ : Set (Fin n → ℝ)) ({0}ᶜ : Set (Fin n → ℝ)) (subset_univ _) n
      →ₗ[ℤ] ℤ)
    {x₀ : LogCover.Total (funs (P := standardPunctures (2 * n)) (n := n))}
    {w₀ : Tuples (standardPunctures (2 * n)) n}
    (hw₀ : ∀ i, ‖point w₀ i‖ = 1) (hx₀ : LogCover.proj x₀ = mk w₀)
    (y : (singularChainComplexB ℤ
      (LogCover.Total (funs (P := standardPunctures (2 * n)) (n := n)))).homology n)
    (hy : ∀ J : Finset (Fin (2 * n)), J.card = n →
      rayFunctional (isUnit_T (R := ℤ) 4).unit ε J y = ∏ j : Fin n,
        if (⟨2 * (j : ℕ), by omega⟩ : Fin (2 * n)) ∈ J then
          (if (⟨2 * (j : ℕ) + 1, by omega⟩ : Fin (2 * n)) ∈ J then 0
            else -LaurentPolynomial.T 4)
        else if (⟨2 * (j : ℕ) + 1, by omega⟩ : Fin (2 * n)) ∈ J then 1 else 0)
    (w : List (Fin (2 * n - 1) × Bool)) (o : (platClosure n w).Orientation)
    (F : C(LogCover.Total (funs (P := standardPunctures (2 * n)) (n := n)),
      LogCover.Total (funs (P := standardPunctures (2 * n)) (n := n))))
    (hFp : ∀ x, LogCover.proj (F x) = mapFun
      (w.map fun x => if x.2 then halfTwist (2 * n) x.1 else (halfTwist (2 * n) x.1)⁻¹).prod
        (LogCover.proj x))
    (hFd : ∀ a x, F (LogCover.deck a x) = LogCover.deck a (F x)) (hF0 : F x₀ = x₀) :
    (-LaurentPolynomial.T 2 - LaurentPolynomial.T (-2)) *
        eval₂ (Int.castRingHom (LaurentPolynomial ℤ)) (isUnit_T 2).unit
          (LinkPoly.jones (platClosure n w) o) =
      C (((-1 : ℤˣ) ^ (platClosure n w).writhe o : ℤˣ) : ℤ) *
        LaurentPolynomial.T (3 * (platClosure n w).writhe o -
          ((w.map fun x => if x.2 then (1 : ℤ) else -1).sum + 2 * (n : ℤ))) *
        specialise (isUnit_T (R := ℤ) 4).unit
          ((edgeSlots n).toSlotData.chart.pairing ℤ ε
            (edgeSlots n).toSlotData.translatesLocallyFinite
            ((coverMap ℤ F).hom y)) := by
  obtain ⟨ρ, hρ⟩ := exists_liftAction ℤ n hw₀ hx₀
  choose L hLc hLp hLd hL0 using fun i : Fin (2 * n - 1) => exists_lift (halfTwist (2 * n) i)
    (x₀ := x₀) (by rw [hx₀, mapFun_of_norm_eq_one _ w₀ hw₀])
  let σ : Fin (2 * n - 1) → Equiv.Perm ((singularChainComplexB ℤ
      (LogCover.Total (funs (P := standardPunctures (2 * n)) (n := n)))).homology n) :=
    fun i => ρ (halfTwist (2 * n) i)
  have hex := exchangeRules_rayFunctional ε (isUnit_T (R := ℤ) 4).unit id σ
    (fun i => ⟨L i, hLc i⟩) (fun i => ⟨hLp i, hLd i, x₀, w₀, hw₀, hx₀, hL0 i⟩)
    (fun i z => hρ _ ⟨L i, hLc i⟩ (hLp i) (hLd i) (hL0 i) z)
  rw [IsUnit.unit_spec] at hex
  rw [LinkPoly.mul_jones_eq_T_mul_altSum hex hn hy w o,
    specialise_pairing_edgeSlots ε, ← hρ _ F hFp hFd hF0 y, map_list_prod, List.map_map]
  congr 3
  refine congrArg List.prod (List.map_congr_left fun x _ => ?_)
  obtain ⟨i, b⟩ := x
  cases b
  · exact (map_inv ρ _).symm
  · rfl

end Braid.Config
