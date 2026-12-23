import Canon.Bridge.Proofs.Lescop.HasZeta
import Canon.Lescop.Formula

/-!
# `ζ` from a Laurent polynomial at exponentials

When a Laurent polynomial in variables named by the components takes at `x = exp u` the values of
the numerator of a closed braid over the last variable less its inverse, halving its exponents
gives the exponential sum of the Alexander–Conway function, and `ζ` is its mixed derivative up
to the sign `(-1) ^ (n - 1)`.

## Main result

* `Lescop.hasZeta_mixedDerivative`
-/

noncomputable section

open Complex

namespace Lescop

open Canon

variable {ι : Type*} {k : ℕ}

/-- Halved exponents, the variables renamed: the exponents of `x = t ^ (1 / 2)` as those of `t`. -/
def halveExponents (e : ι ≃ Fin k) (P : AddMonoidAlgebra ℤ (ι → ℤ)) :
    AddMonoidAlgebra ℤ (Fin k → ℚ) :=
  AddMonoidAlgebra.mapDomain (fun v j => (v (e.symm j) : ℚ) / 2) P

/-- The values of the sum with halved exponents. -/
theorem squaresHom_halveExponents [Fintype ι] (e : ι ≃ Fin k) (P : AddMonoidAlgebra ℤ (ι → ℤ))
    (w : Fin k → ℂ) :
    squaresHom w (halveExponents e P) =
      P.coeff.sum fun v c => (c : ℂ) * exp (∑ a, (v a : ℂ) * w (e a)) := by
  rw [squaresHom_apply, halveExponents, AddMonoidAlgebra.mapDomain,
    AddMonoidAlgebra.coeff_ofCoeff,
    Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => by push_cast; ring]
  refine Finsupp.sum_congr fun v _ => congrArg _ (congrArg exp ?_)
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv e.symm _ _ fun j => ?_
  simp
  ring

/-- The coefficient of the product of all the variables is the mixed derivative. -/
theorem expCoeff_halveExponents [Fintype ι] (e : ι ≃ Fin k) (P : AddMonoidAlgebra ℤ (ι → ℤ)) :
    expCoeff (halveExponents e P) (fun _ => 1) = mixedDerivative P := by
  rw [expCoeff, halveExponents, AddMonoidAlgebra.mapDomain, AddMonoidAlgebra.coeff_ofCoeff,
    Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => by push_cast; ring, mixedDerivative]
  refine Finsupp.sum_congr fun v _ => congrArg _ ?_
  exact Fintype.prod_equiv e.symm _ _ fun j => by simp

/-- **`ζ` from the values at exponentials.**  If a labelled closure of a word has `k ≥ 2`
components, named by `e`, and `P` at `x = exp u` times the difference of the last variable and its
inverse is the numerator of the word, then `ζ` is `(-1) ^ (k - 1)` times the mixed derivative
of `P`. -/
theorem hasZeta_mixedDerivative [Fintype ι] {M : Canon.Link} (hM : 2 ≤ M.numComponents)
    {φ : Fin M.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hφ : ∀ i, IsFraming (M.curve i) (φ i)} {n : ℕ} {w : BraidWord (n + 1)}
    {c : Fin (n + 1) → Fin M.numComponents}
    (hlab : BraidGroup.IsLabelledClosure (BraidGroup.ofWord w) ⟨M, φ, hφ⟩ c)
    (e : ι ≃ Fin M.numComponents) (P : AddMonoidAlgebra ℤ (ι → ℤ))
    (hP : ∀ u : ι → ℂ, (∀ a, exp (u a) ≠ exp (-u a)) →
      (P.coeff.sum fun v z => (z : ℂ) * exp (∑ a, (v a : ℂ) * u a)) *
          (exp (u (e.symm (c (Fin.last n)))) - exp (-u (e.symm (c (Fin.last n))))) =
        w.potentialNumerator fun p => u (e.symm (c p))) :
    M.HasZeta ((-1) ^ (M.numComponents - 1) * mixedDerivative P) := by
  have hne : M.numComponents ≠ 1 := by omega
  obtain ⟨f, hf⟩ := M.exists_isAlexanderConwayFunction (by omega)
  obtain ⟨p, -, -, rfl⟩ := hf.1.2
  have hp : p = halveExponents e P :=
    alexanderConwayValue_injective _ <| alexanderConwayValue_eq_of_forall fun w' hw' => by
      have h1 := hf.2 φ hφ n w c hlab w' (hw' _)
      have h2 := hP (w' ∘ e) fun a => hw' (e a)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h2
      rw [alexanderConwayValue_eq_squaresHom (halveExponents e P), if_neg hne, div_one,
        squaresHom_halveExponents]
      exact mul_right_cancel₀ (sub_ne_zero.2 (hw' _)) (h1.trans h2.symm)
  refine ⟨p, hf, ?_⟩
  rw [hp, linkZeta, if_neg (by simpa using hne), Finset.card_univ, Fintype.card_fin]
  simp [expCoeff_halveExponents]

end Lescop

end
