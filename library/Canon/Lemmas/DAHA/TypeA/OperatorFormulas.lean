/-
The Demazure–Lusztig operators and the spectral points by their formulas.
-/
import Canon.DAHA.TypeA.EvaluationPairing
import Canon.Lemmas.DAHA.TypeA.DemazureLusztig

/-!
# Operators and points given by formulas

The Demazure–Lusztig operator is the only map of Laurent polynomials with the formula of the
polynomial representation, its denominator cleared, and the evaluation at the spectral point of a
partition is the only homomorphism with the given values of the variables.

## Main results

* `DAHA.TypeA.eq_demazureLusztig_iff`
* `DAHA.TypeA.eq_evalSpectrum_iff`
-/

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ}

/-- `DAHA.TypeA.demazureLusztig v i` is the only map `T` of Laurent polynomials with
`T = v s_i + (v - v⁻¹) (s_i - 1) / (X_(i+1) / X_(i+2) - 1)`. -/
theorem eq_demazureLusztig_iff {v : Kˣ} {i : Fin n} {T : Laurent K n → Laurent K n} :
    T = demazureLusztig v i ↔ ∀ f, (mon (root i) - 1) * (T f - (v : K) • simpleSwap i f) =
      ((v : K) - ↑v⁻¹) • (simpleSwap i f - f) := by
  have hf (f : Laurent K n) : (mon (root i) - 1) * (demazureLusztig v i f -
      (v : K) • simpleSwap i f) = ((v : K) - ↑v⁻¹) • (simpleSwap i f - f) := by
    rw [mul_sub, demazureLusztig_spec, mul_smul_comm, add_sub_cancel_left]
  refine ⟨fun h f => h ▸ hf f, fun h => funext fun f => ?_⟩
  exact sub_left_injective (mul_left_cancel₀ (mon_sub_one_ne_zero (root_ne_zero i))
    ((h f).trans (hf f).symm))

/-- `DAHA.TypeA.evalSpectrum n q t μ` is the only homomorphism that sends the `j`-th variable,
counted from `1`, to `q ^ μ_j t ^ (N - j)`. -/
theorem eq_evalSpectrum_iff {q t : Kˣ} {μ : YoungDiagram} {φ : Laurent K n →ₐ[K] K} :
    φ = evalSpectrum n q t μ ↔
      ∀ j : Fin (n + 1), φ (mon (eps j)) = (q : K) ^ μ.rowLen j * (t : K) ^ (n - j : ℕ) := by
  have hj (j : Fin (n + 1)) : evalSpectrum n q t μ (mon (eps j)) =
      (q : K) ^ μ.rowLen j * (t : K) ^ (n - j : ℕ) := by
    rw [evalSpectrum, mon, AddMonoidAlgebra.lift_single, one_smul]
    simp [eps, Pi.single_apply, Finset.prod_ite_eq']
  refine ⟨fun h j => h ▸ hj j, fun h =>
    AddMonoidAlgebra.algHom_ext (fun a => ?_) (Subsingleton.elim _ _)⟩
  exact DFunLike.congr_fun (AddMonoidHom.functions_ext' _
    (MonoidHom.toAdditiveRight (φ.toMonoidHom.comp (AddMonoidAlgebra.of K (Exponent n))))
    (MonoidHom.toAdditiveRight
      ((evalSpectrum n q t μ).toMonoidHom.comp (AddMonoidAlgebra.of K (Exponent n))))
    fun j => AddMonoidHom.ext_int ((h j).trans (hj j).symm)) a

end DAHA.TypeA
