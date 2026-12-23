/-
Symmetric functions of the elements `Y_j` multiply the Macdonald polynomials by scalars.
-/
import Canon.Lemmas.DAHA.TypeA.SigmaWord

/-!
# Symmetric functions of `Y` on the Macdonald polynomials

The elements `Y_j` of Gorsky and Neguț are `t^((N - 1)/2)` times the inverses of Cherednik's.  A
symmetric function `f` of them multiplies the Macdonald polynomial of `μ` by `f(q^μ t^(ρ_N))`.

## Main results

* `DAHA.TypeA.polynomialRep_apply_macdonald`: the eigenvalues.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {r v : Kˣ}

/-- **The eigenvalues of `f(Y)`** for symmetric `f`, where `Φ` substitutes the elements
`Y_j = t^((N - 1)/2) y_j⁻¹` for the variables. -/
theorem polynomialRep_apply_macdonald (hgen : IndependentParameters (r ^ 2) v)
    {Φ : Laurent K n →ₐ[K] Algebra n (r ^ 2) v}
    (hΦ : ∀ j : Fin (n + 1),
      Φ (mon (eps j)) = (v : K) ^ n • (((y j)⁻¹ : (Algebra n (r ^ 2) v)ˣ) : Algebra n (r ^ 2) v))
    {μ : YoungDiagram} {P : Laurent K n} (hP : IsMacdonaldPolynomial (r ^ 2) v μ P)
    (f : symmetricLaurent K n) :
    polynomialRep n (r ^ 2) v (Φ f) P = evalSpectrum n (r ^ 2) (v ^ 2) μ f • P := by
  obtain ⟨D, -, -⟩ := exists_integral_macdonaldData (r := r) hgen
  have hs (i : Fin n) : simpleSwap i (degreeScale (v ^ n) (f : Laurent K n)) =
      degreeScale (v ^ n) (f : Laurent K n) := by
    refine (AlgHom.congr_fun (φ₁ := (simpleSwap i).toAlgHom.comp (degreeScale (v ^ n)).toAlgHom)
      (φ₂ := (degreeScale (v ^ n)).toAlgHom.comp (simpleSwap i).toAlgHom)
      (laurent_algHom_ext fun j => ?_) (f : Laurent K n)).trans
        (congrArg (degreeScale (v ^ n)) ((Algebra.mem_iInf.1 f.2) i :))
    show simpleSwap i (degreeScale _ (mon (eps j))) = degreeScale _ (simpleSwap i (mon (eps j)))
    rw [degreeScale_mon_eps, map_smul, simpleSwap_mon, swapExponent_eps, degreeScale_mon_eps]
  have hf : Φ f = yLaurent (e := 1) (invertVars (degreeScale (v ^ n) (f : Laurent K n))) := by
    refine AlgHom.congr_fun (φ₂ := yLaurent.comp (invertVars.toAlgHom.comp
      (degreeScale (v ^ n)).toAlgHom)) (laurent_algHom_ext fun j => ?_) (f : Laurent K n)
    show Φ (mon (eps j)) = yLaurent (invertVars (degreeScale (v ^ n) (mon (eps j))))
    rw [hΦ, degreeScale_mon_eps, map_smul, map_smul,
      algHom_invertVars_mon_eps _ (yLaurent_mon_eps j), Units.val_pow_eq_pow_val]
  rw [hf, hP.unique hgen (D.isMacdonald μ n hP.length_le)]
  refine (D.eigen μ n hP.length_le _ (simpleSwap_invertVars hs)).trans ?_
  rw [spectralEval_invertVars]
  congr 2
  refine AlgHom.congr_fun (φ₁ := (degreeScale (v ^ n)⁻¹).toAlgHom.comp
    (degreeScale (v ^ n)).toAlgHom) (φ₂ := AlgHom.id K _) (laurent_algHom_ext fun j => ?_)
      (f : Laurent K n)
  show degreeScale _ (degreeScale _ _) = _
  simp [smul_smul]

end DAHA.TypeA
