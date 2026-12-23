/-
Words in σ and τ₋, and the Macdonald polynomials as eigenvectors of σ(f(X)).
-/
import Canon.DAHA.TypeA.EvaluationPairing
import Canon.DAHA.TypeA.Macdonald
import Canon.Lemmas.DAHA.TypeA.Stable.IntegralData
import Canon.Lemmas.DAHA.TypeA.Stable.SymmetricWords
import Canon.Lemmas.DAHA.TypeA.Stable.Triangular

/-!
# The automorphism `σ = τ₊ τ₋⁻¹ τ₊`

By the braid relation every word in `τ₊`, `τ₋` acts as one in `σ`, `τ₋` with the same matrix, and
`σ(f(X))` multiplies the Macdonald polynomial of `μ` by `f(q^μ t^ρ)`.

## Main results

* `DAHA.TypeA.exists_sigma_minus_word`: words in `σ`, `τ₋` suffice.
* `DAHA.TypeA.exists_sigma_minus_word_column`: one for every coprime first column.
* `DAHA.TypeA.polynomialRep_sigma_macdonald`: the eigenvalues of `σ(f(X))`.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ}

/-- The action of a word is that with the scalars of `q = r²`. -/
theorem tauWord_eq_scalarTauWord (n : ℕ) (r v : Kˣ) :
    tauWord n r v = scalarTauWord n (r ^ 2) 1 v r :=
  rfl

/-- **Words in `σ` and `τ₋` suffice**: every word has one with the same matrix and action. -/
theorem exists_sigma_minus_word (g : FreeGroup (Fin 2)) :
    ∃ h : FreeGroup (Fin 2),
      modularImage (FreeGroup.lift ![sigmaWord, FreeGroup.of 1] h) = modularImage g ∧
      ∀ (K : Type*) [Field K] (n : ℕ) (r v : Kˣ),
        tauWord n r v (FreeGroup.lift ![sigmaWord, FreeGroup.of 1] h) = tauWord n r v g := by
  set φ := FreeGroup.lift ![FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of (1 : Fin 2),
    FreeGroup.of 1]
  set word := FreeGroup.lift ![sigmaWord, FreeGroup.of (1 : Fin 2)]
  refine ⟨φ g, DFunLike.congr_fun (FreeGroup.ext_hom ((modularImage.comp word).comp φ) _
    fun j => ?_) g, fun K _ n r v => DFunLike.congr_fun (FreeGroup.ext_hom
      (((tauWord n r v).comp word).comp φ) _ fun j => ?_) g⟩
  · fin_cases j <;>
      simp [φ, word, modularImage, sigmaWord]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [coe_upperLetter, coe_lowerLetter, Matrix.mul_apply,
        Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Fin.sum_univ_two]
  · fin_cases j <;> simp [φ, word, sigmaWord, tauWord]
    have h := scalarTauWord_braid n (r ^ 2) 1 v r
    show tauMinus r * (plusEquiv r⁻¹ * (minusEquiv r)⁻¹ * plusEquiv r⁻¹) * minusEquiv r =
      plusEquiv r⁻¹
    rw [h]
    show minusEquiv r * _ * _ = _
    group

/-- Every coprime pair is the first column of a word in `σ` and `τ₋`. -/
theorem exists_sigma_minus_word_column {m l : ℤ} (h : IsCoprime m l) :
    ∃ g : FreeGroup (Fin 2),
      (modularImage (FreeGroup.lift ![sigmaWord, FreeGroup.of 1] g)).1 0 0 = m ∧
      (modularImage (FreeGroup.lift ![sigmaWord, FreeGroup.of 1] g)).1 1 0 = l := by
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨g, hg⟩ := modularImage_surjective
    ⟨!![m, -b; l, a], by rw [Matrix.det_fin_two]; simp; linear_combination hab⟩
  obtain ⟨g', hg', -⟩ := exists_sigma_minus_word.{0} g
  exact ⟨g', by rw [hg', hg]; simp, by rw [hg', hg]; simp⟩

/-- The coordinates of the spectral point. -/
@[simp]
theorem evalSpectrum_mon_eps (q t : Kˣ) (μ : YoungDiagram) (j : Fin (n + 1)) :
    evalSpectrum n q t μ (mon (eps j)) = ((q ^ μ.rowLen j * t ^ (n - j : ℕ) : Kˣ) : K) := by
  rw [evalSpectrum, mon, AddMonoidAlgebra.lift_single, one_smul]
  refine congrArg Units.val ((Finset.prod_eq_single j (fun i _ h => ?_) (by simp)).trans ?_) <;>
    simp_all [eps]

/-- The scaling of a variable. -/
@[simp]
theorem degreeScale_mon_eps (e : Kˣ) (j : Fin (n + 1)) :
    degreeScale e (mon (eps j) : Laurent K n) = (e : K) • mon (eps j) := by
  simp [degreeScale, degreeScaleHom, mon, eps, AddMonoidAlgebra.smul_single]

/-- The coefficients after `X_i ↦ e X_i`. -/
theorem coeff_degreeScale (e : Kˣ) (f : Laurent K n) (a : Exponent n) :
    (degreeScale e f).coeff a = ((e ^ ∑ j, a j : Kˣ) : K) * f.coeff a := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, mul_add]
  | single b c =>
    show (degreeScaleHom e (AddMonoidAlgebra.single b c)).coeff a = _
    by_cases h : b = a
    · subst h
      simp [degreeScaleHom, AddMonoidAlgebra.smul_single, mul_comm c]
    · simp [degreeScaleHom, AddMonoidAlgebra.smul_single, h]

/-- If `g(X) = f(e X)` in terms of coefficients, then `g(e⁻¹ X) = f(X)`. -/
theorem degreeScale_inv_of_coeff {e : Kˣ} {f g : Laurent K n}
    (h : ∀ a, g.coeff a = ((e ^ ∑ j, a j : Kˣ) : K) * f.coeff a) : degreeScale e⁻¹ g = f := by
  ext a
  rw [coeff_degreeScale, h, ← mul_assoc, ← Units.val_mul, ← mul_zpow, inv_mul_cancel, one_zpow,
    Units.val_one, one_mul]

/-- The spectral value at inverted variables is the value at `q^μ t^ρ` with `ρ` centred. -/
theorem spectralEval_invertVars (r v : Kˣ) (μ : YoungDiagram) (f : Laurent K n) :
    spectralEval (r ^ 2) v μ.rowLen (invertVars f) =
      evalSpectrum n (r ^ 2) (v ^ 2) μ (degreeScale (v ^ n)⁻¹ f) := by
  refine AlgHom.congr_fun (φ₁ := (spectralEval (r ^ 2) v μ.rowLen).comp invertVars.toAlgHom)
    (φ₂ := (evalSpectrum n (r ^ 2) (v ^ 2) μ).comp (degreeScale (v ^ n)⁻¹).toAlgHom)
    (laurent_algHom_ext fun j => ?_) f
  show spectralEval (r ^ 2) v μ.rowLen (invertVars (mon (eps j))) =
    evalSpectrum n (r ^ 2) (v ^ 2) μ (degreeScale (v ^ n)⁻¹ (mon (eps j)))
  have hv : v ^ ((n : ℤ) - 2 * j) = (v ^ n)⁻¹ * (v ^ 2) ^ (n - j : ℕ) := by
    rw [← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add]
    congr 1
    push_cast [Nat.le_of_lt_succ j.2]
    ring
  rw [invertVars_mon, spectralEval_mon, degreeScale_mon_eps, map_smul, evalSpectrum_mon_eps,
    smul_eq_mul, ← Units.val_mul, mul_left_comm, ← hv]
  simp [spectralScalar, rhoScalar, eps, Pi.single_apply]

/-- **`σ(f(X))` multiplies `P_μ` by `f(q^μ t^ρ)`** for symmetric `f`. -/
theorem polynomialRep_sigma_macdonald {r v : Kˣ} (hgen : IndependentParameters (r ^ 2) v)
    {μ : YoungDiagram} {G : Laurent K n} (hG : IsMacdonaldPolynomial (r ^ 2) v μ G)
    (f : symmetricLaurent K n) :
    scaledRep n (r ^ 2) 1 v (tauWord n r v sigmaWord (scaledOfLaurent (f : Laurent K n))) G =
      evalSpectrum n (r ^ 2) (v ^ 2) μ (degreeScale (v ^ n)⁻¹ (f : Laurent K n)) • G := by
  obtain ⟨D, -, -⟩ := exists_integral_macdonaldData (r := r) hgen
  have hn := hG.length_le
  rw [hG.unique hgen (D.isMacdonald μ n hn), tauWord_eq_scalarTauWord,
    scalarTauWord_sigma_ofLaurent (by rw [mul_one, sq]), D.eigen μ n hn _
      (simpleSwap_invertVars fun i => ((Algebra.mem_iInf.1 f.2) i :)), spectralEval_invertVars]

end DAHA.TypeA
