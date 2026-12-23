import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform

/-!
# The Eisenstein series of weight two for `Γ₀(N)`

The series `E₂(τ) - N E₂(N τ)` is holomorphic, invariant in weight two under the integral matrices
of determinant `±1` with lower left entry divisible by `N`, and has constant term `1 - N`.

## Main results

* `ComplementaryLemmas.eisensteinTwo_slash_int`: the invariance.
* `ComplementaryLemmas.integral_eisensteinTwo`: the mean value over a period is `1 - N`.
-/

open EisensteinSeries ModularForm UpperHalfPlane
open scoped MatrixGroups ComplexConjugate Manifold

noncomputable section

namespace ComplementaryLemmas

/-- The series `E₂` is invariant under `τ ↦ -conj τ`. -/
theorem E2_slash_J : E2 ∣[(2 : ℤ)] J = E2 := by
  ext τ
  have h : ∀ n : ℕ, conj (Complex.exp (2 * Real.pi * Complex.I * (J • τ : ℍ)) ^ n) =
      Complex.exp (2 * Real.pi * Complex.I * τ) ^ n := fun n => by
    rw [map_pow, ← Complex.exp_conj, coe_J_smul]
    simp [Complex.conj_ofNat]
  rw [slash_apply, sigma_J, denom_J, E2_eq_tsum_cexp, E2_eq_tsum_cexp]
  change conj _ * _ * _ = _
  rw [map_sub, map_one, map_mul, Complex.conj_tsum]
  simp [h, Complex.conj_ofNat]

variable (N : ℕ) [NeZero N]

/-- The matrix `(N, 0; 0, 1)`. -/
def levelMatrix : GL (Fin 2) ℝ :=
  .mkOfDetNeZero !![(N : ℝ), 0; 0, 1] (by simp [NeZero.ne])

/-- The determinant of the matrix `(N, 0; 0, 1)`. -/
theorem det_levelMatrix : (levelMatrix N).det.val = N := by
  simp [levelMatrix]

/-- The matrix `(N, 0; 0, 1)` acts by multiplication by `N`. -/
theorem coe_levelMatrix_smul (τ : ℍ) : ((levelMatrix N • τ : ℍ) : ℂ) = N * τ := by
  rw [coe_smul_of_det_pos (by rw [det_levelMatrix]; exact mod_cast NeZero.pos N)]
  simp [levelMatrix, num, denom]

/-- The matrix `(N, 0; 0, 1)` acts on scalars by the identity. -/
theorem sigma_levelMatrix (z : ℂ) : σ (levelMatrix N) z = z := by
  rw [σ, det_levelMatrix, if_pos (by exact mod_cast NeZero.pos N)]
  rfl

/-- The action of the matrix `(N, 0; 0, 1)` in weight two. -/
theorem slash_levelMatrix (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[(2 : ℤ)] levelMatrix N) τ = N * f (levelMatrix N • τ) := by
  have h : denom (levelMatrix N) τ = 1 := by simp [levelMatrix, denom]
  rw [slash_apply, h, det_levelMatrix, sigma_levelMatrix]
  simp [mul_comm]

/-- The series `E₂(τ) - N E₂(N τ)`. -/
def eisensteinTwo : ℍ → ℂ := E2 - E2 ∣[(2 : ℤ)] levelMatrix N

/-- The series `E₂(τ) - N E₂(N τ)` is holomorphic. -/
theorem mdifferentiable_eisensteinTwo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (eisensteinTwo N) :=
  E2_mdifferentiable.sub (E2_mdifferentiable.slash 2 (levelMatrix N))

/-- The series `E₂(τ) - N E₂(N τ)` is invariant under `τ ↦ -conj τ`. -/
theorem eisensteinTwo_slash_J : eisensteinTwo N ∣[(2 : ℤ)] J = eisensteinTwo N := by
  have h : levelMatrix N * J = J * levelMatrix N := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [levelMatrix, Matrix.mul_apply]
  rw [eisensteinTwo, sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash,
    ← SlashAction.slash_mul, h, SlashAction.slash_mul, E2_slash_J]

/-- The series `E₂(τ) - N E₂(N τ)` is a form of weight two for `Γ₀(N)`. -/
theorem eisensteinTwo_slash {γ : SL(2, ℤ)} (hγ : (N : ℤ) ∣ γ 1 0) :
    eisensteinTwo N ∣[(2 : ℤ)] γ = eisensteinTwo N := by
  obtain ⟨c, hc⟩ := hγ
  obtain ⟨δ, h00, h01, h10, h11⟩ : ∃ δ : SL(2, ℤ),
      δ 0 0 = γ 0 0 ∧ δ 0 1 = N * γ 0 1 ∧ δ 1 0 = c ∧ δ 1 1 = γ 1 1 := by
    have h := γ.det_coe
    rw [Matrix.det_fin_two, hc] at h
    refine ⟨⟨!![γ 0 0, N * γ 0 1; c, γ 1 1], ?_⟩, rfl, rfl, rfl, rfl⟩
    rw [Matrix.det_fin_two_of]
    linarith
  have h1 : levelMatrix N * (γ : GL (Fin 2) ℝ) = (δ : GL (Fin 2) ℝ) * levelMatrix N := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [levelMatrix, Matrix.mul_apply, h00, h01, h10, h11, hc, mul_comm]
  have h2 : D2 δ ∣[(2 : ℤ)] levelMatrix N = D2 γ := by
    ext τ
    have h3 : (c : ℂ) * (N * τ) + γ 1 1 = γ 1 0 * τ + γ 1 1 := by
      rw [hc]
      push_cast
      ring
    rw [slash_levelMatrix]
    change N * (2 * Real.pi * Complex.I * δ 1 0 / denom δ (levelMatrix N • τ : ℍ)) =
      2 * Real.pi * Complex.I * γ 1 0 / denom γ τ
    rw [ModularGroup.denom_apply, ModularGroup.denom_apply, coe_levelMatrix_smul, h10, h11, h3, hc]
    push_cast
    ring
  have h3 : (E2 - (1 / (2 * riemannZeta 2)) • D2 δ) ∣[(2 : ℤ)] levelMatrix N =
      E2 ∣[(2 : ℤ)] levelMatrix N - (1 / (2 * riemannZeta 2)) • D2 γ := by
    rw [sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash, smul_slash, h2,
      sigma_levelMatrix, sub_eq_add_neg]
  rw [eisensteinTwo, sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash, E2_slash_action,
    SL_slash, ← SlashAction.slash_mul, h1, SlashAction.slash_mul, ← SL_slash, E2_slash_action, h3]
  abel

/-- The series `E₂(τ) - N E₂(N τ)` is invariant in weight two under the integral matrices of
determinant `±1` with lower left entry divisible by `N`. -/
theorem eisensteinTwo_slash_int {g : GL (Fin 2) ℝ} {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : A.map (Int.cast : ℤ → ℝ) = g) (hd : A.det = 1 ∨ A.det = -1) (hN : (N : ℤ) ∣ A 1 0) :
    eisensteinTwo N ∣[(2 : ℤ)] g = eisensteinTwo N := by
  have hg : ∀ i j, g i j = A i j := fun i j => (congrFun (congrFun hA i) j).symm
  rcases hd with hd | hd
  · obtain ⟨δ, hδ⟩ : ∃ δ : SL(2, ℤ), ∀ i j, δ i j = A i j := ⟨⟨A, hd⟩, fun _ _ => rfl⟩
    have h : g = (δ : GL (Fin 2) ℝ) := by
      ext i j
      simp [hg, hδ]
    rw [h, ← SL_slash]
    exact eisensteinTwo_slash N (by rwa [hδ])
  · obtain ⟨δ, h0, h1⟩ : ∃ δ : SL(2, ℤ), (∀ j, δ 0 j = -A 0 j) ∧ ∀ j, δ 1 j = A 1 j := by
      rw [Matrix.det_fin_two] at hd
      refine ⟨⟨!![-A 0 0, -A 0 1; A 1 0, A 1 1], ?_⟩, fun j => ?_, fun j => ?_⟩
      · rw [Matrix.det_fin_two_of]
        linarith
      · fin_cases j <;> rfl
      · fin_cases j <;> rfl
    have h : g = J * (δ : GL (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> simp [hg, Matrix.mul_apply, h0, h1]
    rw [h, SlashAction.slash_mul, eisensteinTwo_slash_J, ← SL_slash]
    exact eisensteinTwo_slash N (by rwa [h1])

/-- The series `E₂` has period one. -/
theorem periodic_E2 : Function.Periodic (E2 ∘ ofComplex) (1 : ℂ) := by
  intro w
  by_cases hw : 0 < w.im
  · have hw' : 0 < (w + 1).im := by simpa using hw
    have h : Complex.exp (2 * Real.pi * Complex.I * (w + 1)) =
        Complex.exp (2 * Real.pi * Complex.I * w) := by
      rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos hw',
      E2_eq_tsum_cexp, h]
  · have hw' : ¬ 0 < (w + 1).im := by simpa using hw
    simp [ofComplex_apply_of_im_nonpos (not_lt.1 hw), ofComplex_apply_of_im_nonpos (not_lt.1 hw')]

/-- The series `E₂` tends to one at infinity. -/
theorem valueAtInfty_E2 : valueAtInfty E2 = 1 := by
  have hp : Function.Periodic (E2 ∘ ofComplex) ((1 : ℝ) : ℂ) := by simpa using periodic_E2
  have ha := analyticAt_cuspFunction_zero one_pos hp E2_mdifferentiable isBoundedAtImInfty_E2
  have h := hasFPowerSeriesOnBall_cuspFunction one_pos ha fun τ => by
    simpa only [Function.Periodic.qParam, Complex.ofReal_one, div_one] using
      hasSum_qExpansion_E2 (z := τ)
  rw [← cuspFunction_apply_zero one_pos ha hp, ← h.coeff_zero ![]]
  simp

/-- The mean value of `E₂` on a horizontal segment of integral length is one. -/
theorem integral_E2 (n : ℕ) [NeZero n] {t : ℝ} (ht : 0 < t) :
    ∫ u in (0 : ℝ)..n, E2 ⟨u + t * Complex.I, by simpa using ht⟩ = n := by
  have hn : (0 : ℝ) < n := mod_cast NeZero.pos n
  have hp : Function.Periodic (E2 ∘ ofComplex) ((n : ℝ) : ℂ) := by
    simpa using periodic_E2.nat_mul n
  have h := qExpansion_coeff_eq_intervalIntegral hn hp E2_mdifferentiable isBoundedAtImInfty_E2 0 ht
  rw [qExpansion_coeff_zero hn (analyticAt_cuspFunction_zero hn hp E2_mdifferentiable
    isBoundedAtImInfty_E2) hp, valueAtInfty_E2] at h
  simp only [pow_zero, div_one, one_mul] at h
  have hn' : ((n : ℝ) : ℂ) ≠ 0 := mod_cast NeZero.ne n
  rw [one_div, eq_comm, inv_mul_eq_iff_eq_mul₀ hn', mul_one] at h
  exact_mod_cast h

/-- The mean value of `E₂(τ) - N E₂(N τ)` on a horizontal segment of length one is `1 - N`. -/
theorem integral_eisensteinTwo :
    ∫ u in (0 : ℝ)..1, eisensteinTwo N (u +ᵥ I) = 1 - N := by
  have hN : (0 : ℝ) < N := mod_cast NeZero.pos N
  have hc : ∀ {t : ℝ} (ht : 0 < t), Continuous fun u : ℝ =>
      E2 ⟨u + t * Complex.I, by simpa using ht⟩ := fun ht =>
    E2_mdifferentiable.continuous.comp (Continuous.upperHalfPlaneMk (by fun_prop) _)
  obtain ⟨a, ha, ha', h2⟩ : ∃ a : ℝ → ℂ, (∀ u : ℝ, a u = E2 (u +ᵥ I)) ∧ Continuous a ∧
      ∫ u in (0 : ℝ)..1, a u = 1 :=
    ⟨_, fun u => by congr 1; ext; simp [coe_vadd], hc one_pos,
      by simpa using integral_E2 1 one_pos⟩
  obtain ⟨b, hb, hb', h3⟩ : ∃ b : ℝ → ℂ, (∀ u : ℝ, b (N * u) = E2 (levelMatrix N • (u +ᵥ I))) ∧
      Continuous b ∧ ∫ u in (0 : ℝ)..N, b u = N :=
    ⟨_, fun u => by congr 1; ext; rw [coe_levelMatrix_smul]; simp [coe_vadd, mul_add], hc hN,
      integral_E2 N hN⟩
  have h4 : ∀ u : ℝ, eisensteinTwo N (u +ᵥ I) = a u - N * b (N * u) := fun u => by
    rw [eisensteinTwo, Pi.sub_apply, slash_levelMatrix, ha, hb]
  have h5 : ∫ u in (0 : ℝ)..1, N * b (N * u) = N := by
    have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) b (N : ℝ)
    rw [mul_zero, mul_one, h3, Complex.real_smul] at h
    rw [intervalIntegral.integral_const_mul]
    exact_mod_cast h
  have h6 : Continuous fun u : ℝ => N * b (N * u) := by fun_prop
  simp only [h4]
  rw [intervalIntegral.integral_sub (ha'.intervalIntegrable _ _) (h6.intervalIntegrable _ _), h2,
    h5]

end ComplementaryLemmas
