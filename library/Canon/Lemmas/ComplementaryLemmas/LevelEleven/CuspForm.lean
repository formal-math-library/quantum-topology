import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.LevelEleven
import Canon.Lemmas.FurtherNotions.WeilPetersson.EtaEight

/-!
# The cusp form of weight two and level eleven

The function `η(z)² η(11 z)²` is a cusp form of weight two for `Γ₀(11)`. The square of the eta
function has weight one for the modular group, up to a character with values in the twelfth roots
of unity. It is enough to compare the values of the character at the generators of `Γ₀(11)`.

## Main results

* `ComplementaryLemmas.LevelEleven.form`: the cusp form.
* `ComplementaryLemmas.LevelEleven.form_slash_fricke`: the Fricke involution multiplies it by `-1`.
-/

noncomputable section

open UpperHalfPlane hiding I
open CongruenceSubgroup ModularForm Complex
open scoped MatrixGroups Manifold Real

namespace ComplementaryLemmas.LevelEleven

/-- The square of Dedekind's eta function. -/
def etaSq (z : ℍ) : ℂ := η z ^ 2

/-- The twelfth root of unity by which the translation by `1` multiplies `η²`. -/
def root : ℂ := exp (2 * π * I / 12)

theorem root_ne_zero : root ≠ 0 := exp_ne_zero _

theorem root_pow_twelve : root ^ 12 = 1 := by
  rw [root, ← exp_nat_mul, exp_eq_one_iff]
  exact ⟨1, by push_cast; ring⟩

theorem root_pow_nine : root ^ 9 = -I := by
  rw [root, ← exp_nat_mul, show ((9 : ℕ) : ℂ) * (2 * π * I / 12) = π * I + π / 2 * I by
    push_cast; ring, exp_add, exp_pi_mul_I, exp_pi_div_two_mul_I, neg_one_mul]

theorem mdifferentiable_etaSq : MDiff etaSq := by
  refine UpperHalfPlane.mdifferentiable_iff.2 (DifferentiableOn.congr (fun z hz =>
    ((differentiableAt_eta_of_mem_upperHalfPlaneSet hz).pow 2).differentiableWithinAt)
    fun z hz => ?_)
  simp [etaSq, ofComplex_apply_of_im_pos hz]

theorem etaSq_slash_S : etaSq ∣[(1 : ℤ)] ModularGroup.S = root ^ 9 • etaSq := by
  ext z
  have he : η (-(↑z)⁻¹) = (Complex.sqrt I)⁻¹ * (Complex.sqrt z * η z) := by
    simpa [neg_div] using eta_comp_eq_csqrt_I_inv z.2
  have h1 (w : ℂ) : Complex.sqrt w ^ 2 = w := Complex.cpow_nat_inv_pow w two_ne_zero
  have h0 := z.ne_zero
  rw [SL_slash_apply, UpperHalfPlane.modular_S_smul, ModularGroup.denom_S]
  simp [etaSq, he, mul_pow, h1, root_pow_nine]
  field_simp

theorem etaSq_slash_T : etaSq ∣[(1 : ℤ)] ModularGroup.T = root • etaSq := by
  ext z
  have h1 : ((1 : ℝ) +ᵥ z : ℍ) = (z : ℂ) + 1 := by simp [add_comm]
  rw [SL_slash_apply, modular_T_smul, ModularGroup.denom_apply, Pi.smul_apply, etaSq, h1,
    FurtherNotions.WeilPetersson.eta_add_one, mul_pow, ← exp_nat_mul]
  rw [show ((2 : ℕ) : ℂ) * (2 * π * I / 24) = 2 * π * I / 12 by push_cast; ring]
  simp [ModularGroup.T, etaSq, root]

/-- The exponent `n` of the factor by which `γ` acts on `η²`. -/
def HasExponent (γ : SL(2, ℤ)) (n : ℤ) : Prop :=
  etaSq ∣[(1 : ℤ)] γ = root ^ n • etaSq

theorem HasExponent.mul {γ δ : SL(2, ℤ)} {m n : ℤ} (hγ : HasExponent γ m) (hδ : HasExponent δ n) :
    HasExponent (γ * δ) (m + n) := by
  rw [HasExponent, SlashAction.slash_mul, hγ, SL_smul_slash, hδ, smul_smul,
    zpow_add₀ root_ne_zero]

theorem HasExponent.inv {γ : SL(2, ℤ)} {n : ℤ} (hγ : HasExponent γ n) :
    HasExponent γ⁻¹ (-n) := by
  have h := congrArg (· ∣[(1 : ℤ)] γ⁻¹) hγ
  simp only [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one, SL_smul_slash] at h
  have h' := congrArg (root ^ (-n) • ·) h
  simp only [smul_smul, ← zpow_add₀ root_ne_zero, neg_add_cancel, zpow_zero, one_smul] at h'
  exact h'.symm

theorem HasExponent.zpow {γ : SL(2, ℤ)} {n : ℤ} (hγ : HasExponent γ n) (m : ℤ) :
    HasExponent (γ ^ m) (m * n) := by
  induction m with
  | zero => simp [HasExponent]
  | succ m ih =>
    rw [zpow_add_one, add_mul, one_mul]
    exact ih.mul hγ
  | pred m ih =>
    rw [zpow_sub_one, sub_mul, one_mul, sub_eq_add_neg]
    exact ih.mul hγ.inv

theorem hasExponent_S : HasExponent ModularGroup.S 9 := by
  rw [HasExponent, etaSq_slash_S]
  norm_cast

theorem hasExponent_T_zpow (m : ℤ) : HasExponent (ModularGroup.T ^ m) m := by
  have h : HasExponent ModularGroup.T 1 := by rw [HasExponent, etaSq_slash_T, zpow_one]
  simpa using h.zpow m

/-- The exponent of `-1`. -/
theorem hasExponent_neg_one : HasExponent (-1) 18 := by
  have h : (-1 : SL(2, ℤ)) = ModularGroup.S * ModularGroup.S := by decide
  rw [h]
  exact hasExponent_S.mul hasExponent_S

/-- The matrix `(11 0; 0 1)`. -/
def scaling : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![11, 0; 0, 1] (by norm_num [Matrix.det_fin_two_of])

theorem val_scaling : scaling.val = !![11, 0; 0, 1] := rfl

theorem det_scaling : scaling.det.val = 11 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, val_scaling, Matrix.det_fin_two_of]
  norm_num

theorem coe_scaling_smul (z : ℍ) : ((scaling • z : ℍ) : ℂ) = 11 * z := by
  have h : 0 < scaling.det.val := by rw [det_scaling]; norm_num
  rw [UpperHalfPlane.coe_smul_of_det_pos h]
  simp [num, denom, val_scaling]

/-- The function `η(11 z)²`. -/
theorem etaSq_slash_scaling (z : ℍ) : (etaSq ∣[(1 : ℤ)] scaling) z = η (11 * z) ^ 2 := by
  rw [slash_apply, etaSq, coe_scaling_smul]
  simp [σ, denom, val_scaling]

theorem slash_scaling_slash {γ δ : SL(2, ℤ)} {n : ℤ} (h00 : δ 0 0 = γ 0 0)
    (h01 : δ 0 1 = 11 * γ 0 1) (h10 : γ 1 0 = 11 * δ 1 0) (h11 : δ 1 1 = γ 1 1)
    (hδ : HasExponent δ n) :
    (etaSq ∣[(1 : ℤ)] scaling) ∣[(1 : ℤ)] γ = root ^ n • (etaSq ∣[(1 : ℤ)] scaling) := by
  have h : scaling * Matrix.SpecialLinearGroup.mapGL ℝ γ =
      Matrix.SpecialLinearGroup.mapGL ℝ δ * scaling := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [val_scaling, Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10, h11, mul_comm]
  have hσ : σ scaling (root ^ n) = root ^ n := by
    rw [σ, if_pos (by rw [det_scaling]; norm_num), ContinuousAlgEquiv.refl_apply]
  have hS (f : ℍ → ℂ) (γ : SL(2, ℤ)) :
      f ∣[(1 : ℤ)] γ = f ∣[(1 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ γ) := rfl
  rw [hS, ← SlashAction.slash_mul, h, SlashAction.slash_mul, ← hS, hδ, smul_slash, hσ]

/-- The function `η(z)² η(11 z)²`. -/
def fn : ℍ → ℂ :=
  etaSq * (etaSq ∣[(1 : ℤ)] scaling)

theorem fn_apply (z : ℍ) : fn z = η z ^ 2 * η (11 * z) ^ 2 := by
  rw [fn, Pi.mul_apply, etaSq_slash_scaling, etaSq]

theorem mdifferentiable_fn : MDiff fn :=
  mdifferentiable_etaSq.mul (mdifferentiable_etaSq.slash 1 scaling)

theorem fn_slash {γ δ : SL(2, ℤ)} {m n : ℤ} (hγ : HasExponent γ m) (hδ : HasExponent δ n)
    (h00 : δ 0 0 = γ 0 0) (h01 : δ 0 1 = 11 * γ 0 1) (h10 : γ 1 0 = 11 * δ 1 0)
    (h11 : δ 1 1 = γ 1 1) (h : 12 ∣ m + n) : fn ∣[(2 : ℤ)] γ = fn := by
  have h1 : root ^ (m + n) = 1 := by
    obtain ⟨k, hk⟩ := h
    rw [hk, zpow_mul]
    norm_cast
    rw [root_pow_twelve, one_zpow]
  rw [fn, show (2 : ℤ) = 1 + 1 from rfl, mul_slash_SL2, hγ, slash_scaling_slash h00 h01 h10 h11 hδ,
    smul_mul_smul_comm, ← zpow_add₀ root_ne_zero, h1, one_smul]

/-- **The function is invariant under `Γ₀(11)`.** -/
theorem fn_slash_of_mem {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 11) : fn ∣[(2 : ℤ)] γ = fn := by
  have h := WeightTwoPeriods.gamma0_eleven_le_elevenGroup hγ
  rw [WeightTwoPeriods.elevenGroup] at h
  clear hγ
  induction h using Subgroup.closure_induction with
  | one => exact SlashAction.slash_one _ _
  | mul x y _ _ hx hy => rw [SlashAction.slash_mul, hx, hy]
  | inv x _ hx =>
    nth_rw 1 [← hx]
    rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl
    · exact fn_slash hasExponent_neg_one hasExponent_neg_one (by decide) (by decide) (by decide)
        (by decide) (by decide)
    · exact fn_slash (hasExponent_T_zpow 1) (hasExponent_T_zpow 11) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    · refine fn_slash (m := 1 + 9 + 3 + 9 + 4 + 9) ?_ (((hasExponent_T_zpow 7).mul
        hasExponent_S).mul (hasExponent_T_zpow (-3))) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      have h : WeightTwoPeriods.elevenA = ModularGroup.T ^ (1 : ℤ) * ModularGroup.S *
          ModularGroup.T ^ (3 : ℤ) * ModularGroup.S * ModularGroup.T ^ (4 : ℤ) *
          ModularGroup.S := by decide
      rw [h]
      exact (((((hasExponent_T_zpow 1).mul hasExponent_S).mul (hasExponent_T_zpow 3)).mul
        hasExponent_S).mul (hasExponent_T_zpow 4)).mul hasExponent_S
    · refine fn_slash (m := 1 + 9 + 4 + 9 + 3 + 9) ?_ (((hasExponent_T_zpow 8).mul
        hasExponent_S).mul (hasExponent_T_zpow (-4))) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      have h : WeightTwoPeriods.elevenB = ModularGroup.T ^ (1 : ℤ) * ModularGroup.S *
          ModularGroup.T ^ (4 : ℤ) * ModularGroup.S * ModularGroup.T ^ (3 : ℤ) *
          ModularGroup.S := by decide
      rw [h]
      exact (((((hasExponent_T_zpow 1).mul hasExponent_S).mul (hasExponent_T_zpow 4)).mul
        hasExponent_S).mul (hasExponent_T_zpow 3)).mul hasExponent_S

/-- The function `|F| y` is bounded. -/
theorem exists_fn_bound : ∃ C, ∀ z : ℍ, ‖fn z‖ * z.im ≤ C := by
  obtain ⟨C, hC⟩ := FurtherNotions.WeilPetersson.exists_etaEight_bound
  have h1 : 1 ≤ max C 1 := le_max_right _ _
  refine ⟨max C 1, fun z => ?_⟩
  have h2 : fn z ^ 4 = FurtherNotions.WeilPetersson.etaEight z *
      FurtherNotions.WeilPetersson.etaEight (scaling • z) := by
    rw [fn_apply, FurtherNotions.WeilPetersson.etaEight, FurtherNotions.WeilPetersson.etaEight,
      coe_scaling_smul]
    ring
  have h3 : (scaling • z).im = 11 * z.im := by
    have h := congrArg Complex.im (coe_scaling_smul z)
    simpa using h
  have h4 : ‖FurtherNotions.WeilPetersson.etaEight z‖ * z.im ^ 2 ≤ max C 1 :=
    (hC z).trans (le_max_left _ _)
  have h5 : ‖FurtherNotions.WeilPetersson.etaEight (scaling • z)‖ * z.im ^ 2 ≤ max C 1 := by
    refine le_trans ?_ ((hC (scaling • z)).trans (le_max_left _ _))
    rw [h3]
    gcongr
    linarith [z.im_pos]
  refine le_of_pow_le_pow_left₀ four_ne_zero (zero_le_one.trans h1) ?_
  calc (‖fn z‖ * z.im) ^ 4 = (‖FurtherNotions.WeilPetersson.etaEight z‖ * z.im ^ 2) *
        (‖FurtherNotions.WeilPetersson.etaEight (scaling • z)‖ * z.im ^ 2) := by
        rw [mul_pow, ← norm_pow, h2, norm_mul]
        ring
    _ ≤ max C 1 * max C 1 := by gcongr
    _ = max C 1 ^ 2 := (sq _).symm
    _ ≤ max C 1 ^ 4 := pow_le_pow_right₀ h1 (by norm_num)

theorem isZeroAtImInfty_fn_slash (γ : SL(2, ℤ)) : IsZeroAtImInfty (fn ∣[(2 : ℤ)] γ) := by
  obtain ⟨C, hC⟩ := exists_fn_bound
  refine isZeroAtImInfty_iff.2 fun ε hε => ⟨C / ε, fun z hz => ?_⟩
  have h1 := hC (γ • z)
  have h2 : 0 < Complex.normSq (denom γ z) := normSq_denom_pos _ z.im_ne_zero
  have h3 : ‖(fn ∣[(2 : ℤ)] γ) z‖ * z.im = ‖fn (γ • z)‖ * (γ • z).im := by
    rw [SL_slash_apply, ModularGroup.im_smul_eq_div_normSq, norm_mul, norm_zpow,
      Complex.normSq_eq_norm_sq]
    field_simp
  have h4 : C ≤ ε * z.im := by
    rw [div_le_iff₀ hε] at hz
    linarith
  exact le_of_mul_le_mul_right (h3.trans_le (h1.trans h4)) z.im_pos

/-- **The cusp form `η(z)² η(11 z)²` of weight two and level eleven.** -/
def form : CuspForm (Gamma0 11) 2 where
  toFun := fn
  slash_action_eq' A hA := by
    obtain ⟨γ, hγ, rfl⟩ := hA
    exact fn_slash_of_mem hγ
  holo' := mdifferentiable_fn
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    exact fun γ _ => isZeroAtImInfty_fn_slash γ

theorem form_apply (z : ℍ) : form z = η z ^ 2 * η (11 * z) ^ 2 :=
  fn_apply z

theorem etaSq_S_smul (z : ℍ) : etaSq (ModularGroup.S • z) = -I * z * etaSq z := by
  have h := congrFun etaSq_slash_S z
  have h0 := z.ne_zero
  rw [SL_slash_apply, ModularGroup.denom_S, root_pow_nine, Pi.smul_apply, smul_eq_mul, zpow_neg_one,
    mul_inv_eq_iff_eq_mul₀ h0] at h
  rw [h]
  ring

/-- **The Fricke involution multiplies the cusp form by `-1`.** -/
theorem form_slash_fricke {α : GL (Fin 2) ℝ} (hα : α.val = !![0, -1; 11, 0]) :
    (form : ℍ → ℂ) ∣[(2 : ℤ)] α = -form := by
  have hdet : α.det.val = 11 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hα, Matrix.det_fin_two_of]
    norm_num
  have hpos : 0 < α.det.val := by rw [hdet]; norm_num
  have hfn (z : ℍ) : fn z = etaSq z * etaSq (scaling • z) := by
    rw [fn_apply, etaSq, etaSq, coe_scaling_smul]
  have h0 (z : ℍ) := z.ne_zero
  have h1 (z : ℍ) : α • z = ModularGroup.S • scaling • z := by
    ext
    rw [UpperHalfPlane.coe_smul_of_det_pos hpos, modular_S_smul]
    simp [num, denom, hα, coe_scaling_smul, neg_div]
  have h2 (z : ℍ) : scaling • α • z = ModularGroup.S • z := by
    have h := h0 z
    ext
    rw [coe_scaling_smul, UpperHalfPlane.coe_smul_of_det_pos hpos, modular_S_smul]
    simp [num, denom, hα]
    field_simp
  ext z
  have h := h0 z
  have h3 : σ α (fn (α • z)) = fn (α • z) := by
    rw [σ, if_pos hpos, ContinuousAlgEquiv.refl_apply]
  have h4 : denom α z = 11 * z := by simp [denom, hα]
  rw [slash_apply, Pi.neg_apply]
  change σ α (fn (α • z)) * _ * _ = -fn z
  rw [h3, h4, hdet, hfn, hfn, h2, h1, etaSq_S_smul, etaSq_S_smul, coe_scaling_smul]
  norm_num
  field_simp
  linear_combination (etaSq z * etaSq (scaling • z)) * I_sq

end ComplementaryLemmas.LevelEleven
