import Canon.Lemmas.ComplementaryLemmas.LevelEleven.Translates

/-!
# Forms of level twenty-two from level eleven

The cusp form `f` of weight two and level `11` gives the forms `f(τ)` and `f(2τ)` of level `22`.
Both have integral `q`-expansions at `∞`. The coefficient `1/2` that the Atkin–Lehner matrices at
`2` bring in for `f(2τ)` does not lie in `ℤ[1/11]`.

## Main results

* `ComplementaryLemmas.LevelEleven.toGammaH`
* `ComplementaryLemmas.LevelEleven.oldform`
* `ComplementaryLemmas.LevelEleven.oldform_slash_two`
* `ComplementaryLemmas.LevelEleven.half_notMem_closure`
-/

noncomputable section

open CongruenceSubgroup UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace ComplementaryLemmas.LevelEleven

/-- A cusp form for `Γ₀(N)` as a modular form for `Γ_H(N)`. -/
def toGammaH (N : ℕ) (H : Subgroup (ZMod N)ˣ) (f : CuspForm (Gamma0 N) 2) :
    ModularForm (GammaH N H) 2 :=
  (restrict (Subgroup.map_mono (Subgroup.map_subtype_le _)) f).toModularFormₗ

theorem coe_toGammaH (N : ℕ) (H : Subgroup (ZMod N)ˣ) (f : CuspForm (Gamma0 N) 2) :
    ⇑(toGammaH N H f) = ⇑f := rfl

theorem isCuspForm_toGammaH (N : ℕ) (H : Subgroup (ZMod N)ˣ) (f : CuspForm (Gamma0 N) 2) :
    toGammaH N H f ∈ ModularForm.cuspFormSubmodule (GammaH N H) 2 := ⟨_, rfl⟩

/-- The form `f(2τ)` of level `22`. -/
def oldform : CuspForm (Gamma0 22) 2 :=
  (2 : ℂ)⁻¹ • CuspForm.traceTranslate 11 22 (ModularForm.degeneracyMatrix 2)
    (WeightTwoPeriods.det_degeneracyMatrix_pos 2) form

theorem coe_oldform : ⇑oldform = (2 : ℂ)⁻¹ • (⇑form ∣[(2 : ℤ)] double) := by
  rw [oldform, FunLike.coe_smul, WeightTwoPeriods.coe_traceTranslate _
    (WeightTwoPeriods.exists_degeneracyMatrix_mul (by norm_num)), double]

theorem oldform_apply (τ : ℍ) : oldform τ = form (double • τ) := by
  rw [coe_oldform, Pi.smul_apply, doubled_apply, smul_eq_mul, inv_mul_cancel_left₀ two_ne_zero]

/-- The Atkin–Lehner matrices at `2` carry `f(2τ)` to `f/2`. -/
theorem oldform_slash_two {W : GL (Fin 2) ℝ} {x y z w : ℤ} (h : 2 * x * w - 11 * y * z = 1)
    (hW : W.val = !![2 * (x : ℝ), y; 22 * z, 2 * w]) :
    ⇑oldform ∣[(2 : ℤ)] W = (2 : ℂ)⁻¹ • ⇑form := by
  rw [coe_oldform, ModularForm.smul_slash, map_inv₀, map_ofNat, doubled_slash_two h hW]

/-- The `q`-expansion of the form. -/
theorem exists_hasSum : ∃ a : ℕ → ℤ, ∀ τ : ℍ,
    HasSum (fun n => (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (form τ) := by
  obtain ⟨b, -, hb⟩ := exists_hasSum_form
  refine ⟨fun n => if n = 0 then 0 else b (n - 1), fun τ => (hasSum_nat_add_iff' 1).1 ?_⟩
  simpa using hb τ

theorem qParam_double (τ : ℍ) : Function.Periodic.qParam 1 (double • τ : ℍ) =
    Function.Periodic.qParam 1 τ ^ 2 := by
  have h : 0 < double.det.val := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, val_double, Matrix.det_fin_two_of]
    norm_num
  rw [UpperHalfPlane.coe_smul_of_det_pos h, Function.Periodic.qParam, Function.Periodic.qParam,
    ← Complex.exp_nat_mul]
  simp [num, denom, val_double]
  ring_nf

/-- The `q`-expansion of `f(2τ)`. -/
theorem exists_hasSum_oldform : ∃ a : ℕ → ℤ, ∀ τ : ℍ,
    HasSum (fun n => (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (oldform τ) := by
  obtain ⟨a, ha⟩ := exists_hasSum
  refine ⟨fun n => if Even n then a (n / 2) else 0, fun τ => ?_⟩
  have h := ha (double • τ)
  rw [oldform_apply]
  refine (Function.Injective.hasSum_iff (mul_right_injective₀ (two_ne_zero (α := ℕ)))
    fun n hn => ?_).1 ?_
  · have h1 : ¬ Even n := fun h2 => hn (by
      obtain ⟨k, rfl⟩ := h2.two_dvd
      exact ⟨k, rfl⟩)
    simp [h1]
  · simpa [Function.comp_def, qParam_double, pow_mul] using h

/-- The first coefficient of a multiple of the form. -/
theorem coeff_one_of_hasSum {c : ℂ} {a : ℕ → ℂ} (h : ∀ τ : ℍ,
    HasSum (fun n => a n * Function.Periodic.qParam 1 τ ^ n) (c * form τ)) : a 1 = c := by
  have h1 := ModularFormClass.qExpansion_coeff_unique one_pos
    (WeightTwoPeriods.one_mem_strictPeriods_gamma0 11) (f := c • form) h 1
  rw [h1, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
    (WeightTwoPeriods.one_mem_strictPeriods_gamma0 11)]
  simp [coeff_one]

/-- An element of `ℤ[1/11]` has a multiple by a power of `11` that is an integer. -/
theorem exists_pow_mul_eq {x : ℂ} (hx : x ∈ Subring.closure {(11 : ℂ)⁻¹}) :
    ∃ (k : ℕ) (m : ℤ), 11 ^ k * x = m := by
  induction hx using Subring.closure_induction with
  | mem x hx => exact ⟨1, 1, by rw [Set.mem_singleton_iff.1 hx]; norm_num⟩
  | zero => exact ⟨0, 0, by simp⟩
  | one => exact ⟨0, 1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨k, m, h⟩ := hx
    obtain ⟨l, n, h'⟩ := hy
    refine ⟨k + l, 11 ^ l * m + 11 ^ k * n, ?_⟩
    push_cast
    rw [← h, ← h']
    ring
  | neg x _ hx =>
    obtain ⟨k, m, h⟩ := hx
    exact ⟨k, -m, by push_cast; rw [← h, mul_neg]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨k, m, h⟩ := hx
    obtain ⟨l, n, h'⟩ := hy
    refine ⟨k + l, m * n, ?_⟩
    push_cast
    rw [← h, ← h']
    ring

/-- The number `1/2` does not lie in `ℤ[1/11]`. -/
theorem half_notMem_closure : (2 : ℂ)⁻¹ ∉ Subring.closure {(11 : ℂ)⁻¹} := fun h => by
  obtain ⟨k, m, hm⟩ := exists_pow_mul_eq h
  have h1 : (11 : ℂ) ^ k = 2 * m := by
    rw [← hm]
    ring
  have h2 : (11 : ℤ) ^ k = 2 * m := by exact_mod_cast h1
  have h3 : Odd ((11 : ℤ) ^ k) := Odd.pow (by decide)
  rw [h2] at h3
  exact (Int.not_odd_iff_even.2 (even_two_mul m)) h3

end ComplementaryLemmas.LevelEleven
