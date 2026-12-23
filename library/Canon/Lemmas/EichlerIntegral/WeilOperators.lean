import Canon.Lemmas.EichlerIntegral.RationalLimit
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Determinant

/-!
# The operators of the translations and of the inversion on functions on `ℤ/M`

The operators attached to `τ ↦ τ + n` and `τ ↦ -1/τ` intertwine the Weyl operators with their
action on labels, preserve the spaces of quantum modular series, and have determinants of finite
order.

## Main results

* `EichlerIntegral.shiftOp_weyl`, `EichlerIntegral.fourierOp_weyl`
* `EichlerIntegral.eq_smul_of_commute_weyl`
-/

noncomputable section

open Complex
open scoped ZMod

namespace EichlerIntegral

variable {M : ℕ} [NeZero M] {j : ℕ} {u : ℤ}

/-- Multiplication by `exp (-n π i r² / M)`, the operator of `τ ↦ τ + n`. -/
def shiftOp (M : ℕ) [NeZero M] (n : ℤ) : (ZMod M → ℂ) →ₗ[ℂ] (ZMod M → ℂ) where
  toFun ψ r := cexp (-(n : ℂ) * (Real.pi * I * (r.val : ℂ) ^ 2 / M)) * ψ r
  map_add' a b := by ext r; simp [mul_add]
  map_smul' c a := by ext r; simp [mul_left_comm]

/-- `e^{iπ/4}` times the normalised finite Fourier transform, the operator of `τ ↦ -1/τ`. -/
def fourierOp (M : ℕ) [NeZero M] : (ZMod M → ℂ) →ₗ[ℂ] (ZMod M → ℂ) where
  toFun ψ := cexp (Real.pi / 4 * I) • finFourier ψ
  map_add' a b := by
    ext k
    simp only [finFourier, Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib]
    ring
  map_smul' c a := by
    ext k
    simp only [finFourier, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
      ← Finset.mul_sum]
    ring

/-- The Weyl operator with label `(a, b)`. -/
def weyl (M : ℕ) [NeZero M] (a b : ℤ) : (ZMod M → ℂ) →ₗ[ℂ] (ZMod M → ℂ) where
  toFun ψ r := cexp (Real.pi * I * (a * b) / M) * ZMod.stdAddChar ((b : ZMod M) * r) *
    ψ (r + a)
  map_add' x y := by ext r; simp [mul_add]
  map_smul' c x := by ext r; simp [mul_left_comm]

/-- The translation operator multiplies by a phase. -/
theorem shiftOp_apply (n : ℤ) (ψ : ZMod M → ℂ) (r : ZMod M) :
    shiftOp M n ψ r = cexp (-(n : ℂ) * (Real.pi * I * (r.val : ℂ) ^ 2 / M)) * ψ r := rfl

/-- The inversion operator is a phase times the finite Fourier transform. -/
theorem fourierOp_apply (ψ : ZMod M → ℂ) :
    fourierOp M ψ = cexp (Real.pi / 4 * I) • finFourier ψ := rfl

/-- A Weyl operator shifts and multiplies by a character. -/
theorem weyl_apply (a b : ℤ) (ψ : ZMod M → ℂ) (r : ZMod M) :
    weyl M a b ψ r = cexp (Real.pi * I * (a * b) / M) * ZMod.stdAddChar ((b : ZMod M) * r) *
      ψ (r + a) := rfl

omit [NeZero M] in
/-- The phase of a translation is a power of the phase of one step. -/
theorem weyl_mul_exp (n : ℤ) (r : ZMod M) :
    cexp (-(n : ℂ) * (Real.pi * I * (r.val : ℂ) ^ 2 / M)) =
      cexp (Real.pi * I * (r.val : ℂ) ^ 2 / M) ^ (-n) := by
  rw [← exp_int_mul]
  congr 1
  push_cast
  ring

/-- The phase of the translation depends on the residue of an integer only. -/
theorem shift_phase_intCast (hM : Even M) (n m : ℤ) :
    cexp (-(n : ℂ) * (Real.pi * I * ((m : ZMod M).val : ℂ) ^ 2 / M)) =
      cexp (-(n : ℂ) * (Real.pi * I * (m : ℂ) ^ 2 / M)) := by
  rw [weyl_mul_exp, ← exp_sq_eq hM m, ← exp_int_mul]
  congr 1
  push_cast
  ring

/-- The standard character at a multiple is an exponential. -/
theorem stdAddChar_intCast_mul (b : ℤ) (r : ZMod M) :
    ZMod.stdAddChar ((b : ZMod M) * r) = cexp (2 * Real.pi * I * (b * (r.val : ℂ)) / M) := by
  have : (b : ZMod M) * r = ((b * (r.val : ℤ) : ℤ) : ZMod M) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [this, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- The translation operator moves the labels of Weyl operators by a shear. -/
theorem shiftOp_weyl (hM : Even M) (n a b : ℤ) (ψ : ZMod M → ℂ) :
    shiftOp M n (weyl M a b ψ) = weyl M a (b + n * a) (shiftOp M n ψ) := by
  funext r
  rw [shiftOp_apply, weyl_apply, weyl_apply, shiftOp_apply, stdAddChar_intCast_mul,
    stdAddChar_intCast_mul]
  have hr : r + (a : ZMod M) = (((r.val : ℤ) + a : ℤ) : ZMod M) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [show cexp (-(n : ℂ) * (Real.pi * I * ((r + (a : ZMod M)).val : ℂ) ^ 2 / M)) =
    cexp (-(n : ℂ) * (Real.pi * I * (((r.val : ℤ) + a : ℤ) : ℂ) ^ 2 / M)) by
      rw [hr, shift_phase_intCast hM]]
  simp only [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The inversion operator turns the labels of Weyl operators by a quarter. -/
theorem fourierOp_weyl (a b : ℤ) (ψ : ZMod M → ℂ) :
    fourierOp M (weyl M a b ψ) = weyl M b (-a) (fourierOp M ψ) := by
  funext k
  simp only [fourierOp_apply, weyl_apply, Pi.smul_apply, smul_eq_mul, finFourier]
  simp only [Finset.mul_sum]
  refine Finset.sum_bij' (fun r _ => r + (a : ZMod M)) (fun r _ => r - (a : ZMod M))
    (fun r _ => Finset.mem_univ _) (fun r _ => Finset.mem_univ _)
    (fun r _ => add_sub_cancel_right _ _) (fun r _ => sub_add_cancel _ _) fun r _ => ?_
  have h1 : ZMod.stdAddChar ((b : ZMod M) * r) * ZMod.stdAddChar (r * k) =
      ZMod.stdAddChar (((-a : ℤ) : ZMod M) * k) *
        ZMod.stdAddChar ((r + (a : ZMod M)) * (k + (b : ZMod M))) *
        ZMod.stdAddChar (((-(a * b) : ℤ)) : ZMod M) := by
    simp only [← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    ring
  have h2 : cexp (Real.pi * I * ((b : ℂ) * ((-a : ℤ) : ℂ)) / M) =
      cexp (Real.pi * I * ((a : ℂ) * b) / M) *
        ZMod.stdAddChar (((-(a * b) : ℤ)) : ZMod M) := by
    rw [ZMod.stdAddChar_coe, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h2]
  linear_combination (cexp (Real.pi / 4 * I) * (Real.sqrt M : ℂ)⁻¹ *
    cexp (Real.pi * I * ((a : ℂ) * b) / M) * ψ (r + (a : ZMod M))) * h1

/-- An endomorphism commuting with all Weyl operators is a scalar. -/
theorem eq_smul_of_commute_weyl (L : (ZMod M → ℂ) →ₗ[ℂ] (ZMod M → ℂ))
    (hL : ∀ a b ψ, L (weyl M a b ψ) = weyl M a b (L ψ)) :
    ∃ c : ℂ, L = c • LinearMap.id := by
  set e : ZMod M → (ZMod M → ℂ) := fun r => Pi.single r 1
  have hmod : ∀ b : ℤ, weyl M 0 b (e 0) = e 0 := fun b => by
    funext r
    rw [weyl_apply]
    rcases eq_or_ne r 0 with rfl | hr <;> simp [e, *]
  have hsupp : ∀ r, r ≠ 0 → L (e 0) r = 0 := fun r hr => by
    have h := congr_fun (hL 0 1 (e 0)) r
    simp only [hmod, weyl_apply, Int.cast_zero, add_zero, Int.cast_one, one_mul, zero_mul, mul_zero,
      zero_div, Complex.exp_zero] at h
    by_contra h0
    have h1 : ZMod.stdAddChar r = 1 := by
      refine mul_right_cancel₀ h0 ?_
      linear_combination -h
    rw [← (ZMod.stdAddChar (N := M)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff] at h1
    exact hr h1
  have h0 : L (e 0) = L (e 0) 0 • e 0 := by
    funext r
    rcases eq_or_ne r 0 with rfl | hr
    · simp [e]
    · simp [e, hr, hsupp r hr]
  refine ⟨L (e 0) 0, ?_⟩
  refine (Pi.basisFun ℂ (ZMod M)).ext fun s => ?_
  have hs : Pi.basisFun ℂ (ZMod M) s = weyl M (-(s.val : ℤ)) 0 (e 0) := by
    funext r
    rw [weyl_apply]
    simp [e, Pi.single_apply, ← sub_eq_add_neg, sub_eq_zero]
  rw [hs, hL, LinearMap.smul_apply, LinearMap.id_apply]
  conv_lhs => rw [h0, map_smul]

omit [NeZero M] in
/-- An operator with a power one has determinant of finite order. -/
theorem det_isOfFinOrder {L : (ZMod M → ℂ) →ₗ[ℂ] (ZMod M → ℂ)} {k : ℕ} (hk : 0 < k)
    (h : L ^ k = 1) : IsOfFinOrder (LinearMap.det L) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, by rw [← map_pow, h, map_one]⟩

/-- Powers of a translation operator are translation operators. -/
theorem shiftOp_pow (n : ℤ) (k : ℕ) : shiftOp M n ^ k = shiftOp M (k * n) := by
  induction k with
  | zero =>
    refine LinearMap.ext fun ψ => funext fun r => ?_
    simp [shiftOp_apply]
  | succ k ih =>
    refine LinearMap.ext fun ψ => funext fun r => ?_
    rw [pow_succ, Module.End.mul_apply, ih, shiftOp_apply, shiftOp_apply, shiftOp_apply,
      ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- The determinant of a translation operator has finite order. -/
theorem isOfFinOrder_det_shiftOp (n : ℤ) : IsOfFinOrder (LinearMap.det (shiftOp M n)) := by
  refine det_isOfFinOrder (k := 2 * M) (Nat.mul_pos two_pos (NeZero.pos M)) ?_
  rw [shiftOp_pow]
  refine LinearMap.ext fun ψ => funext fun r => ?_
  rw [shiftOp_apply, Module.End.one_apply, Complex.exp_eq_one_iff.2 ?_, one_mul]
  refine ⟨-n * (r.val : ℤ) ^ 2, ?_⟩
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  push_cast
  field_simp

/-- The finite Fourier transform is the normalised discrete transform at the negative. -/
theorem finFourier_eq_dft (ψ : ZMod M → ℂ) (k : ZMod M) :
    finFourier ψ k = (Real.sqrt M : ℂ)⁻¹ * 𝓕 ψ (-k) := by
  rw [finFourier, ZMod.dft_apply]
  simp [mul_comm]

/-- The Fourier transform twice is the reflection. -/
theorem finFourier_finFourier (ψ : ZMod M → ℂ) (k : ZMod M) :
    finFourier (finFourier ψ) k = ψ (-k) := by
  have h : finFourier ψ = (Real.sqrt M : ℂ)⁻¹ • fun i => 𝓕 ψ (-i) := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, finFourier_eq_dft]
  rw [finFourier_eq_dft, h, map_smul, Pi.smul_apply, ZMod.dft_comp_neg, ZMod.dft_dft]
  simp only [smul_eq_mul, neg_neg]
  rw [← mul_assoc, ← mul_assoc, ← mul_inv, ← ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg M), ofReal_natCast,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne M)), one_mul]

/-- The square of the inversion operator is `i` times the reflection. -/
theorem fourierOp_sq (ψ : ZMod M → ℂ) :
    fourierOp M (fourierOp M ψ) = I • fun r => ψ (-r) := by
  funext r
  rw [fourierOp_apply ψ, map_smul, fourierOp_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    finFourier_finFourier, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    ← Complex.exp_nat_mul,
    show ((2 : ℕ) : ℂ) * (Real.pi / 4 * I) = Real.pi / 2 * I by push_cast; ring,
    exp_pi_div_two_mul_I]

/-- The determinant of the inversion operator has finite order. -/
theorem isOfFinOrder_det_fourierOp : IsOfFinOrder (LinearMap.det (fourierOp M)) := by
  refine det_isOfFinOrder (k := 8) (by norm_num) ?_
  refine LinearMap.ext fun ψ => ?_
  simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, fourierOp_sq, map_smul,
    Module.End.one_apply]
  funext r
  simp only [Pi.smul_apply, smul_eq_mul, neg_neg]
  linear_combination ψ r * (I * I - 1) * I_sq

/-- The inversion operator preserves the space. -/
theorem fourierOp_mem (hu : (2 * M : ℤ) ∣ u ^ 2 - 1) {ψ : ZMod M → ℂ} (h : ψ ∈ space M j u) :
    fourierOp M ψ ∈ space M j u :=
  (space M j u).smul_mem _ (finFourier_mem hu h)

/-- The translation operators preserve the space. -/
theorem shiftOp_mem (hM : Even M) (hu : (2 * M : ℤ) ∣ u ^ 2 - 1) (n : ℤ) {ψ : ZMod M → ℂ}
    (h : ψ ∈ space M j u) : shiftOp M n ψ ∈ space M j u := by
  have hint : ∀ r : ZMod M, r = (((r.val : ℤ)) : ZMod M) := fun r => by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨fun r => ?_, fun r => ?_⟩
  · have h1 := shift_phase_intCast (M := M) hM n (-(r.val : ℤ))
    rw [Int.cast_neg (R := ZMod M), ← hint r] at h1
    rw [shiftOp_apply, shiftOp_apply, h.1, h1]
    push_cast
    ring_nf
  · have h1 := shift_phase_intCast (M := M) hM n (u * (r.val : ℤ))
    rw [Int.cast_mul (α := ZMod M), ← hint r] at h1
    have h2 := exp_sq_phase_eq (NeZero.pos M) (-n) (u * r.val) (r.val : ℤ)
      ((hu.mul_right ((r.val : ℤ) ^ 2)).trans (dvd_of_eq (by ring)))
    rw [shiftOp_apply, shiftOp_apply, h.2, h1, mul_neg, neg_inj]
    congr 1
    refine (congr_arg cexp ?_).trans (h2.trans (congr_arg cexp ?_)) <;>
    · push_cast
      ring

/-- The series of a shifted function at the translated point is the series. -/
theorem series_shiftOp (hM : Even M) (n : ℤ) (ψ : ZMod M → ℂ) (τ : ℂ) :
    series j (shiftOp M n ψ) (τ + n) = series j ψ τ := by
  refine tsum_congr fun m => ?_
  have h := shift_phase_intCast hM n (m : ℤ)
  rw [Int.cast_natCast, Int.cast_natCast] at h
  rw [shiftOp_apply, h]
  calc _ = (m : ℂ) ^ j * ψ m * (cexp (-(n : ℂ) * (Real.pi * I * (m : ℂ) ^ 2 / M)) *
        cexp (Real.pi * I * (m : ℂ) ^ 2 * (τ + n) / M)) := by ring
    _ = _ := by
      rw [← Complex.exp_add]
      congr 2
      ring

omit [NeZero M] in
/-- The series is homogeneous. -/
theorem series_smul (c : ℂ) (ψ : ZMod M → ℂ) (τ : ℂ) :
    series j (c • ψ) τ = c * series j ψ τ := by
  rw [series, series, ← tsum_mul_left]
  exact tsum_congr fun m => by simp [Pi.smul_apply]; ring

/-- The series is additive on the upper half plane. -/
theorem series_sub {τ : ℂ} (hτ : 0 < τ.im) (φ ψ : ZMod M → ℂ) :
    series j (φ - ψ) τ = series j φ τ - series j ψ τ := by
  rw [series, series, series, ← (summable_series j φ hτ).tsum_sub (summable_series j ψ hτ)]
  exact tsum_congr fun m => by simp [Pi.sub_apply]; ring

end EichlerIntegral
