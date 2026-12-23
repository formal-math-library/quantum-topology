/-
Functions of the level that are powers times analytic functions of its inverse.
-/
import Canon.Bridge.Proofs.WRT.StarSurgery.Chain
import Canon.Bridge.Proofs.WRT.StarSurgery.StarSum
import Canon.Bridge.Proofs.WRT.StarSurgery.LevelColour
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.DSlope

/-!
# Powers of the level times analytic functions of its inverse

With `r = k + 2`, a function of `k` is a level power when it is `r ^ s φ (1 / r)` for a real `s`
and a function `φ` analytic and non-zero at `0`.  The scale of `SU(2)`, the kernel of `(1, 0)` at
`1`, the factor of a chain and the phases `exp (π i c / r)` are level powers.

## Main results

* `ConjectureProofs.AsymptoticExpansion.IsLevelPower.chainFactor`
-/

noncomputable section

open Canon Canon.CartanDatum WRT
open scoped Real

namespace ConjectureProofs.AsymptoticExpansion

/-- The inverse `1 / (k + 2)` as a complex number. -/
def invLevel (k : ℕ) : ℂ := (((k : ℝ) + 2)⁻¹ : ℝ)

/-- `f` is a real power of `k + 2` times a function of its inverse analytic and non-zero at `0`. -/
def IsLevelPower (f : ℕ → ℂ) : Prop :=
  ∃ (s : ℝ) (φ : ℂ → ℂ), AnalyticAt ℂ φ 0 ∧ φ 0 ≠ 0 ∧
    ∀ k : ℕ, f k = ((((k : ℝ) + 2) ^ s : ℝ) : ℂ) * φ (invLevel k)

theorem IsLevelPower.const {c : ℂ} (hc : c ≠ 0) : IsLevelPower fun _ => c :=
  ⟨0, fun _ => c, analyticAt_const, hc, fun k => by simp⟩

theorem IsLevelPower.congr {f g : ℕ → ℂ} (hf : IsLevelPower f) (h : ∀ k, f k = g k) :
    IsLevelPower g :=
  (funext h : f = g) ▸ hf

theorem IsLevelPower.mul {f g : ℕ → ℂ} (hf : IsLevelPower f) (hg : IsLevelPower g) :
    IsLevelPower fun k => f k * g k := by
  obtain ⟨s, φ, hφ, hφ0, hf⟩ := hf
  obtain ⟨t, ψ, hψ, hψ0, hg⟩ := hg
  refine ⟨s + t, fun z => φ z * ψ z, hφ.mul hψ, mul_ne_zero hφ0 hψ0, fun k => ?_⟩
  simp only
  rw [hf, hg, Real.rpow_add (by positivity)]
  push_cast
  ring

theorem IsLevelPower.inv {f : ℕ → ℂ} (hf : IsLevelPower f) : IsLevelPower fun k => (f k)⁻¹ := by
  obtain ⟨s, φ, hφ, hφ0, hf⟩ := hf
  refine ⟨-s, fun z => (φ z)⁻¹, hφ.inv hφ0, inv_ne_zero hφ0, fun k => ?_⟩
  simp only
  rw [hf, Real.rpow_neg (by positivity)]
  push_cast
  rw [mul_inv]

theorem IsLevelPower.div {f g : ℕ → ℂ} (hf : IsLevelPower f) (hg : IsLevelPower g) :
    IsLevelPower fun k => f k / g k :=
  (hf.mul hg.inv).congr fun _ => (div_eq_mul_inv _ _).symm

theorem IsLevelPower.pow {f : ℕ → ℂ} (hf : IsLevelPower f) (n : ℕ) :
    IsLevelPower fun k => f k ^ n := by
  induction n with
  | zero => exact (IsLevelPower.const one_ne_zero).congr fun k => (pow_zero _).symm
  | succ n ih => exact (ih.mul hf).congr fun k => (pow_succ _ _).symm

theorem IsLevelPower.rpow (s : ℝ) : IsLevelPower fun k => ((((k : ℝ) + 2) ^ s : ℝ) : ℂ) :=
  ⟨s, fun _ => 1, analyticAt_const, one_ne_zero, fun k => by simp⟩

theorem IsLevelPower.sqrt_mul {c : ℝ} (hc : 0 < c) :
    IsLevelPower fun k => ((Real.sqrt (c * (k + 2 : ℕ)) : ℝ) : ℂ) := by
  refine ((IsLevelPower.const (c := ((Real.sqrt c : ℝ) : ℂ))
    (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hc).ne')).mul (IsLevelPower.rpow (1 / 2))).congr
      fun k => ?_
  rw [← Complex.ofReal_mul, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hc.le]
  norm_num

theorem IsLevelPower.expPiI (c : ℚ) :
    IsLevelPower fun k => Canon.expPiI (c / (k + 2 : ℕ)) := by
  refine ⟨0, fun z => Complex.exp (π * Complex.I * c * z),
    (analyticAt_const.mul analyticAt_id).cexp', Complex.exp_ne_zero _, fun k => ?_⟩
  simp only [invLevel]
  rw [expPiI_apply]
  push_cast
  rw [Real.rpow_zero, Complex.ofReal_one, one_mul, div_eq_mul_inv]
  congr 1
  ring

/-- The sine of `π / r` is a level power. -/
theorem IsLevelPower.sin : IsLevelPower fun k => Complex.sin (π * invLevel k) := by
  set g : ℂ → ℂ := fun z => Complex.sin (π * z)
  have hg : AnalyticAt ℂ g 0 := by
    refine Differentiable.analyticAt ?_ 0
    fun_prop
  obtain ⟨p, hp⟩ := hg
  refine ⟨-1, dslope g 0, ⟨_, hp.has_fpower_series_dslope_fslope⟩, ?_, fun k => ?_⟩
  · rw [dslope_same]
    have hd : HasDerivAt g π 0 := by
      have h := ((hasDerivAt_id (0 : ℂ)).const_mul (π : ℂ)).csin
      simpa [g] using h
    rw [hd.deriv]
    exact_mod_cast Real.pi_ne_zero
  · have hne : invLevel k ≠ 0 := by
      simp only [invLevel, ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]
      positivity
    rw [dslope_of_ne _ hne, slope_def_field, show g 0 = 0 by simp [g], sub_zero, sub_zero,
      Real.rpow_neg_one]
    simp only [g, invLevel] at *
    rw [mul_div_cancel₀ _ hne]

/-- The scale of the level of `SU(2)` is a level power. -/
theorem IsLevelPower.levelScale :
    IsLevelPower fun k => ((Canon.CartanDatum.levelScale 2 k : ℝ) : ℂ) := by
  refine ((((IsLevelPower.sqrt_mul (c := 1 / 2) (by norm_num)).inv).mul IsLevelPower.sin)).congr
    fun k => ?_
  rw [levelScale_two_eq, Complex.ofReal_mul, Complex.ofReal_sin, ← Complex.ofReal_inv,
    ← Real.sqrt_inv, invLevel]
  push_cast
  congr 3
  all_goals field_simp

/-- The kernel of `(1, 0)` at `1` is a level power. -/
theorem IsLevelPower.kernel : IsLevelPower fun k => levelKernel 1 0 (k + 2) 1 := by
  refine ((IsLevelPower.const (c := 2 * Complex.I)
    (mul_ne_zero two_ne_zero Complex.I_ne_zero)).mul IsLevelPower.sin).congr fun k => ?_
  rw [levelKernel_one_zero, neg_div, expPiI_sub_expPiI_neg, invLevel]
  push_cast
  rw [one_div]

/-- The factor of a chain is a level power. -/
theorem IsLevelPower.chainFactor (cs : List ℤ) (h : chainMatrix cs 0 0 ≠ 0) :
    IsLevelPower fun k => WRT.chainFactor (k + 2) cs := by
  set Q : ℚ := ((chainMatrix cs 0 1 : ℚ) / chainMatrix cs 0 0 - (cs.sum : ℤ)) / 2
  refine ((((((IsLevelPower.const (c := (-1 : ℂ)) (neg_ne_zero.2 one_ne_zero)).mul
    (IsLevelPower.sqrt_mul (c := 2) two_pos)).pow cs.length).mul
      (IsLevelPower.const (c := ((chainMatrix cs 0 0).sign : ℂ) /
        (Real.sqrt (chainMatrix cs 0 0).natAbs : ℂ)) (div_ne_zero ?_ ?_))).mul
      (IsLevelPower.const (c := Complex.exp (π * Complex.I / 4 * chainSign cs))
        (Complex.exp_ne_zero _))).mul (IsLevelPower.expPiI Q)).congr fun k => ?_
  · exact_mod_cast (mt Int.sign_eq_zero_iff_zero.1 h)
  · exact Complex.ofReal_ne_zero.2
      (Real.sqrt_pos.2 (Nat.cast_pos.2 (Int.natAbs_pos.2 h))).ne'
  · rw [WRT.chainFactor, neg_one_mul, div_div]

end ConjectureProofs.AsymptoticExpansion

end
