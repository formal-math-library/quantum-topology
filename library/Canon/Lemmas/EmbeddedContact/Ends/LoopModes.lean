/-
The Fourier coefficients of smooth loops in the plane.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LoopOperator
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.Truncation

/-!
# Fourier coefficients of loops

A smooth loop in the plane is determined by its Fourier coefficients, on which the derivative and
the conjugation act in the known way.

## Main definitions and results

* `EmbeddedContact.Ends.loopCoef`: the coefficients.
* `EmbeddedContact.Ends.eq_zero_of_loopCoef`: they determine the loop.
-/

open Complex MeasureTheory Set
open FurtherTheory.Faithful.Wiener
open scoped ComplexConjugate ContDiff

noncomputable section

namespace EmbeddedContact.Ends

theorem intervalIntegrable_char_mul (k : ℤ) (f : loops) :
    IntervalIntegrable (fun t => char k t • (f : ℝ → ℂ) t) volume 0 1 :=
  ((continuous_char k).smul (contDiff_loop f).continuous).intervalIntegrable 0 1

/-- The Fourier coefficient of a loop. -/
def loopCoef (k : ℤ) : loops →ₗ[ℝ] ℂ where
  toFun f := coef (f : ℝ → ℂ) k
  map_add' f g := by
    refine Eq.trans ?_ (intervalIntegral.integral_add (intervalIntegrable_char_mul (-k) f)
      (intervalIntegrable_char_mul (-k) g))
    exact intervalIntegral.integral_congr fun t _ => smul_add _ _ _
  map_smul' r f := by
    refine Eq.trans ?_ (intervalIntegral.integral_smul r _)
    exact intervalIntegral.integral_congr fun t _ => smul_comm (char (-k) t) r ((f : ℝ → ℂ) t)

/-- A loop without Fourier coefficients vanishes. -/
theorem eq_zero_of_loopCoef {f : loops} (h : ∀ k, loopCoef k f = 0) : f = 0 := by
  have h0 : coef (f : ℝ → ℂ) = 0 := funext h
  refine Subtype.ext <| funext fun t => ?_
  obtain ⟨s, hs, hst⟩ := (periodic_loop f).exists_mem_Ico₀ one_pos t
  have h1 := hasSum_coef_complex (contDiff_loop f).continuous
    (by simpa using periodic_loop f 0) (by simp [h0, summable_zero]) (Ico_subset_Icc_self hs)
  rw [hst]
  refine h1.unique ?_
  simp [h0, hasSum_zero]

theorem loopCoef_loopI (k : ℤ) (f : loops) : loopCoef k (loopI f) = I * loopCoef k f := by
  refine Eq.trans ?_ (intervalIntegral.integral_const_mul I _)
  exact intervalIntegral.integral_congr fun t _ => mul_left_comm _ _ _

theorem loopCoef_loopDeriv (k : ℤ) (f : loops) :
    loopCoef k (loopDeriv f) = 2 * Real.pi * k * I * loopCoef k f :=
  coef_deriv ((contDiff_loop f).of_le (by simp)) (by simpa using periodic_loop f 0) k

/-- The conjugation of loops. -/
def loopConj : Module.End ℝ loops :=
  loopProd (A := fun _ => (conjCLE : ℂ →L[ℝ] ℂ)) contDiff_const fun _ => rfl

theorem loopCoef_loopConj (k : ℤ) (f : loops) :
    loopCoef k (loopConj f) = conj (loopCoef (-k) f) := by
  refine Eq.trans ?_ ((conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm
    (intervalIntegrable_char_mul (- -k) f))
  refine intervalIntegral.integral_congr fun t _ => ?_
  change char (-k) t * conj ((f : ℝ → ℂ) t) = conj (char (- -k) t * (f : ℝ → ℂ) t)
  rw [map_mul, neg_neg, char, char, ← exp_conj]
  simp [conj_ofNat]

/-- The waves. -/
def loopWave (k : ℤ) : ℂ →ₗ[ℝ] loops where
  toFun z := ⟨fun t => char k t * z, (contDiff_char k).mul contDiff_const, fun t => by
    dsimp only
    rw [char_add_one]⟩
  map_add' _ _ := Subtype.ext <| funext fun _ => mul_add _ _ _
  map_smul' r z := Subtype.ext <| funext fun t => mul_smul_comm r (char k t) z

theorem loopCoef_loopWave (k l : ℤ) (z : ℂ) :
    loopCoef k (loopWave l z) = if k = l then z else 0 := by
  split_ifs with h
  · subst h
    have h1 : ∀ t, char (-k) t • (loopWave k z : ℝ → ℂ) t = z := fun t => by
      change char (-k) t * (char k t * z) = z
      rw [← mul_assoc, ← char_add, neg_add_cancel, char_zero, one_mul]
    exact (intervalIntegral.integral_congr fun t _ => h1 t).trans (by simp)
  · have h1 : loopDeriv (loopWave l z) = (2 * Real.pi * l) • loopI (loopWave l z) :=
      Subtype.ext <| funext fun t => by
        refine ((hasDerivAt_char l t).mul_const z).deriv.trans ?_
        change _ = (2 * Real.pi * l) • (I * (char l t * z))
        rw [real_smul]
        push_cast
        ring
    have h2 := loopCoef_loopDeriv k (loopWave l z)
    rw [h1, map_smul, loopCoef_loopI, real_smul] at h2
    have h3 : (2 * Real.pi * I * ((l : ℂ) - k)) * loopCoef k (loopWave l z) = 0 := by
      push_cast at h2
      linear_combination h2
    refine (mul_eq_zero.1 h3).resolve_left (mul_ne_zero two_pi_I_ne_zero (sub_ne_zero.2 ?_))
    exact_mod_cast Ne.symm h

end EmbeddedContact.Ends
