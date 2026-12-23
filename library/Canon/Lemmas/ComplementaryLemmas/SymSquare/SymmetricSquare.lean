import Canon.Lemmas.ComplementaryLemmas.SymSquare.HeckeL
import Canon.NumberTheory.ModularForms.HeckeAlgebra.Eisenstein
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-!
# The symmetric square L-function of the cusp form of level 32

It is the L-function of the squares of the primary Gaussian integers times a Dirichlet L-function.

## Main results

* `ComplementaryLemmas.CMForm.differentiable_symSquareL`: the product of the two L-functions is entire.
* `ComplementaryLemmas.CMForm.symSquareL_eq_tprod`: it is the Euler product of the symmetric square of the
  form for `Re s > 2`.
-/

open Complex ComplementaryLemmas.Gaussian

namespace ComplementaryLemmas.CMForm

/-- The generating series of a sequence with `c (e + 1) = A c e + B^(e + 1)`. -/
theorem tsum_mul_of_rec {c : ℕ → ℂ} {A B X : ℂ} (h0 : c 0 = 1)
    (hc : ∀ e, c (e + 1) = A * c e + B ^ (e + 1)) (hs : Summable fun e ↦ c e * X ^ e)
    (hB : ‖B * X‖ < 1) : (∑' e, c e * X ^ e) * ((1 - A * X) * (1 - B * X)) = 1 := by
  have h1 := hs.tsum_eq_zero_add
  have h2 := (summable_geometric_of_norm_lt_one hB)
  have h3 : Summable fun e ↦ A * X * (c e * X ^ e) := hs.mul_left _
  have h4 : Summable fun e ↦ B * X * (B * X) ^ e := h2.mul_left _
  have h5 : ∑' e, c (e + 1) * X ^ (e + 1) =
      A * X * ∑' e, c e * X ^ e + B * X * (1 - B * X)⁻¹ := by
    rw [← tsum_geometric_of_norm_lt_one hB, ← tsum_mul_left, ← tsum_mul_left, ← h3.tsum_add h4]
    refine tsum_congr fun e ↦ ?_
    rw [hc]
    ring
  have h6 : 1 - B * X ≠ 0 := fun h ↦ by
    rw [← sub_eq_zero.1 h, norm_one] at hB
    exact lt_irrefl _ hB
  rw [h5, h0, pow_zero, mul_one] at h1
  linear_combination (1 - B * X) * h1 + B * X * inv_mul_cancel₀ h6

/-- The generating series of a sequence with `c (e + 2) = C c e` and `c 1 = 0`. -/
theorem tsum_mul_of_rec_two {c : ℕ → ℂ} {C X : ℂ} (h0 : c 0 = 1) (h1 : c 1 = 0)
    (hc : ∀ e, c (e + 2) = C * c e) (hs : Summable fun e ↦ c e * X ^ e) :
    (∑' e, c e * X ^ e) * (1 - C * X ^ 2) = 1 := by
  have h2 := hs.sum_add_tsum_nat_add 2
  have h3 : ∑' e, c (e + 2) * X ^ (e + 2) = C * X ^ 2 * ∑' e, c e * X ^ e := by
    rw [← tsum_mul_left]
    refine tsum_congr fun e ↦ ?_
    rw [hc]
    ring
  rw [h3, Finset.sum_range_succ, Finset.sum_range_one, h0, h1] at h2
  linear_combination -h2

/-- The character modulo 4 with complex values. -/
noncomputable def chiFour : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- The character modulo 4 is not trivial. -/
theorem chiFour_ne_one : chiFour ≠ 1 := by
  intro h
  have h1 := DFunLike.congr_fun h (3 : ZMod 4)
  have h2 : IsUnit (3 : ZMod 4) := by decide
  rw [MulChar.one_apply h2, chiFour, MulChar.ringHomComp_apply, show ZMod.χ₄ 3 = -1 by decide] at h1
  norm_num at h1

/-- The local factor of the L-function of the squares of the primary Gaussian integers, times the
factor of the character, is the factor of the symmetric square. -/
theorem symSquareEulerFactor_form (p : Nat.Primes) {s : ℂ} (hs : 2 < s.re) :
    CuspForm.symSquareEulerFactor 32 form p s =
      (∑' e : ℕ, powerSum 2 ((p : ℕ) ^ e) / (((p : ℕ) ^ e : ℕ) : ℂ) ^ s) *
        (1 - chiFour (p : ℕ) * ((p : ℕ) : ℂ) ^ (-(s - 1)))⁻¹ := by
  obtain ⟨p, hp⟩ := p
  change CuspForm.symSquareEulerFactor 32 form p s =
    (∑' e : ℕ, powerSum 2 (p ^ e) / ((p ^ e : ℕ) : ℂ) ^ s) *
      (1 - chiFour p * (p : ℂ) ^ (-(s - 1)))⁻¹
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hs0 : s ≠ 0 := fun h ↦ by
    rw [h, zero_re] at hs
    linarith
  have hX (e : ℕ) : powerSum 2 (p ^ e) / ((p ^ e : ℕ) : ℂ) ^ s =
      powerSum 2 (p ^ e) * ((p : ℂ) ^ (-s)) ^ e := by
    have h1 := map_pow (riemannZetaSummandHom hs0) p e
    change ((p ^ e : ℕ) : ℂ) ^ (-s) = ((p : ℂ) ^ (-s)) ^ e at h1
    rw [← h1, cpow_neg, div_eq_mul_inv]
  have hsum : Summable fun e ↦ powerSum 2 (p ^ e) * ((p : ℂ) ^ (-s)) ^ e := by
    have h1 := (hasSum_heckeL hs).summable.comp_injective (Nat.pow_right_injective hp.two_le)
    exact h1.congr hX
  rw [tsum_congr hX, show -(s - 1) = 1 + -s by ring, cpow_add _ _ hp0, cpow_one,
    CuspForm.symSquareEulerFactor, coeff_qExpansion_form]
  have hXn : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, neg_re]
  generalize (p : ℂ) ^ (-s) = X at hsum hXn ⊢
  have h0 : powerSum 2 (p ^ 0) = 1 := by rw [pow_zero, powerSum_one]
  rcases hp.eq_two_or_odd with rfl | hodd
  · have h1 : ∑' e : ℕ, powerSum 2 (2 ^ e) * X ^ e = 1 := by
      rw [tsum_eq_single 0 fun e he ↦ ?_, h0, pow_zero, mul_one]
      rw [powerSum_eq_zero_of_even 2 ((Nat.even_pow.2 ⟨even_two, he⟩)), zero_mul]
    have h2 : chiFour ((2 : ℕ) : ZMod 4) = 0 := by
      rw [chiFour, MulChar.ringHomComp_apply, show ZMod.χ₄ ((2 : ℕ) : ZMod 4) = 0 by decide,
        map_zero]
    rw [h1, h2, powerSum_eq_zero_of_even 1 even_two]
    simp only [if_pos (show 2 ∣ 32 by decide)]
    norm_num
  · have hpN : ¬ p ∣ 32 := fun h ↦ by
      have h1 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 5 from h))
      lia
    simp only [if_neg hpN]
    rcases (by lia : p % 4 = 1 ∨ p % 4 = 3) with h4 | h4
    · obtain ⟨x, hx⟩ := exists_mem_primaries hp h4
      have hχ : chiFour (p : ZMod 4) = 1 := by
        rw [chiFour, MulChar.ringHomComp_apply, ZMod.χ₄_nat_one_mod_four h4, map_one]
      have hxx : (x : ℂ) * ((star x : GaussianInt) : ℂ) = p := by
        rw [← GaussianInt.toComplex_mul, ← Zsqrtd.norm_eq_mul_conj, (mem_primaries.1 hx).2]
        simp
      have ha : powerSum 1 p = x + ((star x : GaussianInt) : ℂ) := by
        have h1 := powerSum_pow_succ 1 hp hx 0
        rwa [pow_zero, powerSum_one, zero_add, pow_one, pow_one, mul_one, mul_one, pow_one] at h1
      have h1 := tsum_mul_of_rec (A := (x : ℂ) ^ 2) (B := ((star x : GaussianInt) : ℂ) ^ 2) h0
        (fun e ↦ by rw [powerSum_pow_succ 2 hp hx, pow_mul]) hsum ?_
      · rw [eq_inv_of_mul_eq_one_left h1, ← mul_inv, hχ, ha, ← hxx]
        congr 1
        ring
      · have h2 := GaussianInt.intCast_real_norm (star x)
        rw [Zsqrtd.norm_conj, (mem_primaries.1 hx).2, Complex.normSq_eq_norm_sq] at h2
        have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.one_lt
        rw [norm_mul, norm_pow, ← h2, hXn, Int.cast_natCast]
        nth_rewrite 1 [← Real.rpow_one (p : ℝ)]
        rw [← Real.rpow_add (by linarith)]
        exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
    · have hχ : chiFour (p : ZMod 4) = -1 := by
        rw [chiFour, MulChar.ringHomComp_apply, ZMod.χ₄_nat_three_mod_four h4, map_neg, map_one]
      have h1 := tsum_mul_of_rec_two (C := (-p : ℂ) ^ 2) h0
        (by rw [pow_one, powerSum_eq_zero_of_mod_four_eq_three 2 h4])
        (fun e ↦ powerSum_pow_add_two 2 hp h4 e) hsum
      rw [eq_inv_of_mul_eq_one_left h1, ← mul_inv, hχ, powerSum_eq_zero_of_mod_four_eq_three 1 h4]
      congr 1
      ring

/-- The L-function of the squares of the primary Gaussian integers, times the shifted Dirichlet
L-function of the character modulo 4. -/
noncomputable def symSquareL (s : ℂ) : ℂ :=
  heckeL s * chiFour.LFunction (s - 1)

/-- It is an entire function. -/
theorem differentiable_symSquareL : Differentiable ℂ symSquareL :=
  differentiable_heckeL.mul <|
    (DirichletCharacter.differentiable_LFunction chiFour_ne_one).comp
      (differentiable_id.sub_const 1)

/-- For `Re s > 2` it is the Euler product of the symmetric square of the form. -/
theorem symSquareL_eq_tprod {s : ℂ} (hs : 2 < s.re) :
    symSquareL s = ∏' p : Nat.Primes, CuspForm.symSquareEulerFactor 32 form p s := by
  have hs1 : 1 < (s - 1).re := by
    rw [sub_re, one_re]
    linarith
  have h1 := EulerProduct.eulerProduct_hasProd (f := fun n : ℕ ↦ powerSum 2 n / (n : ℂ) ^ s)
    (by rw [powerSum_one, Nat.cast_one, one_cpow, div_one]) (fun {m n} hmn ↦ by
      rw [powerSum_mul 2 hmn, Nat.cast_mul, natCast_mul_natCast_cpow, mul_div_mul_comm])
    (hasSum_heckeL hs).summable.norm (by rw [powerSum_eq_zero_of_even 2 Even.zero, zero_div])
  have h2 := h1.mul (DirichletCharacter.LSeries_eulerProduct_hasProd chiFour hs1)
  rw [(hasSum_heckeL hs).tsum_eq, ← DirichletCharacter.LFunction_eq_LSeries chiFour hs1] at h2
  rw [symSquareL, ← h2.tprod_eq]
  exact tprod_congr fun p ↦ (symSquareEulerFactor_form p hs).symm

end ComplementaryLemmas.CMForm
