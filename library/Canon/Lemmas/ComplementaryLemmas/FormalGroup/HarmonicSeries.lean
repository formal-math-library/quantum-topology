import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.LinearCombination

/-!
# Chain rule for power series, and the series `Σ Xⁿ/n`

The chain rule for the substitution of a series in several variables into a series in one variable,
with its consequence `f(X + Y - XY) = f(X) + f(Y)` for `f(X) = Σ Xⁿ/n`.
-/

noncomputable section

open MvPowerSeries

namespace ComplementaryLemmas

variable {R σ : Type*} [CommRing R]

/-- The chain rule `∂(f(h)) = f'(h) ∂h` for a series `f` in one variable. -/
theorem pderiv_subst {h : MvPowerSeries σ R} (hh : h.constantCoeff = 0) (f : PowerSeries R)
    (i : σ) :
    pderiv R i (f.subst h) = (PowerSeries.derivative R f).subst h * pderiv R i h := by
  classical
  have hs : PowerSeries.HasSubst h := PowerSeries.HasSubst.of_constantCoeff_zero hh
  have htrunc (N : ℕ) (m : σ →₀ ℕ) (hm : m.degree < N) (f : PowerSeries R) :
      coeff m (f.subst h) = coeff m ((PowerSeries.trunc N f : PowerSeries R).subst h) := by
    rw [PowerSeries.coeff_subst hs, PowerSeries.coeff_subst hs]
    refine finsum_congr fun d ↦ ?_
    obtain hd | hd := lt_or_ge d N
    · rw [PowerSeries.coeff_coe_trunc_of_lt hd]
    · rw [coeff_of_lt_order, smul_zero, smul_zero]
      exact (Nat.cast_lt.2 (hm.trans_le hd)).trans_le (le_order_pow_of_constantCoeff_eq_zero d hh)
  have hpoly (p : Polynomial R) : pderiv R i ((p : PowerSeries R).subst h) =
      (PowerSeries.derivative R (p : PowerSeries R)).subst h * pderiv R i h := by
    rw [PowerSeries.subst_coe hs, PowerSeries.derivative_coe, PowerSeries.subst_coe hs,
      Derivation.comp_aeval_eq (a := h) (pderiv R i) p, smul_eq_mul]
  ext n
  have h1 := htrunc (n.degree + 2) (n + Finsupp.single i 1) (by
    rw [map_add, Finsupp.degree_single]; omega) f
  rw [coeff_pderiv, h1, ← coeff_pderiv, hpoly, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  congr 1
  have hdeg : x.1.degree < n.degree + 1 := by
    rw [← Finset.mem_antidiagonal.1 hx, map_add]; omega
  rw [htrunc (n.degree + 1) _ hdeg, htrunc (n.degree + 1) _ hdeg (PowerSeries.derivative R f)]
  congr 3
  ext k
  simp only [PowerSeries.coeff_trunc, PowerSeries.coeff_derivative, Polynomial.coeff_coe]
  split_ifs <;> first | rfl | omega

/-- `f(X + Y - XY) = f(X) + f(Y)` for `f(X) = Σ Xⁿ/n`. -/
theorem subst_harmonic {f : PowerSeries ℚ} (hf : ∀ n, PowerSeries.coeff n f = (n : ℚ)⁻¹) :
    f.subst (X 0 + X 1 - X 0 * X 1 : MvPowerSeries (Fin 2) ℚ) =
      f.subst (X 0 : MvPowerSeries (Fin 2) ℚ) + f.subst (X 1 : MvPowerSeries (Fin 2) ℚ) := by
  have hd : PowerSeries.derivative ℚ f * (1 - PowerSeries.X) = 1 := by
    ext n
    rcases n with _ | n
    · rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_zero_mul_X, sub_zero,
        PowerSeries.coeff_derivative, hf]
      simp
    · have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
      have h2 : ((n : ℚ) + 1 + 1) ≠ 0 := by positivity
      rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_derivative,
        PowerSeries.coeff_derivative, hf, hf, PowerSeries.coeff_one, if_neg n.succ_ne_zero]
      push_cast
      rw [inv_mul_cancel₀ h1, inv_mul_cancel₀ h2, sub_self]
  have hsub {h : MvPowerSeries (Fin 2) ℚ} (hh : h.constantCoeff = 0) :
      (PowerSeries.derivative ℚ f).subst h * (1 - h) = 1 := by
    have hs : PowerSeries.HasSubst h := PowerSeries.HasSubst.of_constantCoeff_zero hh
    have := congrArg (PowerSeries.subst h) hd
    rwa [PowerSeries.subst_mul hs, PowerSeries.subst_sub hs, PowerSeries.subst_X hs,
      ← PowerSeries.coe_substAlgHom hs, map_one, PowerSeries.coe_substAlgHom hs] at this
  have h0 : (X 0 + X 1 - X 0 * X 1 : MvPowerSeries (Fin 2) ℚ).constantCoeff = 0 := by simp
  have hX (i : Fin 2) : (X i : MvPowerSeries (Fin 2) ℚ).constantCoeff = 0 := constantCoeff_X i
  refine pderiv.ext (fun i ↦ ?_) ?_
  · have hu (i : Fin 2) : IsUnit (1 - X i : MvPowerSeries (Fin 2) ℚ) :=
      IsUnit.of_mul_eq_one_right _ (hsub (hX i))
    rw [pderiv_subst h0, map_add, pderiv_subst (hX 0), pderiv_subst (hX 1)]
    refine (hu i).mul_right_cancel ?_
    have hh := hsub h0
    fin_cases i
    · have h1 : pderiv ℚ (0 : Fin 2) (X 1 : MvPowerSeries (Fin 2) ℚ) = 0 :=
        pderiv_X_of_ne (by decide)
      simp only [Fin.zero_eta, map_add, map_sub, pderiv_X_self, Derivation.leibniz, h1, smul_eq_mul]
      linear_combination hh - hsub (hX 0)
    · have h1 : pderiv ℚ (1 : Fin 2) (X 0 : MvPowerSeries (Fin 2) ℚ) = 0 :=
        pderiv_X_of_ne (by decide)
      simp only [Fin.mk_one, map_add, map_sub, pderiv_X_self, Derivation.leibniz, h1, smul_eq_mul]
      linear_combination hh - hsub (hX 1)
  · have hf0 : f.constantCoeff = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hf, Nat.cast_zero, inv_zero]
    rw [map_add, PowerSeries.constantCoeff_subst_eq_zero h0 _ hf0,
      PowerSeries.constantCoeff_subst_eq_zero (hX 0) _ hf0,
      PowerSeries.constantCoeff_subst_eq_zero (hX 1) _ hf0, add_zero]

/-- A series without constant term is determined by its image under `f(X) = X + ⋯`. -/
theorem eq_of_subst_eq {K τ : Type*} [CommRing K] {f : PowerSeries K} (h0 : f.constantCoeff = 0)
    (h1 : PowerSeries.coeff 1 f = 1) {P Q : MvPowerSeries τ K} (hP : P.constantCoeff = 0)
    (hQ : Q.constantCoeff = 0) (h : f.subst P = f.subst Q) : P = Q := by
  have hu : IsUnit (PowerSeries.coeff 1 f) := h1 ▸ isUnit_one
  have hinv {R : MvPowerSeries τ K} (hR : R.constantCoeff = 0) :
      (f.substInvOfIsUnit hu).subst (f.subst R) = R := by
    have hs : PowerSeries.HasSubst R := PowerSeries.HasSubst.of_constantCoeff_zero hR
    rw [← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' h0) hs,
      PowerSeries.subst_substInvOfIsUnit_left f h0 hu, PowerSeries.subst_X hs]
  rw [← hinv hP, h, hinv hQ]

end ComplementaryLemmas
