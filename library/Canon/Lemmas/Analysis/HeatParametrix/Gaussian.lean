/-
Gaussians times polynomials in the parabolic scaling, and their bounds.
-/
import Canon.Lemmas.Analysis.HeatParametrix.Recursion
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# Scaled Gaussians times polynomials

For a polynomial `p` the function `term m p s z = s ^ m • exp (-|z/s|²/4) • p (z/s)` is a typical
term of a heat parametrix at time `s ^ 2`.  Its derivatives in `z` and `s` are again such terms,
and it is bounded by powers of `s`.
-/

open Finset AddMonoidAlgebra
open scoped ContDiff

noncomputable section

namespace HeatParametrix

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {d : ℕ}

/-- The Gaussian `exp (-|w|²/4)`. -/
def gauss (w : Fin d → ℝ) : ℝ := Real.exp (-(∑ i, w i ^ 2) / 4)

/-- The Gaussian is positive. -/
theorem gauss_pos (w : Fin d → ℝ) : 0 < gauss w := Real.exp_pos _

/-- The Gaussian is smooth. -/
theorem contDiff_gauss (n : ℕ∞ω) : ContDiff ℝ n (gauss (d := d)) := by
  unfold gauss
  fun_prop

/-- The Gaussian is at most one. -/
theorem gauss_le_one (w : Fin d → ℝ) : gauss w ≤ 1 :=
  Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.2 (sum_nonneg fun i _ => sq_nonneg _)) (by norm_num))

/-- The Gaussian times a power of `1 + ‖w‖` is bounded by a wider Gaussian. -/
theorem exists_pow_mul_gauss_le (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w : Fin d → ℝ,
      (1 + ‖w‖) ^ n * gauss w ≤ K * Real.exp (-(‖w‖ ^ 2) / 8) := by
  have hle : ∀ w : Fin d → ℝ, ‖w‖ ^ 2 ≤ ∑ i, w i ^ 2 := by
    intro w
    rcases isEmpty_or_nonempty (Fin d) with h | h
    · simp [Subsingleton.elim w 0]
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ (fun i => |w i|) univ_nonempty
    refine le_trans ?_ (single_le_sum (fun j _ => sq_nonneg (w j)) (mem_univ i))
    rw [← sq_abs (w i)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => hi j (mem_univ j)) 2
  refine ⟨Real.exp (1 + 2 * (n : ℝ) ^ 2), (Real.exp_pos _).le, fun w => ?_⟩
  rw [gauss, ← Real.exp_add]
  calc (1 + ‖w‖) ^ n * Real.exp (-(∑ i, w i ^ 2) / 4)
      ≤ Real.exp ‖w‖ ^ n * Real.exp (-(‖w‖ ^ 2) / 4) := by
        gcongr
        · linarith [Real.add_one_le_exp ‖w‖]
        · exact hle w
    _ ≤ _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (‖w‖ - 4 * n)])

/-- A polynomial times the Gaussian. -/
def gaussEval (p : Poly A d) (w : Fin d → ℝ) : A := gauss w • evalAt w p

/-- The derivative of a polynomial times the Gaussian. -/
theorem hasFDerivAt_gaussEval (p : Poly A d) (w : Fin d → ℝ) :
    HasFDerivAt (gaussEval p)
      (∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).smulRight
        (gaussEval (gaussDeriv i p) w)) w := by
  have hg : HasFDerivAt (fun w : Fin d → ℝ => gauss w)
      (∑ i, (-(w i) / 2 * gauss w) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)
      w := by
    have h := ((HasFDerivAt.fun_sum (u := univ) fun i _ => (hasDerivAt_pow 2 (w i)).comp_hasFDerivAt
      w (hasFDerivAt_apply (𝕜 := ℝ) i w)).fun_neg.const_mul (4⁻¹ : ℝ)).exp
    simp only [Function.comp_apply, inv_mul_eq_div] at h
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp only [neg_apply, smul_apply, _root_.sum_apply, smul_eq_mul, mul_sum,
      ← sum_neg_distrib, ContinuousLinearMap.proj_apply, gauss]
    refine sum_congr rfl fun i _ => ?_
    simp
    ring
  refine (hg.smul (hasFDerivAt_evalAt p w)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [gaussEval, gaussDeriv_apply, map_sub, map_smul, evalAt_var_mul]
  simp only [add_apply, smul_apply, _root_.sum_apply, smul_sum, sum_smul,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [smul_smul, sub_eq_add_neg, smul_add, ← neg_smul]
  congr 2 <;> ring

/-- A polynomial times the Gaussian is smooth. -/
theorem contDiff_gaussEval (p : Poly A d) (n : ℕ∞ω) : ContDiff ℝ n (gaussEval p) :=
  (contDiff_gauss n).smul (contDiff_evalAt p n)

/-- A scaled Gaussian term `s ^ m • gaussEval p (z / s)`. -/
def term (m : ℤ) (p : Poly A d) (s : ℝ) (z : Fin d → ℝ) : A := s ^ m • gaussEval p (s⁻¹ • z)

/-- `term` is additive in the polynomial. -/
theorem term_add (m : ℤ) (p q : Poly A d) (s : ℝ) (z : Fin d → ℝ) :
    term m (p + q) s z = term m p s z + term m q s z := by
  simp [term, gaussEval, smul_add]

/-- `term` commutes with scalars. -/
theorem term_smul (m : ℤ) (r : ℝ) (p : Poly A d) (s : ℝ) (z : Fin d → ℝ) :
    term m (r • p) s z = r • term m p s z := by
  simp [term, gaussEval, smul_comm r]

/-- `term` as a linear map in the polynomial. -/
def termLinear (m : ℤ) (s : ℝ) (z : Fin d → ℝ) : Poly A d →ₗ[ℝ] A where
  toFun p := term m p s z
  map_add' p q := term_add m p q s z
  map_smul' r p := term_smul m r p s z

/-- The value of `termLinear`. -/
@[simp] theorem termLinear_apply (m : ℤ) (s : ℝ) (z : Fin d → ℝ) (p : Poly A d) :
    termLinear m s z p = term m p s z := rfl

/-- The space derivative of a term. -/
theorem hasFDerivAt_term (m : ℤ) (p : Poly A d) {s : ℝ} (hs : s ≠ 0) (z : Fin d → ℝ) :
    HasFDerivAt (term m p s)
      (∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).smulRight
        (term (m - 1) (gaussDeriv i p) s z)) z := by
  have h := ((hasFDerivAt_gaussEval p (s⁻¹ • z)).comp z
    ((hasFDerivAt_id z).fun_const_smul s⁻¹)).fun_const_smul (s ^ m)
  refine (show HasFDerivAt (term m p s) _ z from h).congr_fderiv
    (ContinuousLinearMap.ext fun v => ?_)
  simp [term, smul_sum, smul_smul, zpow_sub_one₀ hs]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  ring

/-- The partial derivative of a term. -/
theorem fderiv_term_single (m : ℤ) (p : Poly A d) {s : ℝ} (hs : s ≠ 0) (z : Fin d → ℝ)
    (i : Fin d) :
    fderiv ℝ (term m p s) z (Pi.single i 1) = term (m - 1) (gaussDeriv i p) s z := by
  rw [(hasFDerivAt_term m p hs z).fderiv]
  simp [Pi.single_apply, Finset.sum_ite_eq']

/-- The second partial derivative of a term. -/
theorem fderiv_fderiv_term (m : ℤ) (p : Poly A d) {s : ℝ} (hs : s ≠ 0) (z : Fin d → ℝ)
    (i j : Fin d) :
    fderiv ℝ (fun y => fderiv ℝ (term m p s) y (Pi.single j 1)) z (Pi.single i 1)
      = term (m - 2) (gaussDeriv i (gaussDeriv j p)) s z := by
  rw [funext fun y => fderiv_term_single m p hs y j]
  rw [fderiv_term_single _ _ hs, show m - 1 - 1 = m - 2 by ring]

/-- The derivative of a term in the scale. -/
theorem hasDerivAt_term (m : ℤ) (p : Poly A d) {s : ℝ} (hs : s ≠ 0) (z : Fin d → ℝ) :
    HasDerivAt (fun r => term m p r z)
      (term (m - 1) ((m : ℝ) • p - ∑ i, var i * gaussDeriv i p) s z) s := by
  have h1 : HasDerivAt (fun r : ℝ => r⁻¹ • z) ((-(s ^ 2)⁻¹) • z) s :=
    (hasDerivAt_inv hs).smul_const z
  have h := (hasDerivAt_zpow m s (Or.inl hs)).smul
    ((hasFDerivAt_gaussEval p (s⁻¹ • z)).comp_hasDerivAt s h1)
  refine (show HasDerivAt (fun r => term m p r z) _ s from h).congr_deriv ?_
  simp only [Function.comp_apply, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, term, gaussEval, map_sub,
    map_smul, map_sum, evalAt_var_mul, smul_sub, smul_sum, smul_smul]
  rw [sub_eq_add_neg (G := A), ← sum_neg_distrib]
  simp only [zpow_sub_one₀ hs]
  refine (add_comm _ _).trans ?_
  congr 1
  · congr 1
    ring
  · refine sum_congr rfl fun i _ => ?_
    rw [← neg_smul]
    congr 1
    field_simp

/-- A power of `‖z‖` times a term is bounded by a power of `s`. -/
theorem exists_norm_pow_mul_term_le (m : ℤ) (p : Poly A d) (r : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, 0 < s → ∀ z,
      ‖z‖ ^ r * ‖term m p s z‖ ≤ K * s ^ (m + r) := by
  obtain ⟨K, n, hK, hp⟩ := exists_norm_evalAt_le p
  obtain ⟨L, hL, hg⟩ := exists_pow_mul_gauss_le (d := d) (n + r)
  refine ⟨K * L, by positivity, fun s hs z => ?_⟩
  set w := s⁻¹ • z
  have hz : ‖z‖ = s * ‖w‖ := by
    rw [show w = s⁻¹ • z from rfl, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs]
    field_simp
  have hb : ‖w‖ ^ r * ‖gaussEval p w‖ ≤ K * L := by
    have hn : ‖gaussEval p w‖ = gauss w * ‖evalAt w p‖ := by
      rw [gaussEval, norm_smul, Real.norm_eq_abs, abs_of_pos (gauss_pos w)]
    rw [hn]
    calc ‖w‖ ^ r * (gauss w * ‖evalAt w p‖)
        ≤ (1 + ‖w‖) ^ r * (gauss w * (K * (1 + ‖w‖) ^ n)) := by
          gcongr
          · exact mul_nonneg (gauss_pos w).le (norm_nonneg _)
          · simp
          · exact (gauss_pos w).le
          · exact hp w
      _ = K * ((1 + ‖w‖) ^ (n + r) * gauss w) := by ring
      _ ≤ K * (L * 1) := by
          refine mul_le_mul_of_nonneg_left ((hg w).trans (mul_le_mul_of_nonneg_left ?_ hL)) hK
          exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖w‖])
      _ = K * L := by ring
  rw [term, norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos hs m), hz, mul_pow,
    zpow_add₀ hs.ne', zpow_natCast]
  calc s ^ r * ‖w‖ ^ r * (s ^ m * ‖gaussEval p w‖)
      = (s ^ m * s ^ r) * (‖w‖ ^ r * ‖gaussEval p w‖) := by ring
    _ ≤ (s ^ m * s ^ r) * (K * L) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = K * L * (s ^ m * s ^ r) := by ring

/-- A term is bounded by a lower power of `s` for `s ≤ 1`. -/
theorem exists_norm_term_le {m m₀ : ℤ} (p : Poly A d) (r : ℕ) (h : m₀ ≤ m + r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ z,
      ‖z‖ ^ r * ‖term m p s z‖ ≤ K * s ^ m₀ := by
  obtain ⟨K, hK, hb⟩ := exists_norm_pow_mul_term_le m p r
  exact ⟨K, hK, fun s hs hs1 z => (hb s hs z).trans
    (mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀ hs hs1 h) hK)⟩

/-- A term is smooth in space. -/
theorem contDiff_term (m : ℤ) (p : Poly A d) (s : ℝ) (n : ℕ∞ω) :
    ContDiff ℝ n (term m p s) :=
  ((contDiff_gaussEval p n).comp (contDiff_id.const_smul s⁻¹)).const_smul (s ^ m)

/-- A term is continuous in scale and space jointly, away from scale zero. -/
theorem continuousAt_term (m : ℤ) (p : Poly A d) {s : ℝ} (hs : s ≠ 0) (z : Fin d → ℝ) :
    ContinuousAt (fun q : ℝ × (Fin d → ℝ) => term m p q.1 q.2) (s, z) :=
  (continuousAt_fst.zpow₀ m (Or.inl hs)).smul
    ((contDiff_gaussEval p 0).continuous.continuousAt.comp
      ((continuousAt_fst.inv₀ hs).smul continuousAt_snd))

end HeatParametrix
