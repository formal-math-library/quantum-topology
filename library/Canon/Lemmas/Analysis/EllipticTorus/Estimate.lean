/-
The elliptic estimate and elliptic regularity on Fourier coefficient families.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Canon.Lemmas.Analysis.EllipticTorus.Sequence

/-!
# Elliptic systems on coefficient families

A differential operator of order `m` on the torus sends a coefficient family `c` to the sum over
multi-indices `α` of the convolutions of the coefficients of `b α` with `(2 π i n) ^ α • c n`.
If its part of order `m` is a constant elliptic symbol plus coefficients of small sup norm, that
is, of small operator norm on square summable families, then it satisfies the elliptic estimate
in every integer order and gains `m` orders of regularity.

## Main definitions

* `EllipticTorus.monomial`, `EllipticTorus.deriv`: the multiplier of a multi-index.
* `EllipticTorus.op`: the operator.
* `EllipticTorus.NearlyElliptic`: constant elliptic part of order `m` plus a small perturbation.

## Main results

* `EllipticTorus.NearlyElliptic.exists_estimate`: the estimate in every order.
* `EllipticTorus.NearlyElliptic.sobNorm_ne_top`: the gain of regularity.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

/-- The degree of a multi-index. -/
def degree (α : ι → ℕ) : ℕ := ∑ i, α i

/-- The multiplier `(2 π i n) ^ α` of the derivative with the multi-index `α`. -/
def monomial (α : ι → ℕ) (n : ι → ℤ) : ℂ :=
  ∏ i, (2 * Real.pi * Complex.I * (n i : ℂ)) ^ α i

/-- The coefficients of the derivative with the multi-index `α`. -/
def deriv (α : ι → ℕ) (c : (ι → ℤ) → V) : (ι → ℤ) → V := fun n => monomial α n • c n

/-- The operator with the coefficient kernels `b α`, `α ∈ S`. -/
def op (S : Finset (ι → ℕ)) (b : (ι → ℕ) → (ι → ℤ) → V →L[ℂ] W) (c : (ι → ℤ) → V) :
    (ι → ℤ) → W :=
  ∑ α ∈ S, conv (b α) (deriv α c)

/-- The multiplier of a multi-index grows with its degree. -/
theorem norm_monomial_le (α : ι → ℕ) (n : ι → ℤ) :
    ‖monomial α n‖ ≤ (2 * Real.pi) ^ degree α * weight n ^ degree α := by
  rw [← mul_pow, degree, ← Finset.prod_pow_eq_pow_sum, monomial, norm_prod]
  refine Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  have h : |(n i : ℝ)| ≤ weight n :=
    (Finset.single_le_sum (f := fun j => |(n j : ℝ)|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  simpa [abs_of_pos Real.pi_pos] using
    mul_le_mul_of_nonneg_left h (mul_nonneg zero_le_two Real.pi_pos.le)

/-- A derivative of degree at most `d` loses `d` orders. -/
theorem sobNorm_deriv_le (s : ℤ) {d : ℕ} {α : ι → ℕ} (hd : degree α ≤ d) (c : (ι → ℤ) → V) :
    sobNorm s (deriv α c) ≤ ENNReal.ofReal ((2 * Real.pi) ^ d) * sobNorm (s + d) c := by
  refine sobNorm_le_of_le _ fun n => ?_
  rw [deriv, enorm_smul, ← mul_assoc, ← mul_assoc, ← ofReal_norm,
    ← ENNReal.ofReal_mul (zpow_nonneg (weight_pos n).le _),
    ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  rw [zpow_add₀ (weight_pos n).ne', zpow_natCast, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((norm_monomial_le α n).trans ?_)
    (zpow_nonneg (weight_pos n).le _)
  have hp : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  exact mul_le_mul (pow_le_pow_right₀ hp hd) (pow_le_pow_right₀ (one_le_weight n) hd)
    (pow_nonneg (weight_pos n).le _) (by positivity)

/-- Multiplication by a power of the weight shifts the order. -/
theorem sobNorm_weight_smul (r s : ℤ) (c : (ι → ℤ) → V) :
    sobNorm r (fun n => ((weight n ^ s : ℝ) : ℂ) • c n) = sobNorm (r + s) c := by
  refine congrArg ellTwo (funext fun n => ?_)
  rw [enorm_smul, ← mul_assoc, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (zpow_pos (weight_pos n) _), ← ENNReal.ofReal_mul (zpow_nonneg (weight_pos n).le _),
    zpow_add₀ (weight_pos n).ne']

/-- A multiplier of norm at most one lowers the Sobolev norms. -/
theorem sobNorm_smul_le (s : ℤ) {q : (ι → ℤ) → ℂ} (hq : ∀ n, ‖q n‖ ≤ 1)
    (c : (ι → ℤ) → V) : sobNorm s (fun n => q n • c n) ≤ sobNorm s c :=
  ellTwo_mono fun n => mul_le_mul' le_rfl (by
    rw [enorm_smul]
    exact mul_le_of_le_one_left' (by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.2 (hq n)))

/-- The operator loses at most `m` orders. -/
theorem sobNorm_op_le (s : ℤ) {m : ℕ} {S : Finset (ι → ℕ)} (hS : ∀ α ∈ S, degree α ≤ m)
    (b : (ι → ℕ) → (ι → ℤ) → V →L[ℂ] W) (c : (ι → ℤ) → V) :
    sobNorm s (op S b c) ≤ (∑ α ∈ S, kerNorm s.natAbs (b α)) *
      ENNReal.ofReal ((2 * Real.pi) ^ m) * sobNorm (s + m) c := by
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (sobNorm_sum_le _ _ _).trans (Finset.sum_le_sum fun α hα => ?_)
  rw [mul_assoc]
  exact (sobNorm_conv_le _ _ _).trans (mul_le_mul' le_rfl (sobNorm_deriv_le _ (hS α hα) c))

/-- A system of order `m`: a constant part `A`, elliptic in degree `m`, the perturbations `e` of
the coefficients of degree `m`, small on square summable families, and the kernels `b` of lower
degree. -/
structure NearlyElliptic (ι : Type*) [Fintype ι] (V W : Type*) [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] where
  /-- The order. -/
  order : ℕ
  /-- The order is positive. -/
  order_pos : 0 < order
  /-- The multi-indices of degree `order` in use. -/
  top : Finset (ι → ℕ)
  /-- The multi-indices of lower degree in use. -/
  low : Finset (ι → ℕ)
  /-- The degree of the leading multi-indices. -/
  degree_top : ∀ α ∈ top, degree α = order
  /-- The degree of the other multi-indices. -/
  degree_low : ∀ α ∈ low, degree α < order
  /-- The constant leading coefficients. -/
  A : (ι → ℕ) → V →L[ℂ] W
  /-- The perturbations of the leading coefficients. -/
  e : (ι → ℕ) → (ι → ℤ) → V →L[ℂ] W
  /-- The coefficients of lower degree. -/
  b : (ι → ℕ) → (ι → ℤ) → V →L[ℂ] W
  /-- The perturbations decay rapidly. -/
  rapid_e : ∀ α ∈ top, ∀ r, kerNorm r (e α) ≠ ⊤
  /-- The coefficients decay rapidly. -/
  rapid_b : ∀ α ∈ low, ∀ r, kerNorm r (b α) ≠ ⊤
  /-- The constant of ellipticity. -/
  c₀ : ℝ≥0
  /-- The constant part is elliptic. -/
  elliptic : ∀ n v, weight n ^ order * ‖v‖ ≤
    c₀ * (‖∑ α ∈ top, monomial α n • A α v‖ + ‖v‖)
  /-- The size of the perturbation. -/
  ε : ℝ≥0
  /-- The perturbations are small on square summable families. -/
  small : ∀ α ∈ top, ∀ w, sobNorm 0 (conv (e α) w) ≤ ε * sobNorm 0 w
  /-- The perturbation is small against the constant of ellipticity. -/
  small_enough : c₀ * ε * top.card * (2 * NNReal.pi) ^ order ≤ 1 / 2

namespace NearlyElliptic

variable (P : NearlyElliptic ι V W)

/-- The image of a coefficient family under the system. -/
def apply (c : (ι → ℤ) → V) : (ι → ℤ) → W :=
  (fun n => ∑ α ∈ P.top, monomial α n • P.A α (c n)) + op P.top P.e c + op P.low P.b c

/-- The constant part controls `order` orders. -/
theorem sobNorm_le_constPart (s : ℤ) (c : (ι → ℤ) → V) :
    sobNorm (s + P.order) c ≤ P.c₀ *
      (sobNorm s (fun n => ∑ α ∈ P.top, monomial α n • P.A α (c n)) + sobNorm s c) := by
  refine (ellTwo_mono fun n => ?_).trans ((ellTwo_const_mul (P.c₀ : ℝ≥0∞) _).trans_le
    (mul_le_mul' le_rfl (ellTwo_add_le _ _)))
  rw [← mul_add, zpow_add₀ (weight_pos n).ne', zpow_natCast,
    ENNReal.ofReal_mul (zpow_nonneg (weight_pos n).le _), mul_assoc, mul_left_comm (P.c₀ : ℝ≥0∞)]
  refine mul_le_mul' le_rfl ?_
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (pow_nonneg (weight_pos n).le _),
    ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul P.c₀.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (P.elliptic n (c n))

end NearlyElliptic

section complete

variable [CompleteSpace W]

/-- A kernel with finite weighted sum is summable against a family of finite norm. -/
theorem summable_conv {s : ℤ} {b : (ι → ℤ) → V →L[ℂ] W} {c : (ι → ℤ) → V}
    (hb : kerNorm s.natAbs b ≠ ⊤) (hc : sobNorm s c ≠ ⊤) (n : ι → ℤ) :
    Summable fun m => b (n - m) (c m) := by
  refine Summable.of_enorm fun htop => ?_
  have h1 : ∑' m, ENNReal.ofReal (weight (n - m) ^ s.natAbs) * ‖b (n - m)‖ₑ *
      (ENNReal.ofReal (weight m ^ s) * ‖c m‖ₑ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (le_ellTwo (fun n => ∑' m,
      ENNReal.ofReal (weight (n - m) ^ s.natAbs) * ‖b (n - m)‖ₑ *
        (ENNReal.ofReal (weight m ^ s) * ‖c m‖ₑ)) n)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hb hc)
      (ellTwo_conv_le (fun k => ENNReal.ofReal (weight k ^ s.natAbs) * ‖b k‖ₑ)
        (fun m => ENNReal.ofReal (weight m ^ s) * ‖c m‖ₑ))
  have h2 : ENNReal.ofReal (weight n ^ s) * ∑' m, ‖b (n - m) (c m)‖ₑ ≤
      ∑' m, ENNReal.ofReal (weight (n - m) ^ s.natAbs) * ‖b (n - m)‖ₑ *
        (ENNReal.ofReal (weight m ^ s) * ‖c m‖ₑ) := by
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun m => ?_
    calc ENNReal.ofReal (weight n ^ s) * ‖b (n - m) (c m)‖ₑ
        ≤ ENNReal.ofReal (weight (n - m) ^ s.natAbs * weight m ^ s) *
            (‖b (n - m)‖ₑ * ‖c m‖ₑ) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (weight_zpow_le s n m))
            ((b (n - m)).le_opENorm _)
      _ = _ := by rw [ENNReal.ofReal_mul (pow_nonneg (weight_pos _).le _)]; ring
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (zpow_pos (weight_pos n) _)).ne'] at h2
  exact h1 (top_le_iff.1 h2)

/-- A multiplier and a convolution commute up to the kernel weighted by the variation of the
multiplier. -/
theorem conv_smul {s : ℤ} {b : (ι → ℤ) → V →L[ℂ] W} {c : (ι → ℤ) → V} (q : (ι → ℤ) → ℂ)
    (hb : kerNorm s.natAbs b ≠ ⊤) (hc : sobNorm s c ≠ ⊤) {t : ℤ}
    (hb' : kerNorm t.natAbs b ≠ ⊤) (hqc : sobNorm t (fun m => q m • c m) ≠ ⊤) :
    (fun n => q n • conv b c n) =
      conv b (fun m => q m • c m) + fun n => ∑' m, (q n - q m) • b (n - m) (c m) := by
  funext n
  have h1 := (summable_conv hb hc n).const_smul (q n)
  have h2 := summable_conv hb' hqc n
  have h3 : (fun m => (q n - q m) • b (n - m) (c m)) =
      fun m => q n • b (n - m) (c m) - b (n - m) (q m • c m) :=
    funext fun m => by rw [map_smul, sub_smul]
  rw [Pi.add_apply, h3, h1.tsum_sub h2, (summable_conv hb hc n).tsum_const_smul]
  simp only [conv, add_sub_cancel]

/-- A kernel which is small on square summable families is small in every order, up to one
order less. -/
theorem sobNorm_conv_le_of_small (s : ℤ) {b : (ι → ℤ) → V →L[ℂ] W} {ε : ℝ≥0∞}
    (hb : ∀ r, kerNorm r b ≠ ⊤) (hε : ∀ w, sobNorm 0 (conv b w) ≤ ε * sobNorm 0 w)
    {c : (ι → ℤ) → V} (hc : sobNorm s c ≠ ⊤) :
    sobNorm s (conv b c) ≤ ε * sobNorm s c +
      ENNReal.ofReal s.natAbs * kerNorm (2 * s.natAbs) b * sobNorm (s - 1) c := by
  have hqc : sobNorm 0 (fun m => ((weight m ^ s : ℝ) : ℂ) • c m) ≠ ⊤ := by
    rwa [sobNorm_weight_smul, zero_add]
  have e : sobNorm s (conv b c) =
      sobNorm 0 (fun n => ((weight n ^ s : ℝ) : ℂ) • conv b c n) := by
    rw [sobNorm_weight_smul, zero_add]
  rw [e, conv_smul _ (hb _) hc (hb _) hqc]
  refine (sobNorm_add_le _ _ _).trans (add_le_add ?_ ?_)
  · refine (hε _).trans_eq ?_
    rw [sobNorm_weight_smul, zero_add]
  · have h := sobNorm_commutator_le (s := 0) (t := s - 1) (p := 2 * s.natAbs)
      (C := (s.natAbs : ℝ)) (Nat.cast_nonneg _) (fun m => ((weight m ^ s : ℝ) : ℂ))
      (fun n m => by
        rw [zpow_zero, one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact abs_weight_zpow_sub_le s n m) b c
    simpa using h

namespace NearlyElliptic

variable (P : NearlyElliptic ι V W)

/-- The elliptic estimate, in every order. -/
theorem exists_estimate (s : ℤ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ c : (ι → ℤ) → V,
    sobNorm (s + P.order) c ≠ ⊤ →
      sobNorm (s + P.order) c ≤ C * (sobNorm s (P.apply c) + sobNorm (s + P.order - 1) c) := by
  classical
  have hm := P.order_pos
  set m := P.order
  set K := ENNReal.ofReal ((2 * Real.pi) ^ m)
  set Ct := ∑ α ∈ P.top, ENNReal.ofReal s.natAbs * kerNorm (2 * s.natAbs) (P.e α) * K
  set Cl := (∑ α ∈ P.low, kerNorm s.natAbs (P.b α)) * ENNReal.ofReal ((2 * Real.pi) ^ (m - 1))
  set R := (P.c₀ : ℝ≥0∞) * (1 + Ct + Cl)
  refine ⟨2 * R, ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ?_⟩, ?_⟩)), ?_⟩
  · exact ENNReal.sum_ne_top.2 fun α hα => ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (P.rapid_e α hα _)) ENNReal.ofReal_ne_top
  · exact ENNReal.mul_ne_top (ENNReal.sum_ne_top.2 fun α hα => P.rapid_b α hα _)
      ENNReal.ofReal_ne_top
  intro c hc
  set N := sobNorm (s + (m : ℤ)) c
  set M := sobNorm (s + (m : ℤ) - 1) c
  have htop : sobNorm s (op P.top P.e c) ≤ P.top.card * (P.ε * K) * N + Ct * M := by
    refine (sobNorm_sum_le _ _ _).trans ?_
    have h : ∀ α ∈ P.top, sobNorm s (conv (P.e α) (deriv α c)) ≤
        P.ε * K * N + ENNReal.ofReal s.natAbs * kerNorm (2 * s.natAbs) (P.e α) * K * M := by
      intro α hα
      have hd := sobNorm_deriv_le s (P.degree_top α hα).le c
      have hd1 : sobNorm (s - 1) (deriv α c) ≤ K * M := by
        refine (sobNorm_deriv_le (s - 1) (P.degree_top α hα).le c).trans_eq ?_
        rw [show s - 1 + (m : ℤ) = s + m - 1 by ring]
      refine (sobNorm_conv_le_of_small s (P.rapid_e α hα) (P.small α hα)
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc) hd)).trans ?_
      exact (add_le_add (mul_le_mul' le_rfl hd) (mul_le_mul' le_rfl hd1)).trans_eq (by ring)
    refine (Finset.sum_le_sum h).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
    ring
  have hlow : sobNorm s (op P.low P.b c) ≤ Cl * M := by
    refine (sobNorm_op_le s (m := m - 1) (fun α hα => ?_) _ _).trans_eq ?_
    · have := P.degree_low α hα
      omega
    · rw [show s + ((m - 1 : ℕ) : ℤ) = s + m - 1 by omega]
  have hsM : sobNorm s c ≤ M := sobNorm_mono (by omega) c
  have hconst : sobNorm s (fun n => ∑ α ∈ P.top, monomial α n • P.A α (c n)) ≤
      sobNorm s (P.apply c) + (P.top.card * (P.ε * K) * N + Ct * M) + Cl * M := by
    have : (fun n => ∑ α ∈ P.top, monomial α n • P.A α (c n)) =
        P.apply c - op P.top P.e c - op P.low P.b c := by
      rw [apply]; abel
    rw [this]
    exact (sobNorm_sub_le _ _ _).trans
      (add_le_add ((sobNorm_sub_le _ _ _).trans (add_le_add le_rfl htop)) hlow)
  have hhalf : (P.c₀ : ℝ≥0∞) * (P.top.card * (P.ε * K)) ≤ 2⁻¹ := by
    have hK : K = (((2 * NNReal.pi) ^ m : ℝ≥0) : ℝ≥0∞) := by
      simp only [K, ← ENNReal.ofReal_coe_nnreal]
      congr 1
    rw [hK, ← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
      show (2 : ℝ≥0∞)⁻¹ = (((1 : ℝ≥0) / 2 : ℝ≥0) : ℝ≥0∞) by simp, ENNReal.coe_le_coe]
    exact le_trans (le_of_eq (by ring)) P.small_enough
  have hX : sobNorm s (P.apply c) + (Ct * M + Cl * M + M) ≤
      (1 + Ct + Cl) * (sobNorm s (P.apply c) + M) := by
    calc sobNorm s (P.apply c) + (Ct * M + Cl * M + M)
        = sobNorm s (P.apply c) + (1 + Ct + Cl) * M := by ring
      _ ≤ (1 + Ct + Cl) * sobNorm s (P.apply c) + (1 + Ct + Cl) * M :=
          add_le_add (le_mul_of_one_le_left' (le_add_right (le_add_right le_rfl))) le_rfl
      _ = _ := (mul_add _ _ _).symm
  have hN : N ≤ R * (sobNorm s (P.apply c) + M) + 2⁻¹ * N := by
    calc N ≤ P.c₀ * (sobNorm s (P.apply c) + (P.top.card * (P.ε * K) * N + Ct * M) + Cl * M
          + M) := (P.sobNorm_le_constPart s c).trans
            (mul_le_mul' le_rfl (add_le_add hconst hsM))
      _ = P.c₀ * (sobNorm s (P.apply c) + (Ct * M + Cl * M + M)) +
          (P.c₀ * (P.top.card * (P.ε * K))) * N := by ring
      _ ≤ P.c₀ * ((1 + Ct + Cl) * (sobNorm s (P.apply c) + M)) + 2⁻¹ * N :=
          add_le_add (mul_le_mul' le_rfl hX) (mul_le_mul' hhalf le_rfl)
      _ = _ := by ring
  have h2 : (2⁻¹ : ℝ≥0∞) * N ≠ ⊤ := ENNReal.mul_ne_top (by simp) hc
  have h3 : 2⁻¹ * N ≤ R * (sobNorm s (P.apply c) + M) := by
    refine (ENNReal.add_le_add_iff_right h2).1 (le_trans ?_ hN)
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  calc N = 2 * (2⁻¹ * N) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * (R * (sobNorm s (P.apply c) + M)) := mul_le_mul' le_rfl h3
    _ = _ := by ring

/-- The regularising multiplier `1 / (1 + δ J)`. -/
def damp (δ : ℝ) (n : ι → ℤ) : ℝ := (1 + δ * weight n)⁻¹

/-- The damping multipliers vary, uniformly in `δ`, by one order less. -/
theorem abs_damp_sub_le {δ : ℝ} (hδ : 0 ≤ δ) (n m : ι → ℤ) :
    |damp δ n - damp δ m| ≤ weight (n - m) * (weight m)⁻¹ := by
  have hn : 0 < 1 + δ * weight n := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg hδ (weight_pos n).le)
  have hm : 0 < 1 + δ * weight m := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg hδ (weight_pos m).le)
  rw [damp, damp, inv_sub_inv hn.ne' hm.ne', abs_div, add_sub_add_left_eq_sub, ← mul_sub,
    abs_mul, abs_of_nonneg hδ, abs_of_pos (mul_pos hn hm), div_le_iff₀ (mul_pos hn hm),
    ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (weight_pos m), abs_sub_comm]
  calc δ * |weight n - weight m| * weight m ≤ weight (n - m) * (δ * weight m) := by
        rw [mul_comm δ, mul_assoc]
        exact mul_le_mul_of_nonneg_right (abs_weight_sub_le n m)
          (mul_nonneg hδ (weight_pos m).le)
    _ ≤ weight (n - m) * ((1 + δ * weight n) * (1 + δ * weight m)) := by
        refine mul_le_mul_of_nonneg_left ?_ (weight_pos _).le
        nlinarith [mul_nonneg (mul_nonneg hδ (weight_pos n).le) hm.le]

/-- Elliptic regularity on coefficient families. -/
theorem sobNorm_ne_top (s : ℤ) {c : (ι → ℤ) → V}
    (hc : sobNorm (s + P.order - 1) c ≠ ⊤) (hPc : sobNorm s (P.apply c) ≠ ⊤) :
    sobNorm (s + P.order) c ≠ ⊤ := by
  classical
  have hm := P.order_pos
  set m := P.order
  obtain ⟨C, hC, hest⟩ := P.exists_estimate s
  set S : ℤ := s + m
  set K := ENNReal.ofReal ((2 * Real.pi) ^ m)
  set Kt := ∑ α ∈ P.top, kerNorm (s.natAbs + 1) (P.e α) * K
  set Kl := ∑ α ∈ P.low, kerNorm (s.natAbs + 1) (P.b α) * K
  set B := C * (sobNorm s (P.apply c) + Kt * sobNorm (S - 1) c + Kl * sobNorm (S - 1) c +
    sobNorm (S - 1) c)
  have hB : B ≠ ⊤ := by
    refine ENNReal.mul_ne_top hC (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
      ⟨ENNReal.add_ne_top.2 ⟨hPc, ?_⟩, ?_⟩, hc⟩)
    · exact ENNReal.mul_ne_top (ENNReal.sum_ne_top.2 fun α hα =>
        ENNReal.mul_ne_top (P.rapid_e α hα _) ENNReal.ofReal_ne_top) hc
    · exact ENNReal.mul_ne_top (ENNReal.sum_ne_top.2 fun α hα =>
        ENNReal.mul_ne_top (P.rapid_b α hα _) ENNReal.ofReal_ne_top) hc
  suffices key : ∀ δ : ℝ, 0 < δ → sobNorm S (fun n => (damp δ n : ℂ) • c n) ≤ B by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (a := 2) ENNReal.ofNat_ne_top hB) ?_
    rw [show sobNorm S c = (∑' n, (ENNReal.ofReal (weight n ^ S) * ‖c n‖ₑ) ^ (2 : ℝ)) ^
      (1 / 2 : ℝ) from rfl, one_div, ENNReal.rpow_inv_le_iff (by norm_num),
      ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    set M : ℝ := 1 + ∑ n ∈ F, weight n
    have hM : 0 < M := add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun n _ => (weight_pos n).le)
    have hdamp : ∀ n ∈ F, ENNReal.ofReal (weight n ^ S) * ‖c n‖ₑ ≤
        2 * (ENNReal.ofReal (weight n ^ S) * ‖(damp (ι := ι) M⁻¹ n : ℂ) • c n‖ₑ) := by
      intro n hn
      have h1 : M⁻¹ * weight n ≤ 1 := by
        rw [inv_mul_le_iff₀ hM, mul_one]
        exact le_add_of_nonneg_of_le zero_le_one
          (Finset.single_le_sum (fun k _ => (weight_pos k).le) hn)
      have h2 : (1 : ℝ) / 2 ≤ damp M⁻¹ n := by
        rw [damp, one_div]
        exact inv_anti₀ (add_pos_of_pos_of_nonneg one_pos
          (mul_nonneg (inv_nonneg.2 hM.le) (weight_pos n).le)) (by linarith)
      rw [enorm_smul, mul_left_comm 2, ← mul_assoc (2 : ℝ≥0∞)]
      refine mul_le_mul' le_rfl (le_mul_of_one_le_left' ?_)
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith),
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two,
        ENNReal.one_le_ofReal]
      linarith
    calc ∑ n ∈ F, (ENNReal.ofReal (weight n ^ S) * ‖c n‖ₑ) ^ (2 : ℝ)
        ≤ ∑ n ∈ F, (2 * (ENNReal.ofReal (weight n ^ S) * ‖(damp (ι := ι) M⁻¹ n : ℂ) • c n‖ₑ)) ^
            (2 : ℝ) :=
          Finset.sum_le_sum fun n hn => ENNReal.rpow_le_rpow (hdamp n hn) zero_le_two
      _ ≤ ∑' n, (2 * (ENNReal.ofReal (weight n ^ S) * ‖(damp (ι := ι) M⁻¹ n : ℂ) • c n‖ₑ)) ^
            (2 : ℝ) := ENNReal.sum_le_tsum F
      _ = (2 * sobNorm S (fun n => (damp (ι := ι) M⁻¹ n : ℂ) • c n)) ^ (2 : ℝ) := by
          rw [sobNorm, ← ellTwo_const_mul, ellTwo, ← ENNReal.rpow_mul]
          norm_num
      _ ≤ (2 * B) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (key _ (inv_pos.2 hM))) zero_le_two
  intro δ hδ
  set q : (ι → ℤ) → ℂ := fun n => ((damp δ n : ℝ) : ℂ)
  set d : (ι → ℤ) → V := fun n => q n • c n
  have hq0 : ∀ n : ι → ℤ, 0 ≤ damp δ n := fun n =>
    inv_nonneg.2 (add_nonneg zero_le_one (mul_nonneg hδ.le (weight_pos n).le))
  have hq1 : ∀ n, ‖q n‖ ≤ 1 := fun n => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hq0 n)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg hδ.le (weight_pos n).le))
  have hgain : sobNorm S d ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc)
      (sobNorm_le_of_le (t := S - 1) (d := c) (ENNReal.ofReal δ⁻¹) fun n => ?_)
    simp only [d, enorm_smul]
    rw [← mul_assoc, ← mul_assoc, ← ofReal_norm,
      ← ENNReal.ofReal_mul (zpow_nonneg (weight_pos n).le _),
      ← ENNReal.ofReal_mul (inv_nonneg.2 hδ.le)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hq0 n),
      show S = S - 1 + 1 by ring, zpow_add₀ (weight_pos n).ne', zpow_one,
      add_sub_cancel_right, mul_comm δ⁻¹, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg (weight_pos n).le _)
    rw [damp, ← div_eq_mul_inv, div_le_iff₀ (by nlinarith [weight_pos n]), mul_add, mul_one,
      ← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]
    exact le_add_of_nonneg_left (inv_nonneg.2 hδ.le)
  have hcomm : ∀ (α : ι → ℕ) (k : (ι → ℤ) → V →L[ℂ] W), degree α ≤ m → (∀ r, kerNorm r k ≠ ⊤) →
      sobNorm s (conv k (deriv α d) - fun n => q n • conv k (deriv α c) n) ≤
        kerNorm (s.natAbs + 1) k * K * sobNorm (S - 1) c := by
    intro α k hα hk
    have e : deriv α d = fun n => q n • deriv α c n :=
      funext fun n => smul_comm (monomial α n) (q n) (c n)
    have hd : sobNorm (s - 1) (deriv α c) ≤ K * sobNorm (S - 1) c := by
      refine (sobNorm_deriv_le (s - 1) hα c).trans_eq ?_
      rw [show s - 1 + (m : ℤ) = S - 1 by simp only [S]; ring]
    have h1 := conv_smul (s := s - 1) (t := s - 1) (b := k) (c := deriv α c) q (hk _)
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc) hd) (hk _)
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc)
        ((sobNorm_smul_le (s - 1) hq1 (deriv α c)).trans hd))
    rw [e, h1, sub_add_cancel_left, sobNorm_neg]
    have h2 := sobNorm_commutator_le (s := s) (t := s - 1) (p := 1) (C := 1) zero_le_one q
      (fun n' m' => by
        rw [one_mul, pow_one, zpow_sub_one₀ (weight_pos m').ne', ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (abs_damp_sub_le hδ.le n' m')
          (zpow_nonneg (weight_pos m').le _)) k (deriv α c)
    rw [ENNReal.ofReal_one, one_mul] at h2
    refine h2.trans ((mul_le_mul' le_rfl hd).trans_eq ?_)
    ring
  have hP : sobNorm s (P.apply d) ≤ sobNorm s (P.apply c) + Kt * sobNorm (S - 1) c +
      Kl * sobNorm (S - 1) c := by
    have e : P.apply d = (fun n => q n • P.apply c n) +
        (∑ α ∈ P.top, (conv (P.e α) (deriv α d) - fun n => q n • conv (P.e α) (deriv α c) n)) +
        ∑ α ∈ P.low, (conv (P.b α) (deriv α d) - fun n => q n • conv (P.b α) (deriv α c) n) := by
      funext n
      simp only [apply, op, d, Pi.add_apply, Finset.sum_apply, Pi.sub_apply, smul_add,
        Finset.smul_sum, Finset.sum_sub_distrib, map_smul]
      simp only [smul_comm (q n) (monomial _ n)]
      abel
    rw [e]
    refine (sobNorm_add_le _ _ _).trans (add_le_add ((sobNorm_add_le _ _ _).trans
      (add_le_add (sobNorm_smul_le _ hq1 _) ?_)) ?_)
    · refine (sobNorm_sum_le _ _ _).trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun α hα =>
        hcomm α _ (P.degree_top α hα).le (P.rapid_e α hα)
    · refine (sobNorm_sum_le _ _ _).trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun α hα =>
        hcomm α _ (P.degree_low α hα).le (P.rapid_b α hα)
  refine (hest d hgain).trans (mul_le_mul' le_rfl ?_)
  exact add_le_add hP (sobNorm_smul_le _ hq1 _)

end NearlyElliptic

end complete

end EllipticTorus
