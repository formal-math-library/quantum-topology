/-
Polynomials in several real variables with coefficients in an algebra, for heat parametrices.
-/
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Polynomials with coefficients in an algebra

The coefficients of a heat parametrix are polynomials in the rescaled space variable with values
in an algebra of endomorphisms, which need not be commutative.  They are elements of the monoid
algebra of `Fin d → ℕ`; the variables are central.  This file gives their evaluation, their
partial derivatives, their growth, and the polynomials whose coefficients lie in a submodule.
-/

open Finset AddMonoidAlgebra
open scoped ContDiff

noncomputable section

namespace HeatParametrix

/-- Polynomials in `d` central variables with coefficients in `A`. -/
abbrev Poly (A : Type*) [Semiring A] (d : ℕ) : Type _ := AddMonoidAlgebra A (Fin d → ℕ)

variable {A : Type*} [Ring A] [Algebra ℝ A] {d : ℕ}

/-- The value `w ^ α` of a monomial. -/
def monoVal (w : Fin d → ℝ) (α : Fin d → ℕ) : ℝ := ∏ i, w i ^ α i

/-- The total degree `|α|` of a monomial. -/
def deg (α : Fin d → ℕ) : ℕ := ∑ i, α i

/-- The total degree is additive. -/
theorem deg_add (α β : Fin d → ℕ) : deg (α + β) = deg α + deg β := sum_add_distrib

/-- The degree of a power of one variable. -/
theorem deg_single (i : Fin d) (k : ℕ) : deg (Pi.single i k) = k := by
  simp [deg, Finset.sum_pi_single']

/-- Lowering one exponent lowers the degree. -/
theorem deg_sub_single_add {α : Fin d → ℕ} {i : Fin d} {k : ℕ} (h : k ≤ α i) :
    deg (α - Pi.single i k) + k = deg α := by
  have hα : α = (α - Pi.single i k) + Pi.single i k := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp [Nat.sub_add_cancel h]
    · simp [hj]
  have hd := deg_add (α - Pi.single i k) (Pi.single i k)
  rw [← hα, deg_single] at hd
  exact hd.symm

/-- Monomial values multiply. -/
theorem monoVal_add (w : Fin d → ℝ) (α β : Fin d → ℕ) :
    monoVal w (α + β) = monoVal w α * monoVal w β := by
  simp [monoVal, pow_add, prod_mul_distrib]

/-- The constant monomial has value one. -/
theorem monoVal_zero (w : Fin d → ℝ) : monoVal w (0 : Fin d → ℕ) = 1 := by simp [monoVal]

/-- The value of a single variable. -/
theorem monoVal_single (w : Fin d → ℝ) (i : Fin d) : monoVal w (Pi.single i 1) = w i := by
  rw [monoVal, Finset.prod_eq_single i] <;> simp +contextual

/-- A monomial of degree `|α|` scales by the `|α|`-th power. -/
theorem monoVal_smul (s : ℝ) (w : Fin d → ℝ) (α : Fin d → ℕ) :
    monoVal (s • w) α = s ^ deg α * monoVal w α := by
  simp [monoVal, deg, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]

/-- A monomial grows at most like `(1 + ‖w‖) ^ |α|`. -/
theorem abs_monoVal_le (w : Fin d → ℝ) (α : Fin d → ℕ) :
    |monoVal w α| ≤ (1 + ‖w‖) ^ deg α := by
  rw [monoVal, deg, ← prod_pow_eq_pow_sum, abs_prod]
  refine prod_le_prod (fun i _ => abs_nonneg _) fun i _ => ?_
  rw [abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  have := norm_le_pi_norm w i
  simp only [Real.norm_eq_abs] at this
  linarith

/-- The linear map on polynomials with prescribed values on each monomial. -/
def polyLift {M : Type*} [AddCommMonoid M] [Module ℝ M] (f : (Fin d → ℕ) → A →ₗ[ℝ] M) :
    Poly A d →ₗ[ℝ] M :=
  (Finsupp.lsum ℝ f).comp (coeffLinearEquiv ℝ).toLinearMap

/-- The value of `polyLift` on a monomial. -/
@[simp] theorem polyLift_single {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (f : (Fin d → ℕ) → A →ₗ[ℝ] M) (α : Fin d → ℕ) (a : A) :
    polyLift f (single α a) = f α a := by
  simp [polyLift]

/-- A linear map of polynomials is determined by its values on monomials. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module ℝ M] {f g : Poly A d →ₗ[ℝ] M}
    (h : ∀ α a, f (single α a) = g (single α a)) : f = g :=
  LinearMap.ext fun p => p.induction_linear (by simp) (fun p q hp hq => by simp [hp, hq]) h

/-- The value of a polynomial at `w`. -/
def evalAt (w : Fin d → ℝ) : Poly A d →ₗ[ℝ] A := polyLift fun α => monoVal w α • LinearMap.id

/-- The value of a monomial with coefficient `a`. -/
@[simp] theorem evalAt_single (w : Fin d → ℝ) (α : Fin d → ℕ) (a : A) :
    evalAt w (single α a) = monoVal w α • a := by
  simp [evalAt]

/-- Evaluation is multiplicative: the variables are central. -/
theorem evalAt_mul (w : Fin d → ℝ) (p q : Poly A d) :
    evalAt w (p * q) = evalAt w p * evalAt w q := by
  induction p using induction_linear with
  | zero => simp
  | add p p' hp hp' => simp [add_mul, hp, hp']
  | single α a =>
    induction q using induction_linear with
    | zero => simp
    | add q q' hq hq' => simp [mul_add, hq, hq']
    | single β b => simp [single_mul_single, monoVal_add, smul_smul, mul_comm]

/-- The value of the constant polynomial one. -/
@[simp] theorem evalAt_one (w : Fin d → ℝ) : evalAt w (1 : Poly A d) = 1 := by
  rw [AddMonoidAlgebra.one_def, evalAt_single, monoVal_zero, one_smul]

/-- The variable `w i` as a polynomial. -/
def var (i : Fin d) : Poly A d := single (Pi.single i 1) 1

/-- The value of a variable. -/
theorem evalAt_var_mul (w : Fin d → ℝ) (i : Fin d) (p : Poly A d) :
    evalAt w (var i * p) = w i • evalAt w p := by
  rw [evalAt_mul, var, evalAt_single, monoVal_single, smul_mul_assoc, one_mul]

/-- The partial derivative of a polynomial. -/
def pderiv (i : Fin d) : Poly A d →ₗ[ℝ] Poly A d :=
  polyLift fun α => (α i : ℝ) •
    ((coeffLinearEquiv ℝ).symm.toLinearMap.comp (Finsupp.lsingle (α - Pi.single i 1)))

/-- The partial derivative of a monomial. -/
@[simp] theorem pderiv_single (i : Fin d) (α : Fin d → ℕ) (a : A) :
    pderiv i (single α a) = single (α - Pi.single i 1) ((α i : ℝ) • a) := by
  simp [pderiv]

/-- A constant factor on the right passes through a partial derivative. -/
theorem pderiv_mul_const (i : Fin d) (p : Poly A d) (a : A) :
    pderiv i (p * single 0 a) = pderiv i p * single 0 a := by
  induction p using induction_linear with
  | zero => simp
  | add p q hp hq => simp [add_mul, hp, hq]
  | single α b => simp [single_mul_single]

/-- The coefficients of the polynomial all lie in `S`. -/
def CoeffsIn (S : Submodule ℝ A) : Submodule ℝ (Poly A d) where
  carrier := {p | ∀ α, p.coeff α ∈ S}
  add_mem' hp hq α := by simpa using S.add_mem (hp α) (hq α)
  zero_mem' α := by simp
  smul_mem' c p hp α := by simpa using S.smul_mem c (hp α)

/-- Membership in `CoeffsIn`. -/
theorem mem_coeffsIn {S : Submodule ℝ A} {p : Poly A d} :
    p ∈ CoeffsIn S ↔ ∀ α, p.coeff α ∈ S :=
  Iff.rfl

/-- A monomial with coefficient in `S`. -/
theorem single_mem_coeffsIn {S : Submodule ℝ A} {α : Fin d → ℕ} {a : A} (h : a ∈ S) :
    single α a ∈ CoeffsIn (d := d) S := fun β => by
  simp only [coeff_single, Finsupp.single_apply]
  split <;> simp [h]

/-- Larger submodules have larger coefficient spaces. -/
theorem coeffsIn_mono {S T : Submodule ℝ A} (h : S ≤ T) :
    CoeffsIn (d := d) S ≤ CoeffsIn T :=
  fun _ hp α => h (hp α)

/-- Induction on the monomials of a polynomial with coefficients in `S`. -/
theorem coeffsIn_induction {S : Submodule ℝ A} {motive : Poly A d → Prop} {p : Poly A d}
    (hp : p ∈ CoeffsIn S) (zero : motive 0) (add : ∀ p q, motive p → motive q → motive (p + q))
    (mono : ∀ α a, a ∈ S → motive (single α a)) : motive p := by
  have key : ∀ (c : (Fin d → ℕ) →₀ A), (∀ α, c α ∈ S) → motive (ofCoeff c) := by
    intro c
    induction c using Finsupp.induction with
    | zero => exact fun _ => by simpa using zero
    | single_add α a c hα _ ih =>
      intro h
      rw [ofCoeff_add]
      refine add _ _ ?_ (ih fun β => ?_)
      · exact mono α a (by simpa [Finsupp.notMem_support_iff.1 hα] using h α)
      · rcases eq_or_ne β α with rfl | hβ
        · simp [Finsupp.notMem_support_iff.1 hα]
        · simpa [Finsupp.single_apply, hβ.symm] using h β
  simpa using key p.coeff hp

/-- A linear map respecting the submodules on monomials respects the coefficient spaces. -/
theorem map_mem_coeffsIn {S T : Submodule ℝ A} {f : Poly A d →ₗ[ℝ] Poly A d}
    (h : ∀ α a, a ∈ S → f (single α a) ∈ CoeffsIn T) {p : Poly A d} (hp : p ∈ CoeffsIn S) :
    f p ∈ CoeffsIn T :=
  coeffsIn_induction (motive := fun p => f p ∈ CoeffsIn T) hp (by simp)
    (fun p q hp hq => by simpa using add_mem hp hq) h

/-- Partial derivatives preserve coefficient spaces. -/
theorem pderiv_mem_coeffsIn {S : Submodule ℝ A} (i : Fin d) {p : Poly A d}
    (hp : p ∈ CoeffsIn S) : pderiv i p ∈ CoeffsIn S :=
  map_mem_coeffsIn (fun α a ha => by
    rw [pderiv_single]; exact single_mem_coeffsIn (S.smul_mem _ ha)) hp

/-- Products of coefficient spaces. -/
theorem mul_mem_coeffsIn {S T U : Submodule ℝ A} (h : ∀ a ∈ S, ∀ b ∈ T, a * b ∈ U)
    {p q : Poly A d} (hp : p ∈ CoeffsIn S) (hq : q ∈ CoeffsIn T) : p * q ∈ CoeffsIn U := by
  refine coeffsIn_induction (motive := fun p => p * q ∈ CoeffsIn U) hp (by simp) (fun p p' hp hp' => by simpa [add_mul] using add_mem hp hp')
    fun α a ha => ?_
  refine coeffsIn_induction (motive := fun q => single α a * q ∈ CoeffsIn U) hq (by simp) (fun q q' hq hq' => by simpa [mul_add] using add_mem hq hq')
    fun β b hb => ?_
  rw [single_mul_single]
  exact single_mem_coeffsIn (h a ha b hb)

/-- Multiplication by a variable preserves coefficient spaces. -/
theorem var_mul_mem_coeffsIn {S : Submodule ℝ A} (i : Fin d) {p : Poly A d}
    (hp : p ∈ CoeffsIn S) : var i * p ∈ CoeffsIn S :=
  map_mem_coeffsIn (f := LinearMap.mulLeft ℝ (var i)) (fun α a ha => by
    simp only [LinearMap.mulLeft_apply, var, single_mul_single, one_mul]
    exact single_mem_coeffsIn ha) hp

/-- The value at any point of a polynomial with coefficients in `S` lies in `S`. -/
theorem evalAt_mem {S : Submodule ℝ A} (w : Fin d → ℝ) {p : Poly A d}
    (hp : p ∈ CoeffsIn S) : evalAt w p ∈ S :=
  coeffsIn_induction (motive := fun p => evalAt w p ∈ S) hp (by simp)
    (fun p q hp hq => by simpa using S.add_mem hp hq)
    fun α a ha => by simpa using S.smul_mem _ ha

section Normed

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {d : ℕ}

/-- A polynomial grows at most like a power of `1 + ‖w‖`. -/
theorem exists_norm_evalAt_le (p : Poly A d) :
    ∃ (K : ℝ) (n : ℕ), 0 ≤ K ∧ ∀ w, ‖evalAt w p‖ ≤ K * (1 + ‖w‖) ^ n := by
  induction p using induction_linear with
  | zero => exact ⟨0, 0, le_rfl, fun w => by simp⟩
  | add p q hp hq =>
    obtain ⟨K, n, hK, hp⟩ := hp
    obtain ⟨L, m, hL, hq⟩ := hq
    refine ⟨K + L, max n m, by positivity, fun w => ?_⟩
    have h1 : (1 : ℝ) ≤ 1 + ‖w‖ := by simp
    calc ‖evalAt w (p + q)‖ ≤ ‖evalAt w p‖ + ‖evalAt w q‖ := by rw [map_add]; exact norm_add_le _ _
      _ ≤ K * (1 + ‖w‖) ^ n + L * (1 + ‖w‖) ^ m := add_le_add (hp w) (hq w)
      _ ≤ K * (1 + ‖w‖) ^ max n m + L * (1 + ‖w‖) ^ max n m := by
        gcongr <;> first | exact h1 | exact le_max_left _ _ | exact le_max_right _ _
      _ = _ := (add_mul _ _ _).symm
  | single α a =>
    refine ⟨‖a‖, deg α, norm_nonneg a, fun w => ?_⟩
    rw [evalAt_single, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_monoVal_le w α) (norm_nonneg a)

/-- Evaluation is continuous in the point. -/
theorem continuous_evalAt (p : Poly A d) : Continuous fun w => evalAt w p := by
  induction p using induction_linear with
  | zero => simpa using continuous_const
  | add p q hp hq => simpa using hp.fun_add hq
  | single α a =>
    simp only [evalAt_single, monoVal]
    fun_prop

/-- The value of a monomial as a smooth function of the point. -/
theorem hasFDerivAt_monoVal (α : Fin d → ℕ) (w : Fin d → ℝ) :
    HasFDerivAt (fun w => monoVal w α)
      (∑ i, ((α i : ℝ) * monoVal w (α - Pi.single i 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) w := by
  have h := HasFDerivAt.finsetProd (u := univ) (x := w)
    (g := fun i (w : Fin d → ℝ) => w i ^ α i)
    (g' := fun i => ((α i : ℝ) * w i ^ (α i - 1)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)
    fun i _ => (hasDerivAt_pow (α i) (w i)).comp_hasFDerivAt w
      (hasFDerivAt_apply (𝕜 := ℝ) i w)
  refine h.congr_fderiv (sum_congr rfl fun i _ => ?_)
  rw [smul_smul, monoVal, ← mul_prod_erase univ _ (mem_univ i)]
  congr 1
  rw [show ∏ j ∈ univ.erase i, w j ^ (α - Pi.single i 1 : Fin d → ℕ) j
    = ∏ j ∈ univ.erase i, w j ^ α j from prod_congr rfl fun j hj => by
      simp [ne_of_mem_erase hj]]
  simp only [Pi.sub_apply, Pi.single_eq_same]
  ring

/-- The derivative of a polynomial function is given by the partial derivatives. -/
theorem hasFDerivAt_evalAt (p : Poly A d) (w : Fin d → ℝ) :
    HasFDerivAt (fun w => evalAt w p)
      (∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).smulRight
        (evalAt w (pderiv i p))) w := by
  induction p using induction_linear with
  | zero => simpa using hasFDerivAt_const (0 : A) w
  | add p q hp hq =>
    simp only [map_add]
    refine (hp.fun_add hq).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [sum_add_distrib]
  | single α a =>
    simp only [evalAt_single]
    refine ((hasFDerivAt_monoVal α w).smul_const a).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    simp [Finset.sum_smul, smul_smul, mul_comm]

/-- The line derivative of a polynomial function along a coordinate axis. -/
theorem fderiv_evalAt_single (p : Poly A d) (w : Fin d → ℝ) (i : Fin d) :
    fderiv ℝ (fun w => evalAt w p) w (Pi.single i 1) = evalAt w (pderiv i p) := by
  rw [(hasFDerivAt_evalAt p w).fderiv]
  simp [Pi.single_apply, Finset.sum_ite_eq']

/-- Polynomial functions are smooth. -/
theorem contDiff_evalAt (p : Poly A d) (n : ℕ∞ω) : ContDiff ℝ n fun w => evalAt w p := by
  induction p using induction_linear with
  | zero => simpa using contDiff_const
  | add p q hp hq => simpa using ContDiff.add hp hq
  | single α a =>
    simp only [evalAt_single, monoVal]
    fun_prop

end Normed

end HeatParametrix
