/-
Path ordered exponentials of operators that depend polynomially on a parameter.
-/
import Canon.FieldTheory.BVBFV.FormalFunctional
import Canon.Lemmas.PowerSeries.Contraction
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Path ordered exponentials

A family of series depending polynomially on a time, in each order, is a series with polynomials
as coefficients, and a family of operators is a linear map over these series.  If such an operator
`Z` has no term of order zero, every initial function has exactly one flat section `G`, with
`dG/dt = Z G`; its value at time one is the path ordered exponential of `Z`.  An operator family
`X` with `dX/dt = [Z, X]` is conjugated by it from time zero to time one, and a solution of
`dψ/dt = Z ψ + M ξ`, with `dM/dt = [Z, M]`, ends at the transported initial value plus an element
of the image of `M`.

## Main definitions

* `BVBFV.adicFixedPoint`: the fixed point of an operator that raises the order.
* `BVBFV.timeDeriv`, `BVBFV.timeIntegral`, `BVBFV.evalTime`: calculus in the time.
* `BVBFV.flatSection`, `BVBFV.pathExponential`: the transport.
* `BVBFV.IsPathInvariant`: the sets of functions that it keeps.

## Main results

* `BVBFV.pathExponential_intertwine`: the conjugation of an operator family.
* `BVBFV.exists_evalTime_one_eq`: the inhomogeneous equation.
* `BVBFV.pathExponential_add_const`: a constant part gives a factor with an inverse.
* `BVBFV.pathExponential_extend`: transport of an operator extended to more variables.

This file contains lemmas and auxiliary definitions only.
-/

universe u v w

noncomputable section

namespace BVBFV

open Polynomial

section FixedPoint

variable {α : Type v} {B : Type u} [CommRing B]

/-- The functions agree in the orders below `n`. -/
def EqUpTo (n : ℕ) (G G' : α → PowerSeries B) : Prop :=
  ∀ l, ∀ k < n, PowerSeries.coeff k (G l) = PowerSeries.coeff k (G' l)

/-- An additive map that gains one order. -/
def RaisesOrder (T : (α → PowerSeries B) →+ (α → PowerSeries B)) : Prop :=
  ∀ n G, EqUpTo n G 0 → EqUpTo (n + 1) (T G) 0

/-- The iteration for `G = b + T G`. -/
def fixedPointStep (T : (α → PowerSeries B) →+ (α → PowerSeries B)) (b : α → PowerSeries B) :
    ℕ → α → PowerSeries B
  | 0 => b
  | n + 1 => b + T (fixedPointStep T b n)

/-- The solution of `G = b + T G` for an operator that raises the order: in each order the
iteration is eventually constant. -/
def adicFixedPoint (T : (α → PowerSeries B) →+ (α → PowerSeries B)) (b : α → PowerSeries B) :
    α → PowerSeries B := fun l =>
  PowerSeries.mk fun k => PowerSeries.coeff k (fixedPointStep T b k l)

variable {T : (α → PowerSeries B) →+ (α → PowerSeries B)} {b G G' : α → PowerSeries B} {n : ℕ}

theorem eqUpTo_sub_zero_iff : EqUpTo n (G - G') 0 ↔ EqUpTo n G G' := by
  simp [EqUpTo, sub_eq_zero]

theorem RaisesOrder.eqUpTo (hT : RaisesOrder T) (h : EqUpTo n G G') :
    EqUpTo (n + 1) (T G) (T G') := by
  have := hT n _ (eqUpTo_sub_zero_iff.2 h)
  rwa [map_sub, eqUpTo_sub_zero_iff] at this

theorem RaisesOrder.eqUpTo_step_succ (hT : RaisesOrder T) (n : ℕ) :
    EqUpTo (n + 1) (fixedPointStep T b (n + 1)) (fixedPointStep T b n) := by
  induction n with
  | zero =>
    intro l k hk
    have h := hT 0 b (fun _ _ h => absurd h (Nat.not_lt_zero _)) l k hk
    simp only [fixedPointStep, Pi.add_apply, map_add, Pi.zero_apply, map_zero] at h ⊢
    rw [h, add_zero]
  | succ n ih =>
    intro l k hk
    have h := hT.eqUpTo ih l k hk
    simp only [fixedPointStep, Pi.add_apply, map_add] at h ⊢
    rw [h]

/-- The solution agrees with the iteration. -/
theorem RaisesOrder.eqUpTo_adicFixedPoint (hT : RaisesOrder T) (n : ℕ) :
    EqUpTo (n + 1) (adicFixedPoint T b) (fixedPointStep T b n) := by
  intro l k hk
  rw [adicFixedPoint, PowerSeries.coeff_mk]
  have key : ∀ m, k ≤ m → PowerSeries.coeff k (fixedPointStep T b m l) =
      PowerSeries.coeff k (fixedPointStep T b k l) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => rw [hT.eqUpTo_step_succ m l k (Nat.lt_succ_of_le hm), ih]
  exact (key n (Nat.lt_succ_iff.1 hk)).symm

/-- The solution solves the equation. -/
theorem RaisesOrder.adicFixedPoint_eq (hT : RaisesOrder T) :
    adicFixedPoint T b = b + T (adicFixedPoint T b) := by
  funext l
  refine PowerSeries.ext fun k => ?_
  have h₁ := hT.eqUpTo (hT.eqUpTo_adicFixedPoint (b := b) k) l k (by omega)
  have h₂ := hT.eqUpTo_adicFixedPoint (b := b) (k + 1) l k (by omega)
  simp only [fixedPointStep, Pi.add_apply, map_add] at h₁ h₂ ⊢
  rw [h₂, h₁]

/-- It is the only solution. -/
theorem RaisesOrder.eq_adicFixedPoint (hT : RaisesOrder T) (h : G = b + T G) :
    G = adicFixedPoint T b := by
  have hlow : ∀ n, EqUpTo n G (adicFixedPoint T b) := by
    intro n
    induction n with
    | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro l k hk
      rw [h, hT.adicFixedPoint_eq, Pi.add_apply, Pi.add_apply, map_add, map_add,
        hT.eqUpTo ih l k hk]
  exact funext fun l => PowerSeries.ext fun k => hlow (k + 1) l k k.lt_succ_self

end FixedPoint

section Time

variable {A : Type u} [CommRing A] [Algebra ℚ A] {α : Type v}

/-- The integral of a polynomial from `0` to the variable. -/
def polyIntegral : A[X] →ₗ[A] A[X] :=
  Polynomial.lsum fun i =>
    (monomial (i + 1)).comp (algebraMap ℚ A (1 / (i + 1)) • LinearMap.id)

theorem polyIntegral_monomial (i : ℕ) (a : A) :
    polyIntegral (monomial i a) = monomial (i + 1) (algebraMap ℚ A (1 / (i + 1)) * a) := by
  rw [polyIntegral, Polynomial.lsum_apply, sum_monomial_index a _ (by simp)]
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]

theorem natSucc_mul_inverse (i : ℕ) (a : A) :
    algebraMap ℚ A (1 / (i + 1)) * a * ((i : A) + 1) = a := by
  rw [mul_right_comm, show ((i : A) + 1) = algebraMap ℚ A (i + 1) by simp, ← map_mul,
    one_div_mul_cancel (by positivity), map_one, one_mul]

theorem derivative_polyIntegral (p : A[X]) : derivative (polyIntegral p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial i a =>
    rw [polyIntegral_monomial, derivative_monomial, Nat.cast_add_one, natSucc_mul_inverse]
    simp

theorem eval_zero_polyIntegral (p : A[X]) : (polyIntegral p).eval 0 = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial i a => simp [polyIntegral_monomial, eval_monomial]

theorem polyIntegral_derivative (p : A[X]) :
    polyIntegral (derivative p) = p - C (p.eval 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]; ring
  | monomial i a =>
    cases i with
    | zero => simp
    | succ i =>
      rw [derivative_monomial, Nat.add_sub_cancel, polyIntegral_monomial, eval_monomial,
        zero_pow (by omega), mul_zero, map_zero, sub_zero, Nat.cast_add_one, ← mul_assoc,
        natSucc_mul_inverse]

/-- The derivative by the time of a series with polynomial coefficients. -/
def timeDeriv : PowerSeries A[X] →+ PowerSeries A[X] :=
  PowerSeries.mapCoeffs (derivative : A[X] →ₗ[A] A[X])

/-- The integral from time zero of a series with polynomial coefficients. -/
def timeIntegral : PowerSeries A[X] →+ PowerSeries A[X] :=
  PowerSeries.mapCoeffs (polyIntegral (A := A))

/-- The series at the time `c`. -/
def evalTime (c : A) : PowerSeries A[X] →+* PowerSeries A :=
  PowerSeries.map (evalRingHom c)

/-- A series that does not depend on the time. -/
def constTime : PowerSeries A →+* PowerSeries A[X] :=
  PowerSeries.map C

omit [Algebra ℚ A] in
theorem coeff_timeDeriv (x : PowerSeries A[X]) (k : ℕ) :
    PowerSeries.coeff k (timeDeriv x) = derivative (PowerSeries.coeff k x) := by
  simp [timeDeriv, PowerSeries.mapCoeffs]

theorem coeff_timeIntegral (x : PowerSeries A[X]) (k : ℕ) :
    PowerSeries.coeff k (timeIntegral x) = polyIntegral (PowerSeries.coeff k x) := by
  simp [timeIntegral, PowerSeries.mapCoeffs]

omit [Algebra ℚ A] in
theorem coeff_evalTime (c : A) (x : PowerSeries A[X]) (k : ℕ) :
    PowerSeries.coeff k (evalTime c x) = (PowerSeries.coeff k x).eval c := by
  simp [evalTime]

omit [Algebra ℚ A] in
theorem coeff_constTime (x : PowerSeries A) (k : ℕ) :
    PowerSeries.coeff k (constTime x) = C (PowerSeries.coeff k x) := by
  simp [constTime]

omit [Algebra ℚ A] in
theorem evalTime_constTime (c : A) (x : PowerSeries A) : evalTime c (constTime x) = x := by
  ext k; simp [coeff_evalTime, coeff_constTime]

theorem timeDeriv_timeIntegral (x : PowerSeries A[X]) : timeDeriv (timeIntegral x) = x := by
  ext1 k; simp [coeff_timeDeriv, coeff_timeIntegral, derivative_polyIntegral]

theorem evalTime_zero_timeIntegral (x : PowerSeries A[X]) : evalTime 0 (timeIntegral x) = 0 := by
  ext k; simp [coeff_evalTime, coeff_timeIntegral, eval_zero_polyIntegral]

omit [Algebra ℚ A] in
theorem timeDeriv_constTime (x : PowerSeries A) : timeDeriv (constTime x) = 0 := by
  ext1 k; simp [coeff_timeDeriv, coeff_constTime]

theorem constTime_add_timeIntegral (x : PowerSeries A[X]) :
    constTime (evalTime 0 x) + timeIntegral (timeDeriv x) = x := by
  ext1 k
  simp [coeff_timeDeriv, coeff_timeIntegral, coeff_constTime, coeff_evalTime,
    polyIntegral_derivative]

omit [Algebra ℚ A] in
theorem timeDeriv_mul (x y : PowerSeries A[X]) :
    timeDeriv (x * y) = timeDeriv x * y + x * timeDeriv y := by
  ext1 k
  simp only [coeff_timeDeriv, PowerSeries.coeff_mul, map_add, map_sum, derivative_mul,
    Finset.sum_add_distrib]

theorem timeIntegral_constTime_mul (a : PowerSeries A) (x : PowerSeries A[X]) :
    timeIntegral (constTime a * x) = constTime a * timeIntegral x := by
  ext1 k
  simp only [coeff_timeIntegral, PowerSeries.coeff_mul, coeff_constTime, map_sum,
    ← smul_eq_C_mul, map_smul]

variable (Z : (α → PowerSeries A[X]) →ₗ[PowerSeries A[X]] (α → PowerSeries A[X]))

/-- The operator `b ↦ ∫ Z b` of the integral equation. -/
def integralOperator : (α → PowerSeries A[X]) →+ (α → PowerSeries A[X]) :=
  ((timeIntegral (A := A)).compLeft α).comp Z.toAddMonoidHom

/-- The section `G` with `dG/dt = Z G` and the value `F` at time zero. -/
def flatSection (F : α → PowerSeries A) : α → PowerSeries A[X] :=
  adicFixedPoint (integralOperator Z) (constTime ∘ F)

/-- **The path ordered exponential** of `Z` from time zero to time one. -/
def pathExponential (F : α → PowerSeries A) : α → PowerSeries A :=
  evalTime 1 ∘ flatSection Z F

/-- The set is kept by the transport: `Z` and the integral keep it, and it has the limits of the
orders. -/
structure IsPathInvariant (P : Submodule (PowerSeries A[X]) (α → PowerSeries A[X])) : Prop where
  map_mem : ∀ G ∈ P, Z G ∈ P
  integral_mem : ∀ G ∈ P, timeIntegral ∘ G ∈ P
  closed : ∀ G, (∀ n, ∃ G' ∈ P, EqUpTo n G' G) → G ∈ P

variable {Z}

theorem integralOperator_apply (G : α → PowerSeries A[X]) :
    integralOperator Z G = timeIntegral ∘ Z G :=
  rfl

variable (hZ : ∀ G l, PowerSeries.constantCoeff (Z G l) = 0)
include hZ

/-- Without a term of order zero the integral equation gains one order. -/
theorem raisesOrder_integralOperator : RaisesOrder (integralOperator Z) := by
  intro n G hG l k hk
  set G' : α → PowerSeries A[X] := fun l =>
    PowerSeries.mk fun m => PowerSeries.coeff (m + n) (G l)
  have hfac : G = (PowerSeries.X ^ n : PowerSeries A[X]) • G' := by
    funext l
    refine PowerSeries.ext fun m => ?_
    rw [Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs with h
    · simp [G', Nat.sub_add_cancel h]
    · simpa using hG l m (by omega)
  have hz : PowerSeries.coeff k (Z G l) = 0 := by
    rw [hfac, map_smul, Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs with h
    · rw [show k - n = 0 by omega, PowerSeries.coeff_zero_eq_constantCoeff_apply, hZ]
    · rfl
  simp [integralOperator_apply, coeff_timeIntegral, hz]

/-- The differential equation and the integral equation have the same solutions. -/
theorem eq_adicFixedPoint_of_timeDeriv {G ξ : α → PowerSeries A[X]}
    (h : timeDeriv ∘ G = ξ + Z G) :
    G = adicFixedPoint (integralOperator Z) (constTime ∘ evalTime 0 ∘ G + timeIntegral ∘ ξ) := by
  refine (raisesOrder_integralOperator hZ).eq_adicFixedPoint (funext fun l => ?_)
  have hl : timeDeriv (G l) = ξ l + Z G l := congrFun h l
  conv_lhs => rw [← constTime_add_timeIntegral (G l), hl, map_add, ← add_assoc]
  rfl

/-- The derivative of the solution of the integral equation. -/
theorem timeDeriv_adicFixedPoint (b : α → PowerSeries A[X]) :
    timeDeriv ∘ adicFixedPoint (integralOperator Z) b =
      timeDeriv ∘ b + Z (adicFixedPoint (integralOperator Z) b) := by
  funext l
  have h := congrFun ((raisesOrder_integralOperator hZ).adicFixedPoint_eq (b := b)) l
  rw [Function.comp_apply, h]
  simp [integralOperator_apply, timeDeriv_timeIntegral]

/-- The initial value of the solution of the integral equation. -/
theorem evalTime_zero_adicFixedPoint (b : α → PowerSeries A[X]) :
    evalTime 0 ∘ adicFixedPoint (integralOperator Z) b = evalTime 0 ∘ b := by
  funext l
  have h := congrFun ((raisesOrder_integralOperator hZ).adicFixedPoint_eq (b := b)) l
  rw [Function.comp_apply, h]
  simp [integralOperator_apply, evalTime_zero_timeIntegral]

theorem timeDeriv_flatSection (F : α → PowerSeries A) :
    timeDeriv ∘ flatSection Z F = Z (flatSection Z F) := by
  rw [flatSection, timeDeriv_adicFixedPoint hZ]
  funext l
  simp [timeDeriv_constTime]

theorem evalTime_zero_flatSection (F : α → PowerSeries A) :
    evalTime 0 ∘ flatSection Z F = F := by
  rw [flatSection, evalTime_zero_adicFixedPoint hZ]
  funext l
  simp [evalTime_constTime]

/-- A section with `dG/dt = Z G` is the flat section of its initial value. -/
theorem eq_flatSection {G : α → PowerSeries A[X]} (h : timeDeriv ∘ G = Z G) :
    G = flatSection Z (evalTime 0 ∘ G) := by
  conv_lhs => rw [eq_adicFixedPoint_of_timeDeriv hZ (G := G) (ξ := 0) (by rw [zero_add, h])]
  rw [flatSection]
  congr 1
  funext l
  simp

theorem flatSection_add (F F' : α → PowerSeries A) :
    flatSection Z (F + F') = flatSection Z F + flatSection Z F' := by
  refine ((raisesOrder_integralOperator hZ).eq_adicFixedPoint ?_).symm
  conv_lhs =>
    rw [flatSection, flatSection, (raisesOrder_integralOperator hZ).adicFixedPoint_eq,
      (raisesOrder_integralOperator hZ).adicFixedPoint_eq (b := constTime ∘ F')]
  rw [map_add]
  funext l
  simp [flatSection]
  ring

theorem flatSection_smul (a : PowerSeries A) (F : α → PowerSeries A) :
    flatSection Z (a • F) = constTime a • flatSection Z F := by
  refine ((raisesOrder_integralOperator hZ).eq_adicFixedPoint ?_).symm
  conv_lhs => rw [flatSection, (raisesOrder_integralOperator hZ).adicFixedPoint_eq]
  funext l
  simp [flatSection, integralOperator_apply, timeIntegral_constTime_mul, mul_add]

/-- The path ordered exponential is additive. -/
theorem pathExponential_add (F F' : α → PowerSeries A) :
    pathExponential Z (F + F') = pathExponential Z F + pathExponential Z F' := by
  funext l
  simp [pathExponential, flatSection_add hZ]

/-- The path ordered exponential is linear over the series. -/
theorem pathExponential_smul (a : PowerSeries A) (F : α → PowerSeries A) :
    pathExponential Z (a • F) = a • pathExponential Z F := by
  funext l
  simp [pathExponential, flatSection_smul hZ, evalTime_constTime]

/-- The path ordered exponential is the identity in order zero. -/
theorem coeff_zero_pathExponential (F : α → PowerSeries A) (l : α) :
    PowerSeries.coeff 0 (pathExponential Z F l) = PowerSeries.coeff 0 (F l) := by
  have h := (raisesOrder_integralOperator hZ).eqUpTo_adicFixedPoint (b := constTime ∘ F) 0 l 0
    Nat.one_pos
  rw [pathExponential, Function.comp_apply, coeff_evalTime, flatSection, h]
  simp [fixedPointStep, coeff_constTime]

variable {P : Submodule (PowerSeries A[X]) (α → PowerSeries A[X])} (hP : IsPathInvariant Z P)
include hP

/-- Solutions of the integral equation stay in an invariant set. -/
theorem adicFixedPoint_mem {b : α → PowerSeries A[X]} (hb : b ∈ P) :
    adicFixedPoint (integralOperator Z) b ∈ P := by
  have hstep : ∀ n, fixedPointStep (integralOperator Z) b n ∈ P := by
    intro n
    induction n with
    | zero => exact hb
    | succ n ih => exact add_mem hb (hP.integral_mem _ (hP.map_mem _ ih))
  exact hP.closed _ fun n => ⟨_, hstep n, fun l k hk =>
    ((raisesOrder_integralOperator hZ).eqUpTo_adicFixedPoint n l k (by omega)).symm⟩

theorem flatSection_mem {F : α → PowerSeries A} (hF : constTime ∘ F ∈ P) :
    flatSection Z F ∈ P :=
  adicFixedPoint_mem hZ hP hF

/-- **An operator family with `dX/dt = [Z, X]` is conjugated by the path ordered exponential**
from its value `X₀` at time zero to its value `X₁` at time one. -/
theorem pathExponential_intertwine
    {X : (α → PowerSeries A[X]) →ₗ[PowerSeries A[X]] (α → PowerSeries A[X])}
    {X₀ X₁ : (α → PowerSeries A) → α → PowerSeries A}
    (hX : ∀ G ∈ P, timeDeriv ∘ X G - X (timeDeriv ∘ G) = Z (X G) - X (Z G))
    (h₀ : ∀ G ∈ P, evalTime 0 ∘ X G = X₀ (evalTime 0 ∘ G))
    (h₁ : ∀ G ∈ P, evalTime 1 ∘ X G = X₁ (evalTime 1 ∘ G))
    {F : α → PowerSeries A} (hF : constTime ∘ F ∈ P) :
    pathExponential Z (X₀ F) = X₁ (pathExponential Z F) := by
  have hG := flatSection_mem hZ hP hF
  have hD : timeDeriv ∘ X (flatSection Z F) = Z (X (flatSection Z F)) := by
    have h := hX _ hG
    rwa [timeDeriv_flatSection hZ, sub_left_inj] at h
  have he := eq_flatSection hZ hD
  rw [h₀ _ hG, evalTime_zero_flatSection hZ] at he
  show evalTime 1 ∘ flatSection Z (X₀ F) = _
  rw [← he]
  exact h₁ _ hG

/-- **The inhomogeneous equation**: if `dψ/dt = Z ψ + M ξ` and `dM/dt = [Z, M]`, then `ψ` at
time one is the transported initial value plus the value of `M η` at time one. -/
theorem exists_evalTime_one_eq
    {M : (α → PowerSeries A[X]) →ₗ[PowerSeries A[X]] (α → PowerSeries A[X])}
    (hM : ∀ G ∈ P, timeDeriv ∘ M G - M (timeDeriv ∘ G) = Z (M G) - M (Z G))
    {ψ ξ : α → PowerSeries A[X]} (hξ : ξ ∈ P) (hψ : timeDeriv ∘ ψ = Z ψ + M ξ) :
    ∃ η ∈ P, evalTime 1 ∘ ψ =
      pathExponential Z (evalTime 0 ∘ ψ) + evalTime 1 ∘ M η := by
  set η := adicFixedPoint (integralOperator Z) (timeIntegral ∘ ξ)
  have hη : η ∈ P := adicFixedPoint_mem hZ hP (hP.integral_mem _ hξ)
  have hDη : timeDeriv ∘ η = ξ + Z η := by
    rw [timeDeriv_adicFixedPoint hZ]
    funext l
    simp [timeDeriv_timeIntegral]
    rfl
  have h0η : ∀ l, evalTime 0 (η l) = 0 := fun l => by
    have h := congrFun (evalTime_zero_adicFixedPoint hZ (timeIntegral ∘ ξ)) l
    simpa [evalTime_zero_timeIntegral] using h
  have h0M : ∀ l, evalTime 0 (M η l) = 0 := by
    have hfac : η = PowerSeries.C (Polynomial.X : A[X]) • fun l =>
        PowerSeries.mk fun k => (PowerSeries.coeff k (η l)).divX := by
      funext l
      refine PowerSeries.ext fun k => ?_
      have h := congrArg (PowerSeries.coeff k) (h0η l)
      rw [coeff_evalTime, ← coeff_zero_eq_eval_zero, map_zero] at h
      simp only [Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
      conv_lhs => rw [← X_mul_divX_add (PowerSeries.coeff k (η l)), h, map_zero, add_zero]
    intro l
    rw [hfac, map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
    simp [evalTime]
  have hD : timeDeriv ∘ (ψ - M η) = Z (ψ - M η) := by
    have h := hM _ hη
    rw [hDη, map_add, sub_eq_iff_eq_add] at h
    funext l
    rw [Function.comp_apply, Pi.sub_apply, map_sub, map_sub, Pi.sub_apply,
      show timeDeriv (ψ l) = _ from congrFun hψ l, show timeDeriv (M η l) = _ from congrFun h l]
    simp only [Pi.add_apply, Pi.sub_apply]
    abel
  have he := eq_flatSection hZ hD
  have hi : evalTime 0 ∘ (ψ - M η) = evalTime 0 ∘ ψ := funext fun l => by simp [h0M l]
  rw [hi] at he
  refine ⟨η, hη, funext fun l => ?_⟩
  rw [Pi.add_apply, pathExponential, Function.comp_apply, Function.comp_apply, ← he]
  simp

omit hP

/-- The factor of a constant part `c` of the operator: `exp (∫ c)`. -/
def timeExp (c : PowerSeries A[X]) : PowerSeries A :=
  pathExponential (α := Unit) (c • LinearMap.id) 1 ()

omit hZ [Algebra ℚ A] in
theorem constantCoeff_const_smul {c : PowerSeries A[X]} (hc : PowerSeries.constantCoeff c = 0)
    (G : α → PowerSeries A[X]) (l : α) :
    PowerSeries.constantCoeff
      ((c • (LinearMap.id : (α → PowerSeries A[X]) →ₗ[PowerSeries A[X]] _)) G l) = 0 := by
  simp [hc]

omit hZ in
/-- The factor has an inverse. -/
theorem isUnit_timeExp {c : PowerSeries A[X]} (hc : PowerSeries.constantCoeff c = 0) :
    IsUnit (timeExp c) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    timeExp, coeff_zero_pathExponential (constantCoeff_const_smul hc)]
  simp

/-- A constant part `c` of the operator gives the factor `exp (∫ c)`. -/
theorem pathExponential_add_const {c : PowerSeries A[X]}
    (hc : PowerSeries.constantCoeff c = 0) (F : α → PowerSeries A) :
    pathExponential (Z + c • LinearMap.id) F = timeExp c • pathExponential Z F := by
  have hZc : ∀ (G : α → PowerSeries A[X]) (l : α), PowerSeries.constantCoeff
      ((Z + c • LinearMap.id : (α → PowerSeries A[X]) →ₗ[PowerSeries A[X]]
        (α → PowerSeries A[X])) G l) = 0 :=
    fun G l => by
    simp [hZ, hc]
  have hcu := constantCoeff_const_smul (α := Unit) hc
  set e := flatSection (α := Unit) (c • LinearMap.id) (1 : Unit → PowerSeries A) ()
  have heD : timeDeriv e = c * e := by
    simpa [e] using congrFun (timeDeriv_flatSection hcu 1) ()
  have he0 : evalTime 0 e = 1 := congrFun (evalTime_zero_flatSection hcu 1) ()
  have hD : timeDeriv ∘ (e • flatSection Z F) =
      (Z + c • LinearMap.id : (α → PowerSeries A[X]) →ₗ[PowerSeries A[X]]
        (α → PowerSeries A[X])) (e • flatSection Z F) := by
    funext l
    have h := congrFun (timeDeriv_flatSection hZ F) l
    simp only [Function.comp_apply] at h
    simp [timeDeriv_mul, heD, h]
    ring
  have he := eq_flatSection hZc hD
  have hi : evalTime 0 ∘ (e • flatSection Z F) = F := funext fun l => by
    simpa [he0] using congrFun (evalTime_zero_flatSection hZ F) l
  rw [hi] at he
  funext l
  show evalTime 1 (flatSection (Z + c • LinearMap.id) F l) = _
  rw [← he]
  simp [timeExp, pathExponential, e]

variable {β : Type w} {Z' : (β → PowerSeries A[X]) →ₗ[PowerSeries A[X]] (β → PowerSeries A[X])}
  {s : β → ℤ} {p : β → α} {τ : β → α → β}

/-- **The extension to more variables**: if `Z'` is `Z` on the variables `p l` with the others
`τ l` held fixed and the sign `s l`, its exponential is that of `Z` in the same way, on the
functions that have the symmetry of the sign. -/
theorem pathExponential_extend (hext : ∀ G l, Z' G l = s l * Z (G ∘ τ l) (p l))
    (hs : ∀ l b, s (τ l b) = 1) (hp : ∀ l b, p (τ l b) = b) (hτ : ∀ l b, τ (τ l b) = τ l)
    {F : β → PowerSeries A} (hF : ∀ l, F l = s l * F (τ l (p l))) (l : β) :
    pathExponential Z' F l = s l * pathExponential Z (F ∘ τ l) (p l) := by
  have hZ' : ∀ G l, PowerSeries.constantCoeff (Z' G l) = 0 := fun G l => by simp [hext, hZ]
  set Ψ : β → PowerSeries A[X] := fun l => s l * flatSection Z (F ∘ τ l) (p l)
  have hrestrict : ∀ l, Ψ ∘ τ l = flatSection Z (F ∘ τ l) := fun l => funext fun b => by
    simp [Ψ, hs, hp, hτ]
  have hD : timeDeriv ∘ Ψ = Z' Ψ := funext fun l => by
    have h := congrFun (timeDeriv_flatSection hZ (F ∘ τ l)) (p l)
    simp only [Function.comp_apply] at h
    rw [hext, hrestrict, Function.comp_apply]
    simp only [Ψ]
    rw [← zsmul_eq_mul, map_zsmul, h, zsmul_eq_mul]
  have he := eq_flatSection hZ' hD
  have hi : evalTime 0 ∘ Ψ = F := funext fun l => by
    have h := congrFun (evalTime_zero_flatSection hZ (F ∘ τ l)) (p l)
    simp only [Function.comp_apply] at h
    simp [Ψ, h, ← hF l]
  rw [hi] at he
  show evalTime 1 (flatSection Z' F l) = _
  rw [← he]
  simp [Ψ, pathExponential]

end Time

section Functionals

variable {W : GradedSpace.{v}}

/-- Additive maps of the values that commute with real factors keep formal functionals. -/
theorem comp_mem_formalFunctionals {R : Type u} {R' : Type w} [CommRing R] [Algebra ℝ R]
    [CommRing R'] [Algebra ℝ R'] (φ : R →+ R') (hφ : ∀ (c : ℝ) x, φ (c • x) = c • φ x)
    {F : List W.Point → R} (hF : F ∈ formalFunctionals W R) :
    φ ∘ F ∈ formalFunctionals W R' := by
  obtain ⟨h₁, h₂, h₃⟩ := hF
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · simp [h₁]
  · simp [h₂, hφ]
  · simp only [Function.comp_apply, koszulSign]
    rw [h₃, koszulSign, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

variable {B : Type u} [CommRing B] [Algebra ℝ B]

/-- Formal functionals have the limits of the orders. -/
theorem mem_formalFunctionals_of_eqUpTo {F : List W.Point → PowerSeries B}
    (h : ∀ n, ∃ G ∈ formalFunctionals W (PowerSeries B), EqUpTo n G F) :
    F ∈ formalFunctionals W (PowerSeries B) := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩ <;>
    refine PowerSeries.ext fun k => ?_ <;>
    obtain ⟨G, ⟨h₁, h₂, h₃⟩, hG⟩ := h (k + 1) <;>
    have e := fun l => (hG l k k.lt_succ_self).symm
  · rw [map_add, e, e, e, h₁, map_add]
  · rw [PowerSeries.coeff_smul, e, e, h₂, PowerSeries.coeff_smul]
  · rw [koszulSign, ← zsmul_eq_mul, map_zsmul, e, e, h₃, koszulSign, ← zsmul_eq_mul, map_zsmul]

variable (W B) in
/-- The functionals of one degree. -/
def degreeSubmodule (m : ℤ) : Submodule B (List W.Point → B) where
  carrier := {F | HasDegree m F}
  add_mem' hF hG l hl := by simp [hF l hl, hG l hl]
  zero_mem' _ _ := rfl
  smul_mem' a F hF l hl := by simp [hF l hl]

omit [Algebra ℝ B] in
/-- The functionals of one degree have the limits of the orders. -/
theorem hasDegree_of_eqUpTo {m : ℤ} {F : List W.Point → PowerSeries B}
    (h : ∀ n, ∃ G, HasDegree m G ∧ EqUpTo n G F) : HasDegree m F := fun l hl =>
  PowerSeries.ext fun k => by
    obtain ⟨G, hG, e⟩ := h (k + 1)
    rw [← e l k k.lt_succ_self, hG l hl]

variable {A : Type u} [CommRing A] [Algebra ℚ A]

omit [Algebra ℚ A] in
theorem timeDeriv_smul [Algebra ℝ A] (c : ℝ) (x : PowerSeries A[X]) :
    timeDeriv (c • x) = c • timeDeriv x := by
  ext1 k; simp [coeff_timeDeriv]

theorem timeIntegral_smul [Algebra ℝ A] (c : ℝ) (x : PowerSeries A[X]) :
    timeIntegral (c • x) = c • timeIntegral x := by
  ext1 k; simp [coeff_timeIntegral, LinearMap.map_smul_of_tower]

omit [Algebra ℚ A] in
theorem evalTime_smul [Algebra ℝ A] (t : A) (c : ℝ) (x : PowerSeries A[X]) :
    evalTime t (c • x) = c • evalTime t x := by
  ext k; simp [coeff_evalTime]

omit [Algebra ℚ A] in
theorem constTime_smul [Algebra ℝ A] (c : ℝ) (x : PowerSeries A) :
    constTime (c • x) = c • constTime x := by
  ext1 k; simp [coeff_constTime, smul_C]

end Functionals

end BVBFV
