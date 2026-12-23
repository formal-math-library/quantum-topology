/-
The oscillatory integral of a formal function over its coordinates of even degree.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.PolynomialWick
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Exponential

/-!
# Integrals over even coordinates

A formal function of coordinates on lines has a Taylor series in the coordinates of even degree.
For a Gaussian weight times a polynomial this series converges.  The damped integrals of its sum
tend to the Gaussian integral times the value of Wick's rule.

## Main results

* `Supplements.MixedIntegral.hasSum_iterate_along_exp_mul`: the Taylor series of a Gaussian weight
  times a polynomial.
* `Supplements.MixedIntegral.gaussianAverage_jet`: the Gaussian average of a Taylor polynomial.
* `Supplements.MixedIntegral.tendsto_integral_even`: the integral over the even coordinates.
-/

open BVBFV Finset MvPolynomial
open scoped Nat

noncomputable section

namespace Supplements.MixedIntegral

variable {m : ℕ} {deg : Fin m → ℤ} {W : GradedSpace.{0}}

section Ring

variable {R : Type*} [CommRing R]

/-- The derivative along a point `x` of the coordinates of even degree. -/
def along (x : {r // Even (deg r)} → R) (f : List (W.prod (lineSpace deg)).Point → R) :
    List (W.prod (lineSpace deg)).Point → R :=
  ∑ r, x r • insertion (linePoint deg W r.1) f

/-- The values of the derivative along an even point. -/
theorem along_apply (x : {r // Even (deg r)} → R) (f : List (W.prod (lineSpace deg)).Point → R)
    (l : List (W.prod (lineSpace deg)).Point) :
    along x f l = ∑ r, x r * f (linePoint deg W r.1 :: l) := by
  simp [along, insertion]

/-- Derivatives along even points are additive. -/
theorem along_add (x : {r // Even (deg r)} → R) (f g : List (W.prod (lineSpace deg)).Point → R) :
    along x (f + g) = along x f + along x g := by
  funext l
  simp only [along_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Derivatives along even points commute with scalars. -/
theorem along_smul (x : {r // Even (deg r)} → R) (c : R)
    (f : List (W.prod (lineSpace deg)).Point → R) : along x (c • f) = c • along x f := by
  funext l
  simp only [along_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

/-- A twist by an even degree is the identity. -/
theorem twist_of_even {W : GradedSpace.{0}} {a : ℤ} (ha : Even a) (f : List W.Point → R) :
    twist a f = f := by
  funext l
  rw [twist, koszulSign_comm, koszulSign_of_even _ ha, one_mul]

/-- **The product rule.** -/
theorem along_mul (x : {r // Even (deg r)} → R)
    (f g : List (W.prod (lineSpace deg)).Point → R) :
    along x (mul f g) = mul (along x f) g + mul f (along x g) := by
  have h1 (r : {r // Even (deg r)}) : insertion (linePoint deg W r.1) (mul f g) =
      mul (insertion (linePoint deg W r.1) f) g + mul f (insertion (linePoint deg W r.1) g) :=
    funext fun l => (mul_cons f g _ l).trans (by
      rw [twist_of_even (show Even ((W.prod (lineSpace deg)).degree (linePoint deg W r.1).1)
        from r.2)]
      rfl)
  simp only [along, h1, finset_sum_mul', mul_finset_sum', BVBFV.smul_mul', BVBFV.mul_smul',
    smul_add, Finset.sum_add_distrib]

/-- **Leibniz's rule.** -/
theorem iterate_along_mul (x : {r // Even (deg r)} → R)
    (f g : List (W.prod (lineSpace deg)).Point → R) (n : ℕ) :
    (along x)^[n] (mul f g) = ∑ ij ∈ antidiagonal n,
      n.choose ij.1 • mul ((along x)^[ij.1] f) ((along x)^[ij.2] g) := by
  have hsum (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → List (W.prod (lineSpace deg)).Point → R) :
      along x (∑ i ∈ s, F i) = ∑ i ∈ s, along x (F i) :=
    map_sum (AddMonoidHom.mk' (along x) (along_add x)) F s
  have hsmul (n : ℕ) (F : List (W.prod (lineSpace deg)).Point → R) :
      along x (n • F) = n • along x F :=
    map_nsmul (AddMonoidHom.mk' (along x) (along_add x)) n F
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul
      (fun i j => mul ((along x)^[i] f) ((along x)^[j] g)) n, Function.iterate_succ_apply', ih,
      hsum]
    simp only [hsmul, along_mul, Function.iterate_succ_apply', smul_add, Finset.sum_add_distrib]
    rw [add_comm]
    refine congrArg₂ (· + ·) rfl (sum_congr rfl fun ij hij => ?_)
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]

/-- A product at arguments on which the first factor does not depend. -/
theorem mul_apply_of_insertion_eq_zero {W : GradedSpace.{0}} {f : List W.Point → R}
    (hf : ∀ b, twist b f = f) (g : List W.Point → R) {l : List W.Point}
    (hl : ∀ y ∈ l, insertion y f = 0) : mul f g l = f [] * g l := by
  induction l generalizing g with
  | nil => exact mul_nil f g
  | cons y l ih =>
    rw [mul_cons, hl y List.mem_cons_self, zero_mul', hf, Pi.zero_apply, zero_add,
      ih _ fun z hz => hl z (List.mem_cons_of_mem _ hz)]
    rfl

/-- Derivatives along even points keep parity. -/
theorem twist_iterate_along (b : ℤ) (x : {r // Even (deg r)} → R)
    (f : List (W.prod (lineSpace deg)).Point → R) (n : ℕ) :
    twist b ((along x)^[n] f) = (along x)^[n] (twist b f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]
    refine congrArg _ (funext fun l => ?_)
    rw [twist, along_apply, along_apply, Finset.mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [twist, listDegree_cons, koszulSign_add_right, koszulSign_of_even _ (show
      Even ((W.prod (lineSpace deg)).degree (linePoint deg W r.1).1) from r.2), one_mul,
      mul_left_comm]

variable [Algebra ℝ R]

/-- Derivatives along even points of a formal function are formal functions. -/
theorem iterate_along_mem (x : {r // Even (deg r)} → R)
    {f : List (W.prod (lineSpace deg)).Point → R}
    (hf : f ∈ formalFunctions (W.prod (lineSpace deg)) R) (n : ℕ) :
    (along x)^[n] f ∈ formalFunctions (W.prod (lineSpace deg)) R := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih =>
    exact ih (Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (insertion_mem hf _))

/-- Derivatives in even directions commute with all others. -/
theorem insertion_insertion_of_even {W : GradedSpace.{0}} {f : List W.Point → R}
    (hf : f ∈ formalFunctions W R) {x : W.Point} (hx : Even (W.degree x.1)) (y : W.Point) :
    insertion y (insertion x f) = insertion x (insertion y f) :=
  funext fun l => (hf.2.2 [] l x y).trans (by
    rw [koszulSign_comm, koszulSign_of_even _ hx, one_mul]
    rfl)

/-- **Derivatives along even points commute with all derivatives.** -/
theorem insertion_iterate_along (y : (W.prod (lineSpace deg)).Point) (x : {r // Even (deg r)} → R)
    {f : List (W.prod (lineSpace deg)).Point → R}
    (hf : f ∈ formalFunctions (W.prod (lineSpace deg)) R) (n : ℕ) :
    insertion y ((along x)^[n] f) = (along x)^[n] (insertion y f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (f := along x f) (iterate_along_mem x hf 1),
      Function.iterate_succ_apply]
    refine congrArg _ (funext fun l => ?_)
    rw [insertion, along_apply, along_apply]
    exact sum_congr rfl fun r _ => congrArg _
      (congrFun (insertion_insertion_of_even hf (x := linePoint deg W r.1) r.2 y) l)

end Ring

/-! ### The weight -/

section Weight

/-- The derivatives of the weight at the origin. -/
theorem iterate_along_exp {A : List (W.prod (lineSpace deg)).Point → ℂ}
    (hA : ∀ b, twist b A = A) {x : {r // Even (deg r)} → ℂ} {κ : ℂ}
    (hκ : along x (along x A) = κ • one) (n : ℕ) :
    (along x)^[n + 2] (exp A) = mul (along x A) ((along x)^[n + 1] (exp A)) +
      ((n + 1) * κ) • (along x)^[n] (exp A) := by
  have h1 : along x (exp A) = mul (along x A) (exp A) := by
    have h (r : {r // Even (deg r)}) : insertion (linePoint deg W r.1) (exp A) =
        mul (insertion (linePoint deg W r.1) A) (exp A) := funext fun l => exp_cons hA _ l
    simp only [along, h, finset_sum_mul', BVBFV.smul_mul']
  have hs (k : ℕ) : along x ((along x)^[k] (exp A)) = (along x)^[k + 1] (exp A) :=
    (Function.iterate_succ_apply' _ _ _).symm
  induction n with
  | zero =>
    rw [Function.iterate_succ_apply', Function.iterate_one, h1, along_mul, hκ, h1,
      BVBFV.smul_mul', one_mul', add_comm]
    simp
  | succ n ih =>
    have h := congrArg (along x) ih
    rw [hs, along_add, along_mul, hκ, along_smul, BVBFV.smul_mul', one_mul', hs, hs] at h
    refine h.trans ?_
    push_cast
    module

/-- **The Taylor series of a Gaussian weight** at an even point. -/
theorem hasSum_iterate_along_exp {A : List (W.prod (lineSpace deg)).Point → ℂ}
    (hA : ∀ b, twist b A = A) {x : {r // Even (deg r)} → ℂ} {κ : ℂ} (h0 : along x A [] = 0)
    (hκ : along x (along x A) = κ • one) :
    HasSum (fun n : ℕ => (n ! : ℂ)⁻¹ * (along x)^[n] (exp A) []) (Complex.exp (κ / 2)) := by
  set a : ℕ → ℂ := fun n => (along x)^[n] (exp A) []
  have ha (n : ℕ) : a (n + 2) = (n + 1) * κ * a n := by
    have h := congrFun (iterate_along_exp hA hκ n) []
    rwa [Pi.add_apply, mul_nil, h0, zero_mul, zero_add, Pi.smul_apply, smul_eq_mul] at h
  have h1 : a 1 = 0 := by
    have h (r : {r // Even (deg r)}) : insertion (linePoint deg W r.1) (exp A) =
        mul (insertion (linePoint deg W r.1) A) (exp A) := funext fun l => exp_cons hA _ l
    have h2 : along x (exp A) = mul (along x A) (exp A) := by
      simp only [along, h, finset_sum_mul', BVBFV.smul_mul']
    show along x (exp A) [] = 0
    rw [h2, mul_nil, h0, zero_mul]
  have heven (j : ℕ) : ((2 * j) ! : ℂ)⁻¹ * a (2 * j) = (κ / 2) ^ j / (j ! : ℂ) := by
    induction j with
    | zero => simp [a]
    | succ j ih =>
      have hj : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast j.succ_ne_zero
      have hj' : (2 * (j : ℂ) + 1) ≠ 0 := by exact_mod_cast (2 * j).succ_ne_zero
      have hj'' : (2 * (j : ℂ) + 1 + 1) ≠ 0 := by exact_mod_cast (2 * j + 1).succ_ne_zero
      have hf : (j ! : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
      have hf' : ((2 * j) ! : ℂ) ≠ 0 := by exact_mod_cast (2 * j).factorial_ne_zero
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, ha, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ, pow_succ]
      push_cast
      field_simp at ih ⊢
      linear_combination (2 * ((j : ℂ) + 1) * κ) * ih
  have hodd (j : ℕ) : a (2 * j + 1) = 0 := by
    induction j with
    | zero => exact h1
    | succ j ih => rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring, ha, ih, mul_zero]
  rw [← add_zero (Complex.exp _)]
  refine HasSum.even_add_odd ?_ ?_
  · refine HasSum.congr_fun ?_ heven
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (κ / 2)
  · exact hasSum_zero.congr_fun fun j => mul_eq_zero_of_right _ (hodd j)

/-- **The Taylor series of a Gaussian weight times a function**, at an even point and on arguments
on which the weight does not depend. -/
theorem hasSum_iterate_along_exp_mul {A : List (W.prod (lineSpace deg)).Point → ℂ}
    (hA : ∀ b, twist b A = A) (hAm : A ∈ formalFunctions (W.prod (lineSpace deg)) ℂ)
    {x : {r // Even (deg r)} → ℂ} {κ : ℂ} (h0 : along x A [] = 0)
    (hκ : along x (along x A) = κ • one) (h : List (W.prod (lineSpace deg)).Point → ℂ)
    {l : List (W.prod (lineSpace deg)).Point} (hl : ∀ y ∈ l, insertion y A = 0) {N : ℕ}
    (hN : ∀ n, N ≤ n → (along x)^[n] h l = 0) :
    HasSum (fun n : ℕ => (n ! : ℂ)⁻¹ * (along x)^[n] (mul (exp A) h) l)
      (Complex.exp (κ / 2) * ∑ n ∈ range N, (n ! : ℂ)⁻¹ * (along x)^[n] h l) := by
  have h1 := hasSum_iterate_along_exp hA h0 hκ
  have h2 : HasSum (fun n : ℕ => (n ! : ℂ)⁻¹ * (along x)^[n] h l)
      (∑ n ∈ range N, (n ! : ℂ)⁻¹ * (along x)^[n] h l) :=
    hasSum_sum_of_ne_finset_zero fun n hn => mul_eq_zero_of_right _ (hN n (by simpa using hn))
  have h3 (n : ℕ) : (n ! : ℂ)⁻¹ * (along x)^[n] (mul (exp A) h) l = ∑ ij ∈ antidiagonal n,
      (ij.1 ! : ℂ)⁻¹ * (along x)^[ij.1] (exp A) [] * ((ij.2 ! : ℂ)⁻¹ * (along x)^[ij.2] h l) := by
    rw [iterate_along_mul, Finset.sum_apply, Finset.mul_sum]
    refine sum_congr rfl fun ij hij => ?_
    rw [Pi.smul_apply, mul_apply_of_insertion_eq_zero (fun b => by
      rw [twist_iterate_along, twist_exp hA]) _ fun y hy => ?_, nsmul_eq_mul]
    · have hc := Nat.add_choose_mul_factorial_mul_factorial ij.1 ij.2
      rw [mem_antidiagonal.1 hij, ← n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm] at hc
      have hc' : (n.choose ij.1 : ℂ) * ij.1 ! * ij.2 ! = n ! := by exact_mod_cast hc
      have hn : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      have hi : (ij.1 ! : ℂ) ≠ 0 := by exact_mod_cast ij.1.factorial_ne_zero
      have hj : (ij.2 ! : ℂ) ≠ 0 := by exact_mod_cast ij.2.factorial_ne_zero
      field_simp
      linear_combination (along x)^[ij.1] (exp A) [] * (along x)^[ij.2] h l * hc'
    · rw [insertion_iterate_along y x (exp_mem hAm), show insertion y (exp A) =
        mul (insertion y A) (exp A) from funext fun k => exp_cons hA y k, hl y hy, zero_mul']
      exact Function.iterate_fixed (funext fun k => by simp [along_apply]) _
  have h4 := summable_norm_sum_mul_antidiagonal_of_summable_norm h1.summable.norm h2.summable.norm
  have h5 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1.summable.norm
    h2.summable.norm
  rw [h1.tsum_eq, h2.tsum_eq] at h5
  rw [h5]
  exact h4.of_norm.hasSum.congr_fun h3

end Weight

/-! ### Polynomials -/

section Jet

variable {R' : Type*} {R : Type*} [CommRing R] [CommRing R']

/-- Ring homomorphisms pass derivatives along even points. -/
theorem map_iterate_along (g : R →+* R') (x : {r // Even (deg r)} → R)
    (f : List (W.prod (lineSpace deg)).Point → R) (n : ℕ)
    (l : List (W.prod (lineSpace deg)).Point) :
    g ((along x)^[n] f l) = (along fun r => g (x r))^[n] (fun k => g (f k)) l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', along_apply, map_sum, map_mul, ih]

variable {h : List (W.prod (lineSpace deg)).Point → ℂ}

/-- A formal function with constant polynomials as values. -/
theorem C_comp_mem {ι : Type*} (hh : h ∈ formalFunctions (W.prod (lineSpace deg)) ℂ) :
    (fun k => (C (h k) : MvPolynomial ι ℂ)) ∈
      formalFunctions (W.prod (lineSpace deg)) (MvPolynomial ι ℂ) :=
  ⟨fun pre post i v v' => (congrArg C (hh.1 pre post i v v')).trans (map_add _ _ _),
    fun pre post i c v => (congrArg C (hh.2.1 pre post i c v)).trans (by
      rw [Algebra.smul_def, map_mul, Algebra.smul_def]
      rfl),
    fun pre post x y => (congrArg C (hh.2.2 pre post x y)).trans (by simp [koszulSign])⟩

/-- **The derivative of a term of the Taylor polynomial.** -/
theorem pderiv_iterate_along (hh : h ∈ formalFunctions (W.prod (lineSpace deg)) ℂ)
    (s : {r // Even (deg r)}) (n : ℕ) (l : List (W.prod (lineSpace deg)).Point) :
    pderiv s ((along X)^[n + 1] (fun k => C (h k)) l) =
      (n + 1 : MvPolynomial {r // Even (deg r)} ℂ) *
        (along X)^[n] (fun k => C (insertion (linePoint deg W s.1) h k)) l := by
  induction n generalizing l with
  | zero =>
    simp [along_apply, pderiv_X, Pi.single_apply, insertion]
  | succ n ih =>
    rw [Function.iterate_succ_apply', along_apply, map_sum]
    simp only [pderiv_mul, ih, pderiv_X, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, if_true]
    have h1 : (along X)^[n + 1] (fun k => C (h k)) (linePoint deg W s.1 :: l) =
        (along X)^[n + 1] (fun k => C (insertion (linePoint deg W s.1) h k)) l :=
      congrFun (insertion_iterate_along (linePoint deg W s.1) X (C_comp_mem hh) (n + 1)) l
    rw [h1, Function.iterate_succ_apply', along_apply]
    simp only [mul_left_comm (X _), ← Finset.mul_sum]
    push_cast
    ring

/-- The Taylor polynomial at the arguments `l` in the coordinates of even degree, up to the order
`N`. -/
def jet (h : List (W.prod (lineSpace deg)).Point → ℂ) (l : List (W.prod (lineSpace deg)).Point)
    (N : ℕ) : MvPolynomial {r // Even (deg r)} ℂ :=
  ∑ n ∈ range N, C (n ! : ℂ)⁻¹ * (along X)^[n] (fun k => C (h k)) l

/-- The values of the Taylor polynomial. -/
theorem eval_jet (l : List (W.prod (lineSpace deg)).Point) (N : ℕ) (x : {r // Even (deg r)} → ℂ) :
    (jet h l N).eval x = ∑ n ∈ range N, (n ! : ℂ)⁻¹ * (along x)^[n] h l := by
  simp only [jet, map_sum, map_mul, eval_C, map_iterate_along, eval_X]

/-- The constant term of the Taylor polynomial. -/
theorem constantCoeff_jet (l : List (W.prod (lineSpace deg)).Point) (N : ℕ) :
    constantCoeff (jet h l (N + 1)) = h l := by
  rw [jet, map_sum, sum_range_succ', sum_eq_zero fun n _ => ?_]
  · simp
  · rw [map_mul, Function.iterate_succ_apply', along_apply, map_sum]
    exact mul_eq_zero_of_right _ (sum_eq_zero fun r _ => by rw [map_mul, constantCoeff_X, zero_mul])

/-- **The derivatives of the Taylor polynomial.** -/
theorem pderiv_jet (hh : h ∈ formalFunctions (W.prod (lineSpace deg)) ℂ)
    (s : {r // Even (deg r)}) (l : List (W.prod (lineSpace deg)).Point) (N : ℕ) :
    pderiv s (jet h l N) = jet (insertion (linePoint deg W s.1) h) l (N - 1) := by
  obtain _ | N := N
  · simp [jet]
  rw [jet, sum_range_succ', map_add, map_sum, jet, Nat.add_sub_cancel]
  have h0 : pderiv s (C ((0 ! : ℕ) : ℂ)⁻¹ * (along X)^[0] (fun k => C (h k)) l) = 0 := by
    simp
  rw [h0, add_zero]
  refine sum_congr rfl fun n _ => ?_
  rw [pderiv_C_mul, pderiv_iterate_along hh, ← mul_assoc]
  congr 1
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  rw [← C_1, ← map_natCast C, ← map_add, ← map_mul, Nat.factorial_succ]
  push_cast
  congr 1
  field_simp

/-- The Taylor polynomial is linear in the function. -/
theorem jet_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (f : ι → List (W.prod (lineSpace deg)).Point → ℂ) (l : List (W.prod (lineSpace deg)).Point)
    (N : ℕ) : jet (∑ i ∈ s, c i • f i) l N = ∑ i ∈ s, C (c i) * jet (f i) l N := by
  have h (n : ℕ) (l : List (W.prod (lineSpace deg)).Point) :
      (along X)^[n] (fun k => C ((∑ i ∈ s, c i • f i) k)) l =
        ∑ i ∈ s, C (c i) * (along X)^[n] (fun k => C (f i k)) l := by
    induction n generalizing l with
    | zero => simp [Finset.sum_apply]
    | succ n ih =>
      simp only [Function.iterate_succ_apply', along_apply, ih, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun r _ => mul_left_comm _ _ _
  simp only [jet, h, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun r _ => mul_left_comm _ _ _

/-- A contraction of coordinates of even degree. -/
def evenContraction (A : Matrix {r // Even (deg r)} {r // Even (deg r)} ℂ)
    (h : List (W.prod (lineSpace deg)).Point → ℂ) : List (W.prod (lineSpace deg)).Point → ℂ :=
  ∑ a, ∑ b, A a b • insertion (linePoint deg W b.1) (insertion (linePoint deg W a.1) h)

/-- A contraction of a formal function is a formal function. -/
theorem iterate_evenContraction_mem (A : Matrix {r // Even (deg r)} {r // Even (deg r)} ℂ)
    (hh : h ∈ formalFunctions (W.prod (lineSpace deg)) ℂ) (k : ℕ) :
    (evenContraction A)^[k] h ∈ formalFunctions (W.prod (lineSpace deg)) ℂ := by
  induction k generalizing h with
  | zero => exact hh
  | succ k ih =>
    exact ih (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (insertion_mem (insertion_mem hh _) _))

open Published3.Links.FormalGaussian in
/-- **Contractions of the Taylor polynomial.** -/
theorem contraction_pow_jet (A : Matrix {r // Even (deg r)} {r // Even (deg r)} ℂ)
    (hh : h ∈ formalFunctions (W.prod (lineSpace deg)) ℂ)
    (l : List (W.prod (lineSpace deg)).Point) (N k : ℕ) :
    (contraction A ^ k) (jet h l N) = jet ((evenContraction A)^[k] h) l (N - 2 * k) := by
  induction k generalizing h N with
  | zero => rfl
  | succ k ih =>
    have h1 : contraction A (jet h l N) = jet (evenContraction A h) l (N - 2) := by
      rw [contraction_apply, evenContraction, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
        jet_sum univ (fun ab : {r // Even (deg r)} × {r // Even (deg r)} => A ab.1 ab.2)]
      refine sum_congr rfl fun ab _ => ?_
      rw [pderiv_jet hh, pderiv_jet (insertion_mem hh _), Nat.sub_sub]
      refine congrArg (fun g => C _ * jet g l (N - 2)) ?_
      exact insertion_insertion_of_even hh (x := linePoint deg W ab.2.1) ab.2.2 _
    rw [pow_succ, Module.End.mul_apply, h1,
      ih (h := evenContraction A h) (iterate_evenContraction_mem A hh 1),
      Function.iterate_succ_apply, Nat.sub_sub, show 2 + 2 * k = 2 * (k + 1) by ring]

open Published3.Links.FormalGaussian in
/-- **The Gaussian average of the Taylor polynomial.** -/
theorem gaussianAverage_jet (A : Matrix {r // Even (deg r)} {r // Even (deg r)} ℂ)
    (hh : h ∈ formalFunctions (W.prod (lineSpace deg)) ℂ)
    (l : List (W.prod (lineSpace deg)).Point) {N : ℕ}
    (hN : ∀ k, N ≤ 2 * k → (evenContraction A)^[k] h l = 0) :
    gaussianAverage A (jet h l N) =
      ∑ k ∈ range N, (evenContraction A)^[k] h l / ((2 : ℂ) ^ k * k !) := by
  have h1 (k : ℕ) : constantCoeff ((contraction A ^ k) (jet h l N)) =
      (evenContraction A)^[k] h l := by
    rw [contraction_pow_jet A hh]
    obtain hk | hk := le_or_gt N (2 * k)
    · rw [Nat.sub_eq_zero_of_le hk, hN k hk]
      simp [jet]
    · obtain ⟨M, hM⟩ := Nat.exists_eq_add_of_lt hk
      rw [show N - 2 * k = M + 1 by omega, constantCoeff_jet]
  rw [gaussianAverage_eq_sum A (N := max N ((jet h l N).totalDegree + 1)) (by omega)]
  simp only [h1]
  refine (sum_subset (range_subset_range.2 (le_max_left _ _)) fun k _ hk => ?_).symm
  rw [mem_range, not_lt] at hk
  rw [hN k (by omega), zero_div]

end Jet

/-! ### The integral over the even coordinates -/

section Integral

open Filter MeasureTheory Topology
open scoped Matrix

variable (deg) in
/-- The part of a matrix for the coordinates of even degree. -/
def evenPart (q : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun r s => if Even (deg r) ∧ Even (deg s) then q r s else 0

variable {q : Matrix (Fin m) (Fin m) ℝ}

/-- The first derivatives of the even part of the weight at the origin are zero. -/
theorem along_lineQuadratic_nil (c : ℂ) (x : {r // Even (deg r)} → ℂ) :
    along x (lineQuadratic deg q c W) [] = 0 := by
  rw [along_apply]
  exact sum_eq_zero fun r _ => mul_eq_zero_of_right _ rfl

/-- The second derivatives of the even part of the weight. -/
theorem along_along_lineQuadratic (c : ℂ) (x : {r // Even (deg r)} → ℝ) :
    along (fun r => (x r : ℂ))
        (along (fun r => (x r : ℂ)) (lineQuadratic deg (evenPart deg q) c W)) =
      (c * (x ⬝ᵥ q.submatrix Subtype.val Subtype.val *ᵥ x : ℝ)) • one := by
  funext l
  rw [along_apply]
  simp only [along_apply]
  obtain _ | ⟨y, l⟩ := l
  · have h (r s : {r // Even (deg r)}) : lineQuadratic deg (evenPart deg q) c W
        [linePoint deg W r.1, linePoint deg W s.1] = c * (q r.1 s.1 : ℂ) := by
      show c * (((1 : ℝ) * 1 * evenPart deg q r.1 s.1 : ℝ) : ℂ) = _
      rw [evenPart, Matrix.of_apply, if_pos ⟨r.2, s.2⟩, one_mul, one_mul]
    simp only [h, Pi.smul_apply, one, dotProduct, Matrix.mulVec]
    push_cast
    simp only [Finset.mul_sum, List.length_nil, if_true, smul_eq_mul, mul_one,
      Matrix.submatrix_apply]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring
  · have h (r s : {r // Even (deg r)}) : lineQuadratic deg (evenPart deg q) c W
        (linePoint deg W r.1 :: linePoint deg W s.1 :: y :: l) = 0 :=
      lineQuadratic_of_length_ne _ _ (by simp)
    simp [h, one]

variable {h : List (W.prod (lineSpace deg)).Point → ℂ} {l : List (W.prod (lineSpace deg)).Point}

/-- Derivatives along even points at arguments after which few even lines may stand. -/
theorem iterate_along_eq_zero (x : {r // Even (deg r)} → ℂ) {n : ℕ}
    (h0 : ∀ k : List {r // Even (deg r)}, k.length = n →
      h (k.map (fun r => linePoint deg W r.1) ++ l) = 0) : (along x)^[n] h l = 0 := by
  induction n generalizing l with
  | zero => exact h0 [] rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', along_apply]
    refine sum_eq_zero fun r _ => mul_eq_zero_of_right _ (ih fun k hk => ?_)
    simpa using h0 (k ++ [r]) (by simp [hk])

/-- Contractions at arguments after which few even lines may stand. -/
theorem iterate_evenContraction_eq_zero (A : Matrix {r // Even (deg r)} {r // Even (deg r)} ℂ)
    {n : ℕ} (h0 : ∀ k : List {r // Even (deg r)}, k.length = 2 * n →
      h (k.map (fun r => linePoint deg W r.1) ++ l) = 0) : (evenContraction A)^[n] h l = 0 := by
  induction n generalizing l with
  | zero => exact h0 [] rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', evenContraction]
    simp only [Finset.sum_apply, Pi.smul_apply, insertion]
    refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => smul_eq_zero_of_right _
      (ih fun k hk => ?_)
    simpa using h0 (k ++ [a, b]) (by simp [hk]; ring)

/-- Contractions with a multiple of a matrix. -/
theorem iterate_evenContraction_smul (c : ℂ)
    (A : Matrix {r // Even (deg r)} {r // Even (deg r)} ℂ)
    (h : List (W.prod (lineSpace deg)).Point → ℂ) (n : ℕ) :
    (evenContraction (c • A))^[n] h = c ^ n • (evenContraction A)^[n] h := by
  have h1 (c a : ℂ) (h : List (W.prod (lineSpace deg)).Point → ℂ) :
      evenContraction (c • A) (a • h) = (c * a) • evenContraction A h := by
    funext l
    simp only [evenContraction, Finset.sum_apply, Pi.smul_apply, insertion, Finset.mul_sum,
      smul_eq_mul, Matrix.smul_apply]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, h1, Function.iterate_succ_apply', pow_succ']

/-- **The integral over the even coordinates**: for `δ → 0` the damped integrals of the Gaussian
weight times a polynomial tend to the Gaussian integral times the value of Wick's rule. -/
theorem tendsto_integral_even {ħ : ℝ} (hħ : ħ ≠ 0)
    (hq : (q.submatrix (Subtype.val : {r // Even (deg r)} → Fin m) Subtype.val).IsSymm)
    (hdet : (q.submatrix (Subtype.val : {r // Even (deg r)} → Fin m) Subtype.val).det ≠ 0) {G : ℂ}
    (hG : Tendsto (fun δ : ℝ => ∫ x : {r // Even (deg r)} → ℝ, Complex.exp (Complex.I / (2 * ħ) *
      (x ⬝ᵥ q.submatrix Subtype.val Subtype.val *ᵥ x : ℝ) - δ * (x ⬝ᵥ x : ℝ))) (𝓝[>] 0) (𝓝 G))
    (hh : h ∈ formalFunctions (W.prod (lineSpace deg)) ℂ) {N : ℕ}
    (hN : ∀ k : List {r // Even (deg r)}, N ≤ k.length →
      h (k.map (fun r => linePoint deg W r.1) ++ l) = 0) :
    Tendsto (fun δ : ℝ => ∫ x : {r // Even (deg r)} → ℝ, Complex.exp (-(δ * (x ⬝ᵥ x : ℝ))) *
      (Complex.exp (Complex.I / ħ * (x ⬝ᵥ q.submatrix Subtype.val Subtype.val *ᵥ x : ℝ) / 2) *
        ∑ n ∈ range N, (n ! : ℂ)⁻¹ * (along fun r => (x r : ℂ))^[n] h l)) (𝓝[>] 0)
      (𝓝 (G * ∑ k ∈ range N, (Complex.I * ħ / 2) ^ k / k ! * (evenContraction
        ((q.submatrix Subtype.val Subtype.val)⁻¹.map Complex.ofReal))^[k] h l)) := by
  have h1 := PolynomialWick.tendsto_integral_value_mul_weight _ ħ hq hdet hħ hG (jet h l N)
  rw [gaussianAverage_jet _ hh l fun k hk => iterate_evenContraction_eq_zero _ fun k' hk' =>
    hN k' (by omega)] at h1
  have h2 (k : ℕ) : (evenContraction ((Complex.I * ħ) • (q.submatrix Subtype.val
      Subtype.val)⁻¹.map Complex.ofReal))^[k] h l / ((2 : ℂ) ^ k * k !) =
        (Complex.I * ħ / 2) ^ k / k ! * (evenContraction
          ((q.submatrix Subtype.val Subtype.val)⁻¹.map Complex.ofReal))^[k] h l := by
    rw [iterate_evenContraction_smul, Pi.smul_apply, smul_eq_mul, div_pow, div_div,
      mul_div_right_comm]
  rw [sum_congr rfl fun k _ => h2 k] at h1
  refine h1.congr fun δ => integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [PolynomialWick.value, eval_jet, PolynomialWick.weight]
  rw [sub_eq_add_neg, Complex.exp_add, show Complex.I / (2 * ħ) * ((x ⬝ᵥ q.submatrix Subtype.val
    Subtype.val *ᵥ x : ℝ) : ℂ) = Complex.I / ħ * (x ⬝ᵥ q.submatrix Subtype.val Subtype.val *ᵥ x :
      ℝ) / 2 by ring]
  ring

end Integral

end Supplements.MixedIntegral
