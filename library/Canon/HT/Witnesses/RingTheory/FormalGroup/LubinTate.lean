import Canon.RingTheory.FormalGroup.LubinTate
import Canon.RingTheory.FormalGroup.LubinTate.Sanity
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

noncomputable section

open MvPowerSeries

namespace HT.Witnesses.RingTheory.FormalGroup.LubinTate

section ChainRule

variable {R : Type*} [CommRing R] {σ τ : Type*}

/-- `h` and `h'` have the same coefficients in total degree `< M`. -/
def Agree (M : ℕ) (h h' : MvPowerSeries σ R) : Prop :=
  ∀ d : σ →₀ ℕ, d.degree < M → coeff d h = coeff d h'

theorem agree_iff [Finite σ] {M : ℕ} {h h' : MvPowerSeries σ R} :
    Agree M h h' ↔ truncTotal M h = truncTotal M h' := by
  constructor
  · intro H
    ext d
    rw [coeff_truncTotal_eq_ite, coeff_truncTotal_eq_ite]
    split_ifs with hd
    · exact H d hd
    · rfl
  · intro H d hd
    have := congrArg (MvPolynomial.coeff d) H
    rwa [coeff_truncTotal _ hd, coeff_truncTotal _ hd] at this

theorem agree_mono {M N : ℕ} {h h' : MvPowerSeries σ R} (H : Agree M h h') (hN : N ≤ M) :
    Agree N h h' := fun d hd ↦ H d (lt_of_lt_of_le hd hN)

theorem agree_truncTotal [Finite σ] (M : ℕ) (h : MvPowerSeries σ R) :
    Agree M h (truncTotal M h : MvPowerSeries σ R) := fun d hd ↦ by
  rw [MvPolynomial.coeff_coe, coeff_truncTotal _ hd]

theorem agree_pderiv {M : ℕ} {h h' : MvPowerSeries σ R} (k : σ) (H : Agree (M + 1) h h') :
    Agree M (pderiv R k h) (pderiv R k h') := fun d hd ↦ by
  rw [coeff_pderiv, coeff_pderiv, H _ (by rw [map_add, Finsupp.degree_single]; omega)]

theorem agree_mul {M : ℕ} {h h' g g' : MvPowerSeries σ R} (H : Agree M h h')
    (G : Agree M g g') : Agree M (h * g) (h' * g') := fun d hd ↦ by
  classical
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp' := Finset.mem_antidiagonal.mp hp
  have h1 : p.1.degree + p.2.degree = d.degree := by rw [← map_add, hp']
  rw [H _ (by omega), G _ (by omega)]

theorem agree_sum {M : ℕ} {ι : Type*} (s : Finset ι) {h h' : ι → MvPowerSeries σ R}
    (H : ∀ i ∈ s, Agree M (h i) (h' i)) : Agree M (∑ i ∈ s, h i) (∑ i ∈ s, h' i) :=
  fun d hd ↦ by
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i hi ↦ H i hi d hd

theorem agree_subst [Finite σ] [Finite τ] {M : ℕ} {a a' : σ → MvPowerSeries τ R}
    (ha : ∀ i, constantCoeff (a i) = 0) (ha' : ∀ i, constantCoeff (a' i) = 0)
    {f f' : MvPowerSeries σ R} (hf : Agree M f f') (hA : ∀ i, Agree M (a i) (a' i)) :
    Agree M (f.subst a) (f'.subst a') := by
  rw [agree_iff, truncTotal_subst ha, truncTotal_subst ha', agree_iff.mp hf]
  congr 3
  funext i
  rw [agree_iff.mp (hA i)]

theorem constantCoeff_coe_truncTotal [Finite τ] (M : ℕ) (h : MvPowerSeries τ R)
    (hh : constantCoeff h = 0) :
    constantCoeff (truncTotal (M + 1) h : MvPowerSeries τ R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
    coeff_truncTotal _ (by simp), coeff_zero_eq_constantCoeff_apply, hh]

/-- The chain rule for substituting into a polynomial. -/
theorem pderiv_subst_coe [Fintype σ] {a : σ → MvPowerSeries τ R} (ha : HasSubst a)
    (P : MvPolynomial σ R) (k : τ) :
    pderiv R k ((P : MvPowerSeries σ R).subst a) =
      ∑ j, (pderiv R j (P : MvPowerSeries σ R)).subst a * pderiv R k (a j) := by
  classical
  simp_rw [← substAlgHom_apply ha]
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.coe_C]
    simp only [pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
    rw [substAlgHom_apply, subst_C, pderiv_C]
  | add P Q hP hQ =>
    rw [MvPolynomial.coe_add, map_add, map_add, hP, hQ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_add, map_add, add_mul]
  | mul_X P i hP =>
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, Derivation.leibniz, hP,
      substAlgHom_X]
    have hX : ∀ j, substAlgHom ha (pderiv R j (X i : MvPowerSeries σ R)) =
        if j = i then 1 else 0 := by
      intro j
      rw [pderiv_X]
      by_cases h : j = i
      · subst h
        rw [Pi.single_eq_same, map_one, if_pos rfl]
      · rw [Pi.single_eq_of_ne (Ne.symm h), map_zero, if_neg h]
    simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, substAlgHom_X, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [hX, if_neg hj]; ring) (by simp), hX,
        if_pos rfl]
      ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring

/-- The chain rule `∂ₖ f(a) = Σⱼ (∂ⱼ f)(a) ∂ₖ aⱼ` for substitution into power series. -/
theorem pderiv_subst [Fintype σ] [Finite τ] {a : σ → MvPowerSeries τ R}
    (ha : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries σ R) (k : τ) :
    pderiv R k (f.subst a) = ∑ j, (pderiv R j f).subst a * pderiv R k (a j) := by
  ext e
  set M := e.degree + 1
  let a' : σ → MvPowerSeries τ R := fun i ↦ (truncTotal (M + 1) (a i) : MvPowerSeries τ R)
  have ha' : ∀ i, constantCoeff (a' i) = 0 := fun i ↦ constantCoeff_coe_truncTotal M _ (ha i)
  have hA : ∀ i, Agree (M + 1) (a i) (a' i) := fun i ↦ agree_truncTotal _ _
  have hf := agree_truncTotal (M + 1) f
  have h1 := agree_pderiv k (agree_subst ha ha' hf hA)
  have h2 : Agree M (∑ j, (pderiv R j f).subst a * pderiv R k (a j))
      (∑ j, (pderiv R j (truncTotal (M + 1) f : MvPowerSeries σ R)).subst a' *
        pderiv R k (a' j)) :=
    agree_sum _ fun j _ ↦ agree_mul
      (agree_subst ha ha' (agree_pderiv j hf) fun i ↦ agree_mono (hA i) (Nat.le_succ M))
      (agree_pderiv k (hA j))
  rw [h1 e (Nat.lt_succ_self _), pderiv_subst_coe (hasSubst_of_constantCoeff_zero ha'),
    ← h2 e (Nat.lt_succ_self _)]

/-- The chain rule `∂ₖ g(a) = g'(a) ∂ₖ a` for a one-variable `g`. -/
theorem pderiv_powerSeries_subst [Finite τ] {a : MvPowerSeries τ R} (ha : constantCoeff a = 0)
    (g : PowerSeries R) (k : τ) :
    pderiv R k (g.subst a) = (PowerSeries.derivative R g).subst a * pderiv R k a := by
  have := pderiv_subst (σ := Unit) (fun _ ↦ ha) g k
  rw [Fintype.sum_unique] at this
  exact this

end ChainRule

section Log

variable {B : Type*} [CommRing B]

theorem hasSubst_two {τ : Type*} [Finite τ] {u v : MvPowerSeries τ B}
    (hu : constantCoeff u = 0) (hv : constantCoeff v = 0) : HasSubst ![u, v] :=
  hasSubst_of_constantCoeff_zero fun i ↦ by fin_cases i <;> simpa

/-- `P(u, v)(b) = P(u(b), v(b))`. -/
theorem subst_two_subst {τ υ : Type*} [Finite τ] [Finite υ] (P : MvPowerSeries (Fin 2) B)
    {u v : MvPowerSeries τ B} (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    {b : τ → MvPowerSeries υ B} (hb : ∀ i, constantCoeff (b i) = 0) :
    (P.subst ![u, v]).subst b = P.subst ![u.subst b, v.subst b] := by
  rw [subst_comp_subst_apply (hasSubst_two hu hv) (hasSubst_of_constantCoeff_zero hb)]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- `g(u)(b) = g(u(b))`. -/
theorem powerSeries_subst_subst {τ υ : Type*} [Finite τ] [Finite υ] (g : PowerSeries B)
    {u : MvPowerSeries τ B} (hu : constantCoeff u = 0)
    {b : τ → MvPowerSeries υ B} (hb : ∀ i, constantCoeff (b i) = 0) :
    (g.subst u).subst b = g.subst (u.subst b) :=
  subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun _ ↦ hu)
    (hasSubst_of_constantCoeff_zero hb) g

theorem constantCoeff_subst_of_zero {τ υ : Type*} [Finite τ] (P : MvPowerSeries τ B)
    {b : τ → MvPowerSeries υ B} (hb : ∀ i, constantCoeff (b i) = 0) :
    constantCoeff (P.subst b) = constantCoeff P := by
  have ha := hasSubst_of_constantCoeff_zero hb
  have hP : P = C (constantCoeff P) + (P - C (constantCoeff P)) := by ring
  rw [hP, subst_add ha, subst_C, map_add, constantCoeff_C,
    constantCoeff_subst_eq_zero ha hb (by simp)]
  simp

theorem subst_one' {τ υ : Type*} [Finite τ] {b : τ → MvPowerSeries υ B}
    (hb : ∀ i, constantCoeff (b i) = 0) : (1 : MvPowerSeries τ B).subst b = 1 := by
  rw [← substAlgHom_apply (hasSubst_of_constantCoeff_zero hb), map_one]

theorem subst_zero' {τ υ : Type*} [Finite τ] {b : τ → MvPowerSeries υ B}
    (hb : ∀ i, constantCoeff (b i) = 0) : (0 : MvPowerSeries τ B).subst b = 0 := by
  rw [← substAlgHom_apply (hasSubst_of_constantCoeff_zero hb), map_zero]

variable (F : _root_.FormalGroup B)

/-- `∂₂F(x, y)`. -/
def dF : MvPowerSeries (Fin 2) B := pderiv B 1 F.toPowerSeries

/-- The invariant differential's denominator `ω(x) = ∂₂F(x, 0)`. -/
def omega : PowerSeries B :=
  MvPowerSeries.subst ![(PowerSeries.X : PowerSeries B), 0] (dF F)

theorem constantCoeff_dF : constantCoeff (dF F) = 1 := by
  rw [dF, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add, F.lin_coeff_Y]
  simp

theorem constantCoeff_omega : PowerSeries.constantCoeff (omega F) = 1 := by
  have := constantCoeff_subst_of_zero (dF F)
    (b := ![(PowerSeries.X : PowerSeries B), 0])
    (fun i ↦ by fin_cases i; exacts [constantCoeff_X (), by simp])
  rw [constantCoeff_dF] at this
  exact this

/-- `ψ = 1/ω`. -/
def psi : PowerSeries B := PowerSeries.invOfUnit (omega F) 1

theorem omega_mul_psi : omega F * psi F = 1 :=
  PowerSeries.mul_invOfUnit _ _ (by rw [constantCoeff_omega, Units.val_one])

theorem omega_subst {τ : Type*} [Finite τ] {u : MvPowerSeries τ B}
    (hu : constantCoeff u = 0) : (omega F).subst u = (dF F).subst ![u, 0] := by
  have e1 : MvPowerSeries.subst (fun _ : Unit ↦ u) (PowerSeries.X : PowerSeries B) = u :=
    PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero hu)
  rw [PowerSeries.subst, omega, subst_two_subst (u := (PowerSeries.X : PowerSeries B)) (v := 0)
    _ (by exact constantCoeff_X ()) (by simp) (fun _ ↦ hu),
    e1, subst_zero' fun _ ↦ hu]

/-- Differentiating associativity, `ω(F(x, y)) = ∂₂F(x, y) ω(y)`. -/
theorem omega_subst_F :
    (dF F).subst ![F.toPowerSeries, 0] =
      dF F * (dF F).subst ![(X 1 : MvPowerSeries (Fin 2) B), 0] := by
  have hF := F.zero_constantCoeff
  have hY (i : Fin 3) : constantCoeff (X i : MvPowerSeries (Fin 3) B) = 0 := constantCoeff_X i
  have hF01 : constantCoeff (F.toPowerSeries.subst ![(X 0 : MvPowerSeries (Fin 3) B), X 1]) = 0 :=
    by rw [constantCoeff_subst_of_zero _ (fun i ↦ by fin_cases i <;> simp), hF]
  have hF12 : constantCoeff (F.toPowerSeries.subst ![(X 1 : MvPowerSeries (Fin 3) B), X 2]) = 0 :=
    by rw [constantCoeff_subst_of_zero _ (fun i ↦ by fin_cases i <;> simp), hF]
  have h := congrArg (pderiv B (2 : Fin 3)) F.assoc
  rw [pderiv_subst (fun i ↦ by fin_cases i <;> simp [hF01, hY]),
    pderiv_subst (fun i ↦ by fin_cases i <;> simp [hF12, hY])] at h
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h
  rw [pderiv_subst (fun i ↦ by fin_cases i <;> simp [hY]),
    pderiv_subst (fun i ↦ by fin_cases i <;> simp [hY])] at h
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, pderiv_X_self, pderiv_X_of_ne (show (0 : Fin 3) ≠ 2 by decide),
    pderiv_X_of_ne (show (1 : Fin 3) ≠ 2 by decide), mul_zero, zero_add, add_zero,
    mul_one] at h
  let s : Fin 3 → MvPowerSeries (Fin 2) B := ![X 0, X 1, 0]
  have hs : ∀ i, constantCoeff (s i) = 0 := fun i ↦ by fin_cases i <;> simp [s]
  have hs' := hasSubst_of_constantCoeff_zero hs
  have hX0 : (X 0 : MvPowerSeries (Fin 3) B).subst s = X 0 := subst_X hs' 0
  have hX1 : (X 1 : MvPowerSeries (Fin 3) B).subst s = X 1 := subst_X hs' 1
  have hX2 : (X 2 : MvPowerSeries (Fin 3) B).subst s = 0 := subst_X hs' 2
  have hself (P : MvPowerSeries (Fin 2) B) : P.subst ![X 0, X 1] = P := by
    refine Eq.trans ?_ (congrFun subst_self P)
    congr 1
    funext i
    fin_cases i <;> rfl
  have h01 : (F.toPowerSeries.subst ![(X 0 : MvPowerSeries (Fin 3) B), X 1]).subst s =
      F.toPowerSeries := by
    rw [subst_two_subst _ (hY 0) (hY 1) hs, hX0, hX1, hself]
  have h12 : (F.toPowerSeries.subst ![(X 1 : MvPowerSeries (Fin 3) B), X 2]).subst s =
      X 1 := by
    rw [subst_two_subst _ (hY 1) (hY 2) hs, hX1, hX2]
    exact F.add_zero (PowerSeries.HasSubst.X 1)
  have h' := congrArg (MvPowerSeries.subst s) h
  rw [subst_mul hs', subst_two_subst (pderiv B 1 F.toPowerSeries) hF01 (hY 2) hs,
    subst_two_subst (pderiv B 1 F.toPowerSeries) (hY 0) hF12 hs,
    subst_two_subst (pderiv B 1 F.toPowerSeries) (hY 1) (hY 2) hs, h01, h12, hX0, hX1, hX2,
    hself] at h'
  exact h'

variable [Algebra ℚ B]

/-- The antiderivative `∫ h` with constant term `0`. -/
def integ (h : PowerSeries B) : PowerSeries B :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else algebraMap ℚ B (n : ℚ)⁻¹ * PowerSeries.coeff (n - 1) h

theorem derivative_integ (h : PowerSeries B) : PowerSeries.derivative B (integ h) = h := by
  ext n
  rw [PowerSeries.coeff_derivative, integ, PowerSeries.coeff_mk, if_neg (Nat.succ_ne_zero n),
    Nat.add_sub_cancel, mul_comm, ← mul_assoc]
  have : ((n : B) + 1) * algebraMap ℚ B ((n + 1 : ℕ) : ℚ)⁻¹ = 1 := by
    have e : ((n : B) + 1) = algebraMap ℚ B ((n + 1 : ℕ) : ℚ) := by simp
    rw [e, ← map_mul, mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n), map_one]
  rw [this, one_mul]

theorem constantCoeff_integ (h : PowerSeries B) : PowerSeries.constantCoeff (integ h) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, integ, PowerSeries.coeff_mk, if_pos rfl]

theorem coeff_one_integ (h : PowerSeries B) :
    PowerSeries.coeff 1 (integ h) = PowerSeries.constantCoeff h := by
  rw [integ, PowerSeries.coeff_mk, if_neg one_ne_zero, Nat.sub_self, Nat.cast_one, inv_one,
    map_one, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- The logarithm `g = ∫ dx / ∂₂F(x, 0)` of `F`. -/
def logF : PowerSeries B := integ (psi F)

theorem constantCoeff_logF : PowerSeries.constantCoeff (logF F) = 0 := constantCoeff_integ _

theorem coeff_one_logF : PowerSeries.coeff 1 (logF F) = 1 := by
  rw [logF, coeff_one_integ, psi, PowerSeries.constantCoeff_invOfUnit, inv_one, Units.val_one]

/-- A two-variable series with `∂₂H = 0` and `H(x, 0) = 0` vanishes. -/
theorem eq_zero_of_pderiv {H : MvPowerSeries (Fin 2) B} (h1 : pderiv B 1 H = 0)
    (h0 : H.subst ![(X 0 : MvPowerSeries (Fin 2) B), 0] = 0) : H = 0 := by
  have hr : rescale ![1, 0] H = 0 := by
    rw [rescale_eq_subst, ← h0]
    congr 1
    funext i
    fin_cases i <;> simp
  ext d
  rw [coeff_zero]
  rcases Nat.eq_zero_or_pos (d 1) with hd | hd
  · have := congrArg (coeff d) hr
    rw [coeff_rescale, coeff_zero, Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _),
      Fin.prod_univ_two, hd] at this
    simpa using this
  · set d' := d - Finsupp.single 1 1
    have hdd : d' + Finsupp.single 1 1 = d :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hd)
    have := congrArg (coeff d') h1
    rw [coeff_pderiv, hdd, coeff_zero] at this
    have hu : algebraMap ℚ B ((d' 1 + 1 : ℕ) : ℚ)⁻¹ * ((d' 1 : B) + 1) = 1 := by
      have e : ((d' 1 : B) + 1) = algebraMap ℚ B ((d' 1 + 1 : ℕ) : ℚ) := by simp
      rw [e, ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
    calc coeff d H = coeff d H * ((d' 1 : B) + 1) * algebraMap ℚ B ((d' 1 + 1 : ℕ) : ℚ)⁻¹ := by
          rw [mul_assoc, mul_comm ((d' 1 : B) + 1), hu, mul_one]
      _ = 0 := by rw [this, zero_mul]

/-- `g` is a logarithm, `g(F(x, y)) = g(x) + g(y)`. -/
theorem logF_subst_F :
    (logF F).subst F.toPowerSeries =
      (logF F).subst (X 0 : MvPowerSeries (Fin 2) B) +
        (logF F).subst (X 1 : MvPowerSeries (Fin 2) B) := by
  have hF := F.zero_constantCoeff
  have hX (i : Fin 2) : constantCoeff (X i : MvPowerSeries (Fin 2) B) = 0 := constantCoeff_X i
  rw [← sub_eq_zero, sub_add_eq_sub_sub]
  apply eq_zero_of_pderiv
  · rw [map_sub, map_sub, pderiv_powerSeries_subst hF, pderiv_powerSeries_subst (hX 0),
      pderiv_powerSeries_subst (hX 1), pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
      logF, derivative_integ, mul_zero, sub_zero, mul_one, sub_eq_zero]
    have h1 := congrArg (PowerSeries.subst F.toPowerSeries) (omega_mul_psi F)
    have h2 := congrArg (PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) B)) (omega_mul_psi F)
    rw [PowerSeries.subst_mul (PowerSeries.HasSubst.of_constantCoeff_zero hF),
      omega_subst F hF, omega_subst_F] at h1
    rw [PowerSeries.subst_mul (PowerSeries.HasSubst.X 1), omega_subst F (hX 1)] at h2
    have e1 : PowerSeries.subst F.toPowerSeries (1 : PowerSeries B) = 1 := subst_one' fun _ ↦ hF
    have e2 : PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) B) (1 : PowerSeries B) = 1 :=
      subst_one' fun _ ↦ hX 1
    rw [e1] at h1
    rw [e2] at h2
    change (psi F).subst F.toPowerSeries * dF F = (psi F).subst (X 1 : MvPowerSeries (Fin 2) B)
    set ψF := (psi F).subst F.toPowerSeries
    set ψ1 := (psi F).subst (X 1 : MvPowerSeries (Fin 2) B)
    set ω1 := (dF F).subst ![(X 1 : MvPowerSeries (Fin 2) B), 0]
    linear_combination ψ1 * h1 - (ψF * dF F) * h2
  · have hs : ∀ i, constantCoeff (![(X 0 : MvPowerSeries (Fin 2) B), 0] i) = 0 :=
      fun i ↦ by fin_cases i <;> simp
    rw [subst_sub (hasSubst_of_constantCoeff_zero hs), subst_sub
      (hasSubst_of_constantCoeff_zero hs), powerSeries_subst_subst _ hF hs,
      powerSeries_subst_subst _ (hX 0) hs, powerSeries_subst_subst _ (hX 1) hs,
      F.add_zero (PowerSeries.HasSubst.X 0),
      subst_X (hasSubst_of_constantCoeff_zero hs), subst_X (hasSubst_of_constantCoeff_zero hs)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self,
      zero_sub, neg_eq_zero]
    exact PowerSeries.subst_zero_of_constantCoeff_zero (constantCoeff_logF F)

end Log

section Iso

variable {B : Type*} [CommRing B] [Algebra ℚ B] (F : _root_.FormalGroup B)

theorem isUnit_coeff_one_logF : IsUnit (PowerSeries.coeff 1 (logF F)) := by
  rw [coeff_one_logF]
  exact isUnit_one

/-- The exponential `g⁻¹` of `F`. -/
def expF : PowerSeries B := (logF F).substInvOfIsUnit (isUnit_coeff_one_logF F)

theorem constantCoeff_expF : PowerSeries.constantCoeff (expF F) = 0 :=
  PowerSeries.constantCoeff_substInvOfIsUnit _ _

theorem logF_subst_expF : (logF F).subst (expF F) = PowerSeries.X :=
  PowerSeries.subst_substInvOfIsUnit_right _ (constantCoeff_logF F) _

theorem expF_subst_logF : (expF F).subst (logF F) = PowerSeries.X :=
  PowerSeries.subst_substInvOfIsUnit_left _ (constantCoeff_logF F) _

/-- The isomorphism `g⁻¹ : G₀ → F` from a law `G₀(x, y) = x + y`. -/
def isoOfLog (G₀ : _root_.FormalGroup B) (hG₀ : G₀.toPowerSeries = X 0 + X 1) :
    _root_.FormalGroup.Iso G₀ F where
  hom := expF F
  inv := logF F
  constantCoeff_hom := constantCoeff_expF F
  constantCoeff_inv := constantCoeff_logF F
  inv_subst_hom := logF_subst_expF F
  hom_subst_inv := expF_subst_logF F
  map_hom := by
    have hX (i : Fin 2) : constantCoeff (X i : MvPowerSeries (Fin 2) B) = 0 := constantCoeff_X i
    have hb : ∀ i, constantCoeff ((expF F).subst (X i : MvPowerSeries (Fin 2) B)) = 0 :=
      fun i ↦ PowerSeries.constantCoeff_subst_eq_zero (hX i) _ (constantCoeff_expF F)
    have hb' := hasSubst_of_constantCoeff_zero hb
    have he := PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_expF F)
    have hl := PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_logF F)
    have hW : constantCoeff (F.toPowerSeries.subst
        fun i ↦ (expF F).subst (X i : MvPowerSeries (Fin 2) B)) = 0 := by
      rw [constantCoeff_subst_of_zero _ hb, F.zero_constantCoeff]
    have hgx (i : Fin 2) : (logF F).subst ((expF F).subst (X i : MvPowerSeries (Fin 2) B)) =
        X i := by
      rw [← PowerSeries.subst_comp_subst_apply he (PowerSeries.HasSubst.X i), logF_subst_expF,
        PowerSeries.subst_X (PowerSeries.HasSubst.X i)]
    have key : (logF F).subst (F.toPowerSeries.subst
        fun i ↦ (expF F).subst (X i : MvPowerSeries (Fin 2) B)) = X 0 + X 1 := by
      rw [← powerSeries_subst_subst _ F.zero_constantCoeff hb, logF_subst_F, subst_add hb',
        powerSeries_subst_subst _ (hX 0) hb, powerSeries_subst_subst _ (hX 1) hb,
        subst_X hb', subst_X hb', hgx, hgx]
    rw [hG₀, ← key, ← PowerSeries.subst_comp_subst_apply hl
      (PowerSeries.HasSubst.of_constantCoeff_zero hW), expF_subst_logF,
      PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero hW)]
  map_inv := by
    have hb : ∀ i, constantCoeff ((logF F).subst (X i : MvPowerSeries (Fin 2) B)) = 0 :=
      fun i ↦ PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X i) _ (constantCoeff_logF F)
    have hb' := hasSubst_of_constantCoeff_zero hb
    rw [hG₀, subst_add hb', subst_X hb', subst_X hb']
    exact logF_subst_F F

variable {K : Type*} [CommRing K] (π : B →+* K)

omit [Algebra ℚ B] in
theorem map_dF : (dF F).map π = pderiv K 1 (F.toPowerSeries.map π) := by
  ext d
  simp [dF, coeff_pderiv]

variable {F} (hπ : F.toPowerSeries.map π = X 0 + X 1)
include hπ

omit [Algebra ℚ B] in
theorem map_omega : PowerSeries.map π (omega F) = 1 := by
  have ha : HasSubst ![(PowerSeries.X : PowerSeries B), 0] :=
    hasSubst_of_constantCoeff_zero fun i ↦ by fin_cases i; exacts [constantCoeff_X (), by simp]
  change MvPowerSeries.map π (MvPowerSeries.subst _ (dF F)) = 1
  rw [map_subst ha, map_dF, hπ, map_add, pderiv_X_self,
    pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), zero_add]
  refine subst_one' fun i ↦ ?_
  fin_cases i
  · exact (congrArg _ (MvPowerSeries.map_X π ())).trans (constantCoeff_X ())
  · simp

omit [Algebra ℚ B] in
theorem map_psi : PowerSeries.map π (psi F) = 1 := by
  have := congrArg (PowerSeries.map π) (omega_mul_psi F)
  rwa [map_mul, map_omega π hπ, one_mul, map_one] at this

theorem map_logF : PowerSeries.map π (logF F) = PowerSeries.X := by
  have hψ (m : ℕ) : π (PowerSeries.coeff m (psi F)) = if m = 0 then 1 else 0 := by
    rw [← PowerSeries.coeff_map, map_psi π hπ, PowerSeries.coeff_one]
  ext n
  rw [PowerSeries.coeff_map, logF, integ, PowerSeries.coeff_mk, PowerSeries.coeff_X]
  rcases n with _ | _ | n
  · simp
  · simpa using hψ 0
  · simp [hψ]

theorem map_expF : PowerSeries.map π (expF F) = PowerSeries.X := by
  have h := congrArg (PowerSeries.map π) (expF_subst_logF F)
  have h2 : PowerSeries.map π ((expF F).subst (logF F)) =
      (PowerSeries.map π (expF F)).subst (PowerSeries.map π (logF F)) :=
    PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_logF F)) _
  rw [h2, map_logF π hπ, PowerSeries.X_subst, PowerSeries.map_X] at h
  exact h

end Iso

section Model

open CategoryTheory IsLocalRing

/-- The additive formal group law `x + y` over `ℚ`, in `fgl(ℚ)`. -/
def gaQ : _root_.FormalGroup.FGL ℚ := ⟨_root_.FormalGroup.𝔾ₐ⟩

/-- The deformation `(x + y, ℚ ≅ ℚ/0)` of `(ℚ, x + y)` to `ℚ`. -/
def defGaQ : _root_.FormalGroup.Def gaQ ℚ where
  G := gaQ
  i := residue ℚ
  reduction := rfl

theorem isUnit_intCast_of_residueField {B : Type*} [CommRing B] [IsLocalRing B]
    (j : ℚ →+* ResidueField B) (n : ℤ) (hn : n ≠ 0) : IsUnit (n : B) := by
  have h : residue B (n : B) ≠ 0 := by
    rw [map_intCast, ← map_intCast j]
    exact (map_ne_zero j).mpr (Int.cast_ne_zero.mpr hn)
  by_contra hu
  exact h ((residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr hu))

theorem isLocalHom_of_rat {B : Type*} [CommRing B] [Nontrivial B] (φ : ℚ →+* B) :
    IsLocalHom φ :=
  ⟨fun a ha ↦ by
    rcases eq_or_ne a 0 with rfl | h
    · rw [map_zero] at ha
      exact absurd ha not_isUnit_zero
    · exact h.isUnit⟩

/-- The map `ℚ → B` into a local ring whose residue field receives `ℚ`. -/
def ratHom {B : Type*} [CommRing B] [IsLocalRing B] (j : ℚ →+* ResidueField B) : ℚ →+* B :=
  IsLocalization.lift (M := nonZeroDivisors ℤ) (S := ℚ) (g := Int.castRingHom B)
    fun y ↦ isUnit_intCast_of_residueField j y (nonZeroDivisors.ne_zero y.2)

/-- The `⋆`-isomorphism `φ^*(x + y) ≅ Y` given by the exponential of `Y`. -/
def starIsoOfRat {B : Type} [CommRing B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B]
    (φ : ℚ →+* B) [IsLocalHom φ] (Y : _root_.FormalGroup.Def gaQ B) :
    defGaQ.baseChange φ ⟶ Y :=
  letI : Algebra ℚ B := φ.toAlgebra
  have hG₀ : ((_root_.FormalGroup.FGL.baseChange φ).obj gaQ).toFormalGroup.toPowerSeries =
      X 0 + X 1 := by
    change MvPowerSeries.map φ (X 0 + X 1) = X 0 + X 1
    rw [map_add, MvPowerSeries.map_X, MvPowerSeries.map_X]
  have hπ : Y.G.toFormalGroup.toPowerSeries.map (residue B) = X 0 + X 1 := by
    have h := congrArg
      (fun G : _root_.FormalGroup.FGL (ResidueField B) ↦ G.toFormalGroup.toPowerSeries)
      Y.reduction
    change MvPowerSeries.map Y.i (X 0 + X 1) = _ at h
    rw [map_add, MvPowerSeries.map_X, MvPowerSeries.map_X] at h
    exact h.symm
  ⟨isoOfLog Y.G.toFormalGroup _ hG₀, RingHom.ext_rat _ _, map_expF (residue B) hπ⟩

/-- Universality of `(x + y, ℚ)`: the classifying map is the unique map `ℚ → B`, and the
exponential of the deformation is the `⋆`-isomorphism. -/
theorem isUniversal_defGaQ : defGaQ.IsUniversal := by
  intro B _ _ _ Y
  have := isLocalHom_of_rat (ratHom Y.i)
  exact ⟨ratHom Y.i, ⟨inferInstance, ⟨starIsoOfRat (ratHom Y.i) Y⟩⟩,
    fun ψ _ ↦ RingHom.ext_rat ψ _⟩

/-- The universal deformation of the additive formal group law `x + y` over `ℚ`: the ring is
`E = ℚ` and the deformation is `(x + y, id)`. Every deformation `(G, j)` to a complete local ring
`B` is classified by the unique map `ℚ → B`, and the `⋆`-isomorphism `x + y ≅ G` is the
exponential of `G` (the inverse of its logarithm `∫ dx / ∂₂G(x, 0)`). This is the characteristic
zero case of Rezk's §4.3–4.4 notion, where every formal group law is strictly isomorphic to
`x + y` and the deformation space is a point. -/
def universalDeformationGaQ : _root_.FormalGroup.UniversalDeformation.{0, 0} gaQ where
  E := ℚ
  toDef := defGaQ
  isUniversal := isUniversal_defGaQ

/-- The universal deformation `(ℚ, x + y)` of the additive formal group law over `ℚ`
(`universalDeformationGaQ`), under a shorter name. -/
def udQ : _root_.FormalGroup.UniversalDeformation.{0, 0} gaQ := universalDeformationGaQ

end Model

end HT.Witnesses.RingTheory.FormalGroup.LubinTate
