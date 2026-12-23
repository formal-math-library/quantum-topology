/-
The logarithm of a formal group law over the rational numbers.
-/
import Canon.Lemmas.ComplementaryLemmas.Landweber.ChainRule
import Canon.RingTheory.FormalGroup.Logarithm
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The logarithm of a formal group law over a `ℚ`-algebra

Let `F` be a formal group law over a `ℚ`-algebra and `ω(x) = ∂₂F(x, 0)`.  Associativity gives
`ω(F(x, y)) = ∂₂F(x, y) ω(y)`, and therefore the integral of `1 / ω` is a logarithm of `F`.
-/

noncomputable section

open MvPowerSeries FormalGroup

namespace ComplementaryLemmas.Landweber

variable {B : Type*} [CommRing B]

/-- Substitution into a series in two variables, in two steps. -/
theorem subst_pair_subst {τ υ : Type*} [Finite τ] (P : MvPowerSeries (Fin 2) B)
    {u v : MvPowerSeries τ B} (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    {b : τ → MvPowerSeries υ B} (hb : HasSubst b) :
    (P.subst ![u, v]).subst b = P.subst ![u.subst b, v.subst b] := by
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun i ↦ by fin_cases i <;> simpa) hb]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The series `ω(x) = ∂₂F(x, 0)` of a formal group law `F`. -/
def invariantSeries (F : FormalGroup B) : PowerSeries B :=
  MvPowerSeries.subst ![(PowerSeries.X : PowerSeries B), 0] (pderiv B 1 F.toPowerSeries)

/-- The value of `ω` at a series `u` without constant term is `∂₂F(u, 0)`. -/
theorem invariantSeries_subst (F : FormalGroup B) {τ : Type*} {u : MvPowerSeries τ B}
    (hu : constantCoeff u = 0) :
    (invariantSeries F).subst u = (pderiv B 1 F.toPowerSeries).subst ![u, 0] := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero hu
  have hX : MvPowerSeries.subst (fun _ ↦ u) (PowerSeries.X : PowerSeries B) = u :=
    PowerSeries.subst_X hs
  have h0 : MvPowerSeries.subst (fun _ : Unit ↦ u) (0 : PowerSeries B) = 0 := by
    rw [← substAlgHom_apply hs.const, map_zero]
  refine (subst_pair_subst _ PowerSeries.constantCoeff_X (map_zero _) hs.const).trans ?_
  rw [hX, h0]

/-- The constant coefficient of `ω` is `1`. -/
theorem constantCoeff_invariantSeries (F : FormalGroup B) :
    (invariantSeries F).constantCoeff = 1 := by
  have ha : ∀ i, constantCoeff (![(PowerSeries.X : PowerSeries B), 0] i) = 0 := fun i ↦ by
    fin_cases i
    exacts [PowerSeries.constantCoeff_X, map_zero _]
  have hs := hasSubst_of_constantCoeff_zero ha
  have hc : constantCoeff (pderiv B 1 F.toPowerSeries - 1) = 0 := by
    rw [map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, _root_.zero_add,
      F.lin_coeff_Y]
    simp
  have h := constantCoeff_subst_eq_zero hs ha hc
  rwa [subst_sub hs, ← substAlgHom_apply hs 1, map_one, map_sub, map_one, sub_eq_zero] at h

/-- Associativity, differentiated in the last variable: `ω(F(x, y)) = ∂₂F(x, y) ω(y)`. -/
theorem invariantSeries_subst_law (F : FormalGroup B) :
    (invariantSeries F).subst F.toPowerSeries = pderiv B 1 F.toPowerSeries *
      (invariantSeries F).subst (X 1 : MvPowerSeries (Fin 2) B) := by
  have hX {n : ℕ} (i : Fin n) : constantCoeff (X i : MvPowerSeries (Fin n) B) = 0 :=
    constantCoeff_X i
  have hF {i j : Fin 3} :
      constantCoeff (F.toPowerSeries.subst ![(X i : MvPowerSeries (Fin 3) B), X j]) = 0 :=
    constantCoeff_subst_eq_zero .X_X (fun k ↦ by fin_cases k <;> simp) F.zero_constantCoeff
  -- the derivative of associativity in the last of three variables
  have h := congrArg (pderiv B (2 : Fin 3)) F.assoc
  rw [pderiv_subst (HasSubst.cons_subst_zero_left _ _ _ F.zero_constantCoeff),
    pderiv_subst (HasSubst.cons_subst_zero_right _ _ _ F.zero_constantCoeff)] at h
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h
  rw [pderiv_subst .X_X, pderiv_subst .X_X] at h
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, pderiv_X_self, pderiv_X_of_ne (show (0 : Fin 3) ≠ 2 by decide),
    pderiv_X_of_ne (show (1 : Fin 3) ≠ 2 by decide), mul_zero, _root_.zero_add, _root_.add_zero,
    mul_one] at h
  -- put the last variable to zero
  let s : Fin 3 → MvPowerSeries (Fin 2) B := ![X 0, X 1, 0]
  have hs : HasSubst s := hasSubst_of_constantCoeff_zero fun i ↦ by fin_cases i <;> simp [s]
  have hX0 : (X 0 : MvPowerSeries (Fin 3) B).subst s = X 0 := subst_X hs 0
  have hX1 : (X 1 : MvPowerSeries (Fin 3) B).subst s = X 1 := subst_X hs 1
  have hX2 : (X 2 : MvPowerSeries (Fin 3) B).subst s = 0 := subst_X hs 2
  have hself (P : MvPowerSeries (Fin 2) B) : P.subst ![X 0, X 1] = P := by
    refine Eq.trans ?_ (congrFun subst_self P)
    congr 1
    funext i
    fin_cases i <;> rfl
  have h' := congrArg (MvPowerSeries.subst s) h
  rw [subst_mul hs, subst_pair_subst _ hF (hX 2) hs, subst_pair_subst _ (hX 0) hF hs,
    subst_pair_subst _ (hX 1) (hX 2) hs, subst_pair_subst _ (hX 0) (hX 1) hs,
    subst_pair_subst _ (hX 1) (hX 2) hs, hX0, hX1, hX2, hself,
    F.add_zero (PowerSeries.HasSubst.X 1), hself] at h'
  rw [invariantSeries_subst F F.zero_constantCoeff, invariantSeries_subst F (hX 1), h']

variable [Algebra ℚ B]

/-- Over a `ℚ`-algebra every power series has an antiderivative without constant term. -/
theorem exists_derivative_eq (h : PowerSeries B) :
    ∃ f : PowerSeries B, f.constantCoeff = 0 ∧ PowerSeries.derivative B f = h := by
  refine ⟨PowerSeries.mk fun n ↦ algebraMap ℚ B (n : ℚ)⁻¹ * PowerSeries.coeff (n - 1) h, ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    simp
  · ext n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, Nat.add_sub_cancel]
    have e : (n : B) + 1 = algebraMap ℚ B ((n + 1 : ℕ) : ℚ) := by simp
    rw [e, mul_right_comm, ← map_mul, inv_mul_cancel₀ (by positivity), map_one, one_mul]

/-- Over a `ℚ`-algebra a series in two variables vanishes if it does so for `y = 0` and does not
depend on `y`. -/
theorem eq_zero_of_pderiv_eq_zero {H : MvPowerSeries (Fin 2) B} (h1 : pderiv B 1 H = 0)
    (h0 : H.subst ![(X 0 : MvPowerSeries (Fin 2) B), 0] = 0) : H = 0 := by
  have hr : rescale ![1, 0] H = 0 := by
    rw [rescale_eq_subst, ← h0]
    congr 1
    funext i
    fin_cases i <;> simp
  ext d
  rw [coeff_zero]
  rcases Nat.eq_zero_or_pos (d 1) with hd | hd
  · have h := congrArg (coeff d) hr
    rw [coeff_rescale, coeff_zero, Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _),
      Fin.prod_univ_two, hd] at h
    simpa using h
  · have h := congrArg (coeff (d - Finsupp.single 1 1)) h1
    rw [coeff_pderiv, coeff_zero, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hd)] at h
    have hu : IsUnit (((d - Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1 + 1 : ℕ) : B) := by
      rw [← map_natCast (algebraMap ℚ B)]
      exact (IsUnit.mk0 _ (by positivity)).map (algebraMap ℚ B)
    refine hu.mul_left_eq_zero.mp ?_
    simpa using h

/-- Every formal group law over a `ℚ`-algebra has a logarithm. -/
theorem exists_isLogarithm (F : FormalGroup B) : ∃ f, IsLogarithm F f := by
  have hF := F.zero_constantCoeff
  have hX (i : Fin 2) : constantCoeff (X i : MvPowerSeries (Fin 2) B) = 0 := constantCoeff_X i
  let ω := invariantSeries F
  let ψ := PowerSeries.invOfUnit ω 1
  have hψ : ω * ψ = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by rw [constantCoeff_invariantSeries, Units.val_one])
  obtain ⟨f, hf, hf'⟩ := exists_derivative_eq ψ
  refine ⟨f, hf, ?_, ?_⟩
  · have h := PowerSeries.coeff_derivative f 0
    rw [hf', PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_invOfUnit,
      inv_one, Units.val_one] at h
    simpa using h.symm
  · have hd {a : MvPowerSeries (Fin 2) B} (ha : constantCoeff a = 0) :
        pderiv B 1 (f.subst a) = ψ.subst a * pderiv B 1 a := by
      rw [← hf']
      exact (pderiv_subst (PowerSeries.HasSubst.of_constantCoeff_zero ha).const f 1).trans
        (Fintype.sum_unique _)
    have hω {a : MvPowerSeries (Fin 2) B} (ha : constantCoeff a = 0) :
        ω.subst a * ψ.subst a = 1 := by
      have hs := PowerSeries.HasSubst.of_constantCoeff_zero ha
      rw [← PowerSeries.subst_mul hs, hψ, ← PowerSeries.coe_substAlgHom hs, map_one]
    rw [← sub_eq_zero, sub_add_eq_sub_sub]
    refine eq_zero_of_pderiv_eq_zero ?_ ?_
    · rw [map_sub, map_sub, hd hF, hd (hX 0), hd (hX 1), pderiv_X_self,
        pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, sub_zero, mul_one]
      have h1 := hω hF
      have h2 := hω (hX 1)
      rw [invariantSeries_subst_law] at h1
      linear_combination ψ.subst (X 1 : MvPowerSeries (Fin 2) B) * h1 -
        ψ.subst F.toPowerSeries * pderiv B 1 F.toPowerSeries * h2
    · have hs : HasSubst ![(X 0 : MvPowerSeries (Fin 2) B), 0] := .X_zero
      have hc {a : MvPowerSeries (Fin 2) B} (ha : constantCoeff a = 0) :
          MvPowerSeries.subst ![(X 0 : MvPowerSeries (Fin 2) B), 0] (f.subst a) =
            f.subst (a.subst ![(X 0 : MvPowerSeries (Fin 2) B), 0]) :=
        subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero ha).const hs f
      rw [subst_sub hs, subst_sub hs, hc hF, hc (hX 0), hc (hX 1), subst_X hs, subst_X hs,
        F.add_zero (PowerSeries.HasSubst.X 0)]
      simp [PowerSeries.subst_zero_of_constantCoeff_zero hf]

end ComplementaryLemmas.Landweber
