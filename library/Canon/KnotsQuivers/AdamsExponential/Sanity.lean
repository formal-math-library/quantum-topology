/-
Tests for the plethystic exponential.
-/
import Canon.KnotsQuivers.AdamsExponential
import Canon.KnotsQuivers.DonaldsonThomas
import Canon.KnotsQuivers.LMOV
import Canon.KnotsQuivers.PlethysticExponential
import Canon.Lemmas.FoamCategories.KnotsQuivers.AdamsExponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Tests for the plethystic exponential

* the endomorphisms are determined by their values at the generators;
* the coefficients in degrees zero, one and two;
* a family that does not involve a variable has an exponential free of it;
* sums go to products, a monomial to the geometric series, minus a monomial to its inverse, and
  these laws determine the exponential on integral combinations of such monomials;
* the Adams operations: values at the variables and at rationals, composition, agreement with
  those of `ℚ(q)` and `ℚ(a, q)`;
* over `ℚ(q)` this is the exponential of the source, and `plethysticExp` is that of `f / (q⁻¹ - q)`.
-/

noncomputable section

namespace KnotsQuivers.AdamsExponentialSanity

variable {K : Type} [Field K] [CharZero K] {σ ι : Type} (v : ι → K)
  (hi : AlgebraicIndependent ℚ v) (hv : Subfield.closure (Set.range v) = ⊤)

/-- Generation determines the operations. -/
theorem adams_unique (φ : K →+* K) {s : ℕ} (hs : s ≠ 0) (hφ : ∀ i, φ (v i) = v i ^ s) :
    φ = adamsOperation v hi hv s :=
  eq_adamsOperation v hi hv φ hs hφ

/-- The operation at `1` is the identity. -/
theorem adams_one : adamsOperation v hi hv 1 = RingHom.id K :=
  (eq_adamsOperation v hi hv _ one_ne_zero fun i => by simp).symm

omit [CharZero K] in
/-- The exponent has no constant term. -/
lemma constantCoeff_sum (ψ : ℕ → K →+* K) (f : MvPowerSeries σ K) :
    MvPowerSeries.constantCoeff (adamsSum ψ f) = 0 := by
  classical
  show adamsSum ψ f 0 = 0
  simp [adamsSum]

/-- The coefficients of an exponential, as finite sums. -/
lemma coeff_exp_subst (g : MvPowerSeries σ K) (hg : MvPowerSeries.constantCoeff g = 0)
    (e : σ →₀ ℕ) :
    MvPowerSeries.coeff e ((PowerSeries.exp K).subst g) =
      ∑ d ∈ Finset.range (e.degree + 1), (d.factorial : K)⁻¹ * MvPowerSeries.coeff e (g ^ d) := by
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hg),
    finsum_eq_sum_of_support_subset _ (s := Finset.range (e.degree + 1))]
  · exact Finset.sum_congr rfl fun d _ => by simp [PowerSeries.coeff_exp]
  · intro d hd
    by_contra h
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at h
    refine hd ?_
    show _ • MvPowerSeries.coeff e (g ^ d) = 0
    rw [MvPowerSeries.coeff_eq_zero_of_constantCoeff_nilpotent (f := g) (m := 1) (by simp [hg])
      (by omega), smul_zero]

/-- The constant term is one, whatever the constant term of the argument. -/
theorem coeff_zero (f : MvPowerSeries σ K) :
    MvPowerSeries.coeff 0 (adamsExp v hi hv f) = 1 := by
  rw [adamsExp, coeff_exp_subst _ (constantCoeff_sum _ f)]
  simp

/-- In degree one the exponential is linear. -/
theorem coeff_single_one (f : MvPowerSeries σ K) (i : σ) :
    MvPowerSeries.coeff (Finsupp.single i 1) (adamsExp v hi hv f) =
      MvPowerSeries.coeff (Finsupp.single i 1) f := by
  classical
  rw [adamsExp, coeff_exp_subst _ (constantCoeff_sum _ f), Finsupp.degree_single,
    Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, MvPowerSeries.coeff_one,
    if_neg (by simp)]
  simp [MvPowerSeries.coeff_apply, adamsSum, Finset.filter_eq_self.2,
    Finsupp.mapRange_single, adams_one v hi hv]

/-- In degree two: `f_2 + ψ_2(f_1) / 2 + f_1 ^ 2 / 2`. -/
theorem coeff_two (f : PowerSeries K) :
    PowerSeries.coeff 2 (adamsExp v hi hv f : PowerSeries K) =
      PowerSeries.coeff 2 f + adamsOperation v hi hv 2 (PowerSeries.coeff 1 f) / 2 +
        PowerSeries.coeff 1 f ^ 2 / 2 := by
  classical
  change MvPowerSeries.coeff (Finsupp.single () 2) (adamsExp v hi hv f) = _
  rw [adamsExp, coeff_exp_subst _ (constantCoeff_sum _ f), Finsupp.degree_single,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
    pow_two (adamsSum (adamsOperation v hi hv) f), MvPowerSeries.coeff_one, if_neg (by simp),
    MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single]
  simp [MvPowerSeries.coeff_apply, adamsSum, Finset.sum_filter, Finset.sum_Icc_succ_top,
    Finset.sum_range_succ, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    adams_one v hi hv]
  simp [PowerSeries.coeff, MvPowerSeries.coeff_apply]
  ring

/-- An argument that does not involve the variable `i` has an exponential free of it. -/
theorem free_of_variable (f : MvPowerSeries σ K) (i : σ)
    (hf : ∀ d : σ →₀ ℕ, d i ≠ 0 → MvPowerSeries.coeff d f = 0) (e : σ →₀ ℕ) (he : e i ≠ 0) :
    MvPowerSeries.coeff e (adamsExp v hi hv f) = 0 := by
  classical
  have hsum : ∀ a : σ →₀ ℕ, a i ≠ 0 →
      MvPowerSeries.coeff a (adamsSum (adamsOperation v hi hv) f) = 0 := by
    intro a ha
    rw [MvPowerSeries.coeff_apply, adamsSum]
    refine Finset.sum_eq_zero fun s hs => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hs
    rw [hf _ (by simpa using (Nat.div_pos (Nat.le_of_dvd (by omega) (hs.2 i)) hs.1.1).ne'),
      _root_.map_zero, mul_zero]
  have hpow : ∀ n : ℕ, ∀ a : σ →₀ ℕ, a i ≠ 0 →
      MvPowerSeries.coeff a (adamsSum (adamsOperation v hi hv) f ^ n) = 0 := by
    intro n
    induction n with
    | zero => intro a ha; rw [pow_zero, MvPowerSeries.coeff_one, if_neg]; rintro rfl; simp at ha
    | succ n ih =>
      intro a ha
      rw [pow_succ, MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [Finset.mem_antidiagonal] at hb
      rcases eq_or_ne (b.1 i) 0 with h | h
      · rw [hsum b.2 (by rw [← hb, Finsupp.add_apply, h, zero_add] at ha; exact ha), mul_zero]
      · rw [ih b.1 h, zero_mul]
  rw [adamsExp, coeff_exp_subst _ (constantCoeff_sum _ f)]
  exact Finset.sum_eq_zero fun n _ => by rw [hpow n e he, mul_zero]

/-- Sums go to products. -/
theorem exp_add (f g : MvPowerSeries σ K) :
    adamsExp v hi hv (f + g) = adamsExp v hi hv f * adamsExp v hi hv g :=
  adamsExp_add hi hv (adamsOperation v hi hv) (fun _ hs => adamsOperation_apply_var v hi hv hs) f g

/-- A monomial that every `ψ_s` raises to the power `s` goes to the geometric series. -/
theorem monomial {c : K} (hc : ∀ s, s ≠ 0 → adamsOperation v hi hv s c = c ^ s) {d : σ →₀ ℕ}
    (hd : d ≠ 0) :
    adamsExp v hi hv (MvPowerSeries.monomial d c) * (1 - MvPowerSeries.monomial d c) = 1 :=
  adamsExp_monomial_mul hi hv (adamsOperation v hi hv)
    (fun _ hs => adamsOperation_apply_var v hi hv hs) hc hd

/-- Minus such a monomial goes to the binomial `1 - c x ^ d`. -/
theorem neg_monomial {c : K} (hc : ∀ s, s ≠ 0 → adamsOperation v hi hv s c = c ^ s)
    {d : σ →₀ ℕ} (hd : d ≠ 0) :
    adamsExp v hi hv (-MvPowerSeries.monomial d c) = 1 - MvPowerSeries.monomial d c := by
  have h1 := monomial v hi hv hc hd
  have h2 : adamsExp v hi hv (MvPowerSeries.monomial d c) *
      adamsExp v hi hv (-MvPowerSeries.monomial d c) = 1 := by
    rw [← exp_add v hi hv, add_neg_cancel, adamsExp_zero hi hv (adamsOperation v hi hv)
      (fun _ hs => adamsOperation_apply_var v hi hv hs)]
  exact left_inv_eq_right_inv (mul_comm _ _ |>.trans h2) h1

/-- The two laws of the source determine the exponential on integral combinations of such
monomials. -/
theorem unique_of_laws (M : Set K) (hM : ∀ c ∈ M, ∀ s, s ≠ 0 → adamsOperation v hi hv s c = c ^ s)
    (E : MvPowerSeries σ K → MvPowerSeries σ K) (h0 : E 0 = 1)
    (hadd : ∀ f g, E (f + g) = E f * E g)
    (hmono : ∀ c ∈ M, ∀ d, d ≠ 0 →
      E (MvPowerSeries.monomial d c) * (1 - MvPowerSeries.monomial d c) = 1)
    {f : MvPowerSeries σ K} (hf : f ∈ AddSubgroup.closure
      {g | ∃ c ∈ M, ∃ d : σ →₀ ℕ, d ≠ 0 ∧ g = MvPowerSeries.monomial d c}) :
    E f = adamsExp v hi hv f :=
  eq_adamsExp_of_mem_closure hi hv (adamsOperation v hi hv)
    (fun _ hs => adamsOperation_apply_var v hi hv hs) M hM E h0 hadd hmono hf

/-- With the denominator inside, it is the series `plethysticExp`. -/
theorem plethysticExp_eq (q : K) (hq : ∀ s, s ≠ 0 → adamsOperation v hi hv s q = q ^ s)
    (f : (σ →₀ ℕ) → K) :
    plethysticExp (adamsOperation v hi hv) q hq f = adamsExp v hi hv fun d => f d / (q⁻¹ - q) :=
  (adamsExp_div hi hv (adamsOperation v hi hv) (fun _ hs => adamsOperation_apply_var v hi hv hs)
    q hq f).symm

/-- Over `ℚ(q)`: the monomial `q ^ i x ^ d` goes to `1 / (1 - q ^ i x ^ d)`, for every integer
`i` and every nonzero exponent `d`. -/
theorem qpow_monomial {τ : Type} (i : ℤ) {d : τ →₀ ℕ} (hd : d ≠ 0) :
    adamsExp (fun _ : Unit => RatFunc.X) algebraicIndependent_ratFuncX closure_range_ratFuncX
        (MvPowerSeries.monomial d (RatFunc.X ^ i : RatFunc ℚ)) *
      (1 - MvPowerSeries.monomial d (RatFunc.X ^ i : RatFunc ℚ)) = 1 :=
  monomial _ _ _ (fun s hs => by
    rw [map_zpow₀, adamsOperation_apply_var _ _ _ hs (), ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, mul_comm]) hd

/-- The operation `ψ_s` raises each variable to the power `s`. -/
theorem operation_var {s : ℕ} (hs : s ≠ 0) (i : ι) :
    adamsOperation v hi hv s (v i) = v i ^ s :=
  adamsOperation_apply_var v hi hv hs i

/-- The operations compose by multiplying their indices, and the first is the identity. -/
theorem operation_comp {s t : ℕ} (hs : s ≠ 0) (ht : t ≠ 0) :
    (adamsOperation v hi hv s).comp (adamsOperation v hi hv t) = adamsOperation v hi hv (s * t) ∧
      adamsOperation v hi hv 1 = RingHom.id K := by
  refine ⟨eq_adamsOperation v hi hv _ (Nat.mul_ne_zero hs ht) fun i => ?_,
    (eq_adamsOperation v hi hv _ one_ne_zero fun i => by simp).symm⟩
  rw [RingHom.comp_apply, operation_var v hi hv ht, map_pow, operation_var v hi hv hs, pow_mul]

/-- Over `ℚ(q)` they are the substitutions `q ↦ q ^ s`, over `ℚ(a, q)` those of both variables. -/
theorem operation_eq_substitution {s : ℕ} (hs : s ≠ 0) :
    adamsOperation (fun _ : Unit => (RatFunc.X : RatFunc ℚ)) algebraicIndependent_ratFuncX
        closure_range_ratFuncX s = qAdams s ∧
      adamsOperation (fun i => (Homfly.AQField.var i : Homfly.AQField)) algebraicIndependent_var
        closure_range_var s = Homfly.AQField.adams s :=
  ⟨(eq_adamsOperation _ _ _ _ hs fun _ => qAdams_ratFuncX hs).symm,
    (eq_adamsOperation _ _ _ _ hs (adams_var_pow s hs)).symm⟩

/-- Over `ℚ(q)` the second coefficient of `Exp ((1 + q) x)` is that of
`1 / ((1 - x) (1 - q x))`, namely `1 + q + q ^ 2`. -/
theorem exp_one_add_q :
    PowerSeries.coeff 2 (adamsExp (fun _ : Unit => RatFunc.X) algebraicIndependent_ratFuncX
        closure_range_ratFuncX
        (PowerSeries.mk fun n => if n = 1 then 1 + RatFunc.X else 0) : PowerSeries (RatFunc ℚ)) =
      1 + RatFunc.X + RatFunc.X ^ 2 := by
  rw [coeff_two, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, if_neg (by decide), if_pos rfl, map_add, map_one,
    adamsOperation_apply_var (fun _ : Unit => (RatFunc.X : RatFunc ℚ)) _ _ two_ne_zero ()]
  field_simp
  ring

/-- A rational number is no variable: no endomorphism sends `2` to `2 ^ 2`, and `2` is not
algebraically independent. -/
theorem not_of_dependent :
    ¬ AlgebraicIndependent ℚ (fun _ : Unit => (2 : ℚ)) ∧ ¬ ∃ φ : ℚ →+* ℚ, φ 2 = 2 ^ 2 := by
  refine ⟨fun h => ?_, fun ⟨φ, hφ⟩ => by rw [map_ofNat] at hφ; norm_num at hφ⟩
  exact (algebraicIndependent_unique_type_iff.1 h) (isAlgebraic_algebraMap (2 : ℚ))

end KnotsQuivers.AdamsExponentialSanity

end
