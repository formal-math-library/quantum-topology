import Canon.NumberTheory.LocalField.LubinTate
import Canon.NumberTheory.LocalField.LubinTate.Sanity
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.PowerSeries.Binomial

open scoped NNReal

noncomputable section

open FormalGroup (𝔾ₘ 𝔾ₘ_toPowerSeries)

namespace HT.Witnesses.NumberTheory.LocalField.LubinTate

variable (p : ℕ) [hp : Fact p.Prime]

/-- `(1 + X)^a ∈ ℤ_p[[X]]`, `a ∈ ℤ_p`. -/
abbrev binom (a : ℤ_[p]) : PowerSeries ℤ_[p] := PowerSeries.binomialSeries ℤ_[p] a

/-- A family of multivariate power series over `ℤ_p` whose coefficients depend continuously on
the parameter. -/
def CoeffCont {σ : Type*} (φ : ℤ_[p] → MvPowerSeries σ ℤ_[p]) : Prop :=
  ∀ e, Continuous fun t ↦ MvPowerSeries.coeff e (φ t)

variable {p}

lemma CoeffCont.add {σ : Type*} {φ ψ : ℤ_[p] → MvPowerSeries σ ℤ_[p]} (hφ : CoeffCont p φ)
    (hψ : CoeffCont p ψ) : CoeffCont p fun t ↦ φ t + ψ t := fun e ↦
  ((hφ e).add (hψ e)).congr fun _ ↦ (map_add _ _ _).symm

lemma CoeffCont.mul {σ : Type*} {φ ψ : ℤ_[p] → MvPowerSeries σ ℤ_[p]} (hφ : CoeffCont p φ)
    (hψ : CoeffCont p ψ) : CoeffCont p fun t ↦ φ t * ψ t := fun e ↦ by
  classical
  have h (t : ℤ_[p]) : MvPowerSeries.coeff e (φ t * ψ t) = ∑ x ∈ Finset.antidiagonal e,
      MvPowerSeries.coeff x.1 (φ t) * MvPowerSeries.coeff x.2 (ψ t) :=
    MvPowerSeries.coeff_mul _ _ _
  simp_rw [h]
  exact continuous_finsetSum _ fun x _ ↦ (hφ x.1).mul (hψ x.2)

/-- Substitution of a fixed series is coefficientwise continuous in the substituted series. -/
lemma CoeffCont.subst {τ : Type} {g : MvPowerSeries τ ℤ_[p]} (hg : PowerSeries.HasSubst g)
    {φ : ℤ_[p] → PowerSeries ℤ_[p]} (hφ : ∀ d, Continuous fun t ↦ PowerSeries.coeff d (φ t)) :
    CoeffCont p fun t ↦ (φ t).subst g := fun e ↦ by
  have hfin : (Function.support fun d ↦ MvPowerSeries.coeff e (g ^ d)).Finite := by
    have h := PowerSeries.coeff_subst_finite hg (PowerSeries.mk fun _ ↦ (1 : ℤ_[p])) e
    simp only [Function.HasFiniteSupport, PowerSeries.coeff_mk, one_smul] at h
    exact h
  have key (f : PowerSeries ℤ_[p]) : MvPowerSeries.coeff e (f.subst g) =
      ∑ d ∈ hfin.toFinset, PowerSeries.coeff d f • MvPowerSeries.coeff e (g ^ d) := by
    rw [PowerSeries.coeff_subst hg]
    refine finsum_eq_sum_of_support_subset _ fun d hd ↦ ?_
    rw [Set.Finite.coe_toFinset, Function.mem_support]
    exact right_ne_zero_of_smul hd
  simp_rw [key, smul_eq_mul]
  exact continuous_finsetSum _ fun d _ ↦ (hφ d).mul continuous_const

/-- The same for a substitution into one-variable power series. -/
lemma continuous_coeff_subst {g : PowerSeries ℤ_[p]} (hg : PowerSeries.HasSubst g)
    {φ : ℤ_[p] → PowerSeries ℤ_[p]} (hφ : ∀ d, Continuous fun t ↦ PowerSeries.coeff d (φ t))
    (e : ℕ) : Continuous fun t ↦ PowerSeries.coeff e ((φ t).subst g) := by
  have hfin : (Function.support fun d ↦ PowerSeries.coeff e (g ^ d)).Finite := by
    have h := PowerSeries.coeff_subst_finite' hg (PowerSeries.mk fun _ ↦ (1 : ℤ_[p])) e
    simp only [Function.HasFiniteSupport, PowerSeries.coeff_mk, one_smul] at h
    exact h
  have key (f : PowerSeries ℤ_[p]) : PowerSeries.coeff e (f.subst g) =
      ∑ d ∈ hfin.toFinset, PowerSeries.coeff d f • PowerSeries.coeff e (g ^ d) := by
    rw [PowerSeries.coeff_subst' hg]
    refine finsum_eq_sum_of_support_subset _ fun d hd ↦ ?_
    rw [Set.Finite.coe_toFinset, Function.mem_support]
    exact right_ne_zero_of_smul hd
  simp_rw [key, smul_eq_mul]
  exact continuous_finsetSum _ fun d _ ↦ (hφ d).mul continuous_const

/-- Two coefficientwise continuous families agreeing at every `n ∈ ℕ` agree everywhere. -/
lemma CoeffCont.eq_of_natCast {σ : Type*} {φ ψ : ℤ_[p] → MvPowerSeries σ ℤ_[p]}
    (hφ : CoeffCont p φ) (hψ : CoeffCont p ψ) (h : ∀ n : ℕ, φ n = ψ n) (t : ℤ_[p]) :
    φ t = ψ t := by
  ext e
  exact congr_fun (PadicInt.denseRange_natCast.equalizer (hφ e) (hψ e)
    (funext fun n ↦ by simp [h n])) t

/-- The one-variable version of `CoeffCont.eq_of_natCast`. -/
lemma eq_of_natCast {φ ψ : ℤ_[p] → PowerSeries ℤ_[p]}
    (hφ : ∀ d, Continuous fun t ↦ PowerSeries.coeff d (φ t))
    (hψ : ∀ d, Continuous fun t ↦ PowerSeries.coeff d (ψ t)) (h : ∀ n : ℕ, φ n = ψ n)
    (t : ℤ_[p]) : φ t = ψ t := by
  ext d
  exact congr_fun (PadicInt.denseRange_natCast.equalizer (hφ d) (hψ d)
    (funext fun n ↦ by simp [h n])) t

lemma continuous_coeff_binom_sub_one (d : ℕ) :
    Continuous fun a : ℤ_[p] ↦ PowerSeries.coeff d (binom p a - 1) := by
  simp_rw [map_sub, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]
  exact (PadicInt.continuous_choose d).sub continuous_const

lemma constantCoeff_binom_sub_one (a : ℤ_[p]) : (binom p a - 1).constantCoeff = 0 := by
  rw [map_sub, PowerSeries.binomialSeries_constantCoeff, map_one, sub_self]

lemma hasSubst_binom_sub_one (a : ℤ_[p]) : PowerSeries.HasSubst (binom p a - 1) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_binom_sub_one a)

lemma binom_natCast (n : ℕ) : binom p (n : ℤ_[p]) = (1 + PowerSeries.X) ^ n :=
  PowerSeries.binomialSeries_nat n

lemma binom_add (a b : ℤ_[p]) : binom p (a + b) = binom p a * binom p b :=
  PowerSeries.binomialSeries_add a b

lemma binom_natCast_mul (n : ℕ) (b : ℤ_[p]) : binom p (n * b) = binom p b ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, binom_add, ih, pow_succ]

/-- `((1 + X)^n - 1)(g) = (1 + g)^n - 1`. -/
lemma subst_one_add_X_pow_sub_one {τ : Type} {g : MvPowerSeries τ ℤ_[p]}
    (hg : PowerSeries.HasSubst g) (n : ℕ) :
    ((1 + PowerSeries.X) ^ n - 1 : PowerSeries ℤ_[p]).subst g = (1 + g) ^ n - 1 := by
  rw [← PowerSeries.coe_substAlgHom hg, map_sub, map_pow, map_add, map_one,
    PowerSeries.coe_substAlgHom, PowerSeries.subst_X hg]

/-- `𝔾̂_m(f, g) = f + g + f g`. -/
lemma subst_𝔾ₘ {τ : Type} (f : Fin 2 → MvPowerSeries τ ℤ_[p]) (hf : MvPowerSeries.HasSubst f) :
    (𝔾ₘ (R := ℤ_[p])).toPowerSeries.subst f = f 0 + f 1 + f 0 * f 1 := by
  rw [𝔾ₘ_toPowerSeries, MvPowerSeries.subst_add hf, MvPowerSeries.subst_add hf,
    MvPowerSeries.subst_mul hf, MvPowerSeries.subst_X hf, MvPowerSeries.subst_X hf]

lemma hasSubst_𝔾ₘ : PowerSeries.HasSubst (𝔾ₘ (R := ℤ_[p])).toPowerSeries :=
  PowerSeries.HasSubst.of_constantCoeff_zero (𝔾ₘ (R := ℤ_[p])).zero_constantCoeff

lemma hasSubst_binom_X (a : ℤ_[p]) : MvPowerSeries.HasSubst fun i : Fin 2 ↦
    (binom p a - 1).subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℤ_[p]) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦
    PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) _
      (constantCoeff_binom_sub_one a)

/-- `[a]` is an endomorphism of `𝔾̂_m`: `(1 + 𝔾̂_m(X, Y))^a = (1 + X)^a (1 + Y)^a`. -/
lemma binom_map_add (a : ℤ_[p]) : (binom p a - 1).subst (𝔾ₘ (R := ℤ_[p])).toPowerSeries =
    (𝔾ₘ (R := ℤ_[p])).toPowerSeries.subst fun i ↦
      (binom p a - 1).subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℤ_[p]) := by
  let u (i : Fin 2) (t : ℤ_[p]) : MvPowerSeries (Fin 2) ℤ_[p] :=
    (binom p t - 1).subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℤ_[p])
  have hu (i : Fin 2) : CoeffCont p (u i) :=
    CoeffCont.subst (PowerSeries.HasSubst.X i) continuous_coeff_binom_sub_one
  rw [subst_𝔾ₘ _ (hasSubst_binom_X a)]
  refine CoeffCont.eq_of_natCast (φ := fun t ↦ (binom p t - 1).subst
      (𝔾ₘ (R := ℤ_[p])).toPowerSeries) (ψ := fun t ↦ u 0 t + u 1 t + u 0 t * u 1 t)
    (CoeffCont.subst hasSubst_𝔾ₘ continuous_coeff_binom_sub_one)
    (((hu 0).add (hu 1)).add ((hu 0).mul (hu 1))) (fun n ↦ ?_) a
  simp only [u, binom_natCast]
  rw [subst_one_add_X_pow_sub_one hasSubst_𝔾ₘ, subst_one_add_X_pow_sub_one (.X 0),
    subst_one_add_X_pow_sub_one (.X 1), 𝔾ₘ_toPowerSeries,
    show (1 + (MvPowerSeries.X 0 + MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1) :
      MvPowerSeries (Fin 2) ℤ_[p]) = (1 + MvPowerSeries.X 0) * (1 + MvPowerSeries.X 1) by ring,
    mul_pow]
  ring

/-- `[a b] = [a] ∘ [b]`: `(1 + ((1 + X)^b - 1))^a = (1 + X)^{a b}`. -/
lemma binom_mul (a b : ℤ_[p]) : binom p (a * b) - 1 = (binom p a - 1).subst (binom p b - 1) := by
  refine eq_of_natCast (φ := fun t ↦ binom p (t * b) - 1)
    (ψ := fun t ↦ (binom p t - 1).subst (binom p b - 1))
    (fun d ↦ (continuous_coeff_binom_sub_one d).comp (continuous_id.mul continuous_const))
    (continuous_coeff_subst (hasSubst_binom_sub_one b) continuous_coeff_binom_sub_one)
    (fun n ↦ ?_) a
  simp only [binom_natCast, subst_one_add_X_pow_sub_one (hasSubst_binom_sub_one b),
      add_sub_cancel, binom_natCast_mul]

/-- The Lubin–Tate formal `ℤ_p`-module `𝔾̂_m` as a formal `ℤ_p`-module over `ℤ_p`. -/
def multiplicative : FormalAModule ℤ_[p] ℤ_[p] where
  law := { toFormalGroup := 𝔾ₘ }
  smul a := binom p a - 1
  constantCoeff_smul := constantCoeff_binom_sub_one
  smul_map_add := binom_map_add
  smul_add a b := by
    have hs : MvPowerSeries.HasSubst ![binom p a - 1, binom p b - 1] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
        fin_cases i
        exacts [constantCoeff_binom_sub_one a, constantCoeff_binom_sub_one b]
    show _ = (𝔾ₘ (R := ℤ_[p])).toPowerSeries.subst _
    rw [subst_𝔾ₘ _ hs, binom_add]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  smul_mul := binom_mul
  smul_one := by
    rw [show (1 : ℤ_[p]) = ((1 : ℕ) : ℤ_[p]) from Nat.cast_one.symm, binom_natCast, pow_one,
      add_sub_cancel_left]
  coeff_one_smul a := by
    rw [map_sub, PowerSeries.binomialSeries_coeff, Ring.choose_one_right, PowerSeries.coeff_one,
      if_neg one_ne_zero, sub_zero, smul_eq_mul, mul_one, Algebra.algebraMap_self_apply]

lemma card_quot_padicInt : Nat.card (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) = p := by
  rw [← PadicInt.maximalIdeal_eq_span_p]
  exact (Nat.card_congr PadicInt.residueField.toEquiv).trans (Nat.card_zmod p)

/-- `[p](X) = (1 + X)^p - 1 ∈ ℰ_p`: `pX` modulo degree `2`, `X^p` modulo `p`. -/
theorem multiplicative_smul_mem_lubinTateSeries :
    (multiplicative (p := p)).smul (p : ℤ_[p]) ∈ PowerSeries.lubinTateSeries (p : ℤ_[p]) := by
  have hp' : p.Prime := hp.out
  have hcoeff (n : ℕ) : PowerSeries.coeff n ((1 + PowerSeries.X) ^ p - 1 : PowerSeries ℤ_[p]) =
      (p.choose n : ℤ_[p]) - if n = 0 then 1 else 0 := by
    rw [map_sub, PowerSeries.coeff_one, ← Polynomial.coe_X, ← Polynomial.coe_one,
      ← Polynomial.coe_add, ← Polynomial.coe_pow, Polynomial.coeff_coe,
      Polynomial.coeff_one_add_X_pow]
  show binom p (p : ℤ_[p]) - 1 ∈ _
  rw [binom_natCast, PowerSeries.lubinTateSeries, Set.mem_ofPred_eq, card_quot_padicInt]
  refine ⟨by simp, ?_, fun n ↦ ?_⟩
  · rw [hcoeff, Nat.choose_one_right, if_neg one_ne_zero, sub_zero]
  · rw [hcoeff, PowerSeries.coeff_X_pow, Ideal.mem_span_singleton]
    rcases Nat.lt_trichotomy n p with h | h | h
    · rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0, if_pos rfl, if_neg hp'.ne_zero.symm, Nat.choose_zero_right, Nat.cast_one,
          sub_self, sub_zero]
        exact dvd_zero _
      · rw [if_neg h0.ne', if_neg h.ne, sub_zero, sub_zero]
        exact Nat.cast_dvd_cast (hp'.dvd_choose_self h0.ne' h)
    · rw [h, if_neg hp'.ne_zero, if_pos rfl, Nat.choose_self, Nat.cast_one, sub_zero, sub_self]
      exact dvd_zero _
    · rw [if_neg (by omega), if_neg h.ne', Nat.choose_eq_zero_of_lt h, Nat.cast_zero, sub_zero,
        sub_zero]
      exact dvd_zero _

/-- The Lubin–Tate formal `ℤ_p`-module `𝔾̂_m` for `ϖ = p`: `F_e` with `e(X) = (1 + X)^p - 1`,
`[a](X) = (1 + X)^a - 1` for `a ∈ ℤ_p` (Hazewinkel (32.1.2); Milne, CFT, Ch. I, Example 2.13).
-/
def lubinTateMultiplicative : LubinTateModule ℤ_[p] (p : ℤ_[p]) where
  toFormalAModule := multiplicative
  smul_mem_lubinTateSeries := multiplicative_smul_mem_lubinTateSeries

/-- The model: the Lubin–Tate formal `ℤ_2`-module `𝔾̂_m` over `ℤ_2` for `ϖ = 2`, with
`[a](X) = (1 + X)^a - 1` and `e(X) = [2](X) = 2X + X^2 ∈ ℰ_2` (Hazewinkel (32.1.2)). -/
def modelGm : LubinTateModule ℤ_[2] (2 : ℤ_[2]) := by
  simpa using lubinTateMultiplicative (p := 2)

/-- `ℚ₃(i)`, `i² = -1`. -/
abbrev Q3i : Type := QuadraticAlgebra ℚ_[3] (-1) 0

lemma padicInt_three_mem_max {z : ℤ_[3]} (h : PadicInt.toZMod z = 0) : ‖z‖ < 1 := by
  rw [← PadicInt.mem_nonunits, ← IsLocalRing.mem_maximalIdeal, ← PadicInt.ker_toZMod]
  exact h

lemma padicInt_three_unit {z : ℤ_[3]} (h : PadicInt.toZMod z ≠ 0) : ‖z‖ = 1 := by
  refine le_antisymm (PadicInt.norm_le_one z) (not_lt.1 fun hz ↦ h ?_)
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
    PadicInt.mem_nonunits]
  exact hz

/-- `‖1 + t²‖ = 1` for `t ∈ ℤ₃`: `-1` is not a square modulo `3`. -/
lemma norm_one_add_sq (t : ℚ_[3]) (ht : ‖t‖ ≤ 1) : ‖1 + t ^ 2‖ = 1 := by
  set t' : ℤ_[3] := ⟨t, ht⟩
  have h : PadicInt.toZMod (1 + t' ^ 2) ≠ 0 := by
    rw [map_add, map_one, map_pow]
    generalize PadicInt.toZMod t' = x
    revert x; decide
  rw [← padicInt_three_unit h, ← PadicInt.padic_norm_e_of_padicInt]
  push_cast; rfl

lemma norm_sq_add_sq (a b : ℚ_[3]) : ‖a ^ 2 + b ^ 2‖ = max ‖a‖ ‖b‖ ^ 2 := by
  wlog hab : ‖b‖ ≤ ‖a‖ generalizing a b
  · rw [add_comm, max_comm]; exact this b a (le_of_not_ge hab)
  rw [max_eq_left hab]
  rcases eq_or_ne a 0 with rfl | ha
  · simp_all
  have ht : ‖b / a‖ ≤ 1 := by
    rw [norm_div]; exact div_le_one_of_le₀ hab (norm_nonneg _)
  have : a ^ 2 + b ^ 2 = a ^ 2 * (1 + (b / a) ^ 2) := by field_simp
  rw [this, norm_mul, norm_one_add_sq _ ht, mul_one, norm_pow]

lemma not_sq_eq_neg_one (r : ℚ_[3]) : r ^ 2 ≠ -1 := by
  intro h
  have := norm_sq_add_sq r 1
  rw [h, one_pow, neg_add_cancel, norm_zero, norm_one] at this
  have h1 : (0:ℝ) < max ‖r‖ 1 ^ 2 := by positivity
  linarith

instance : Fact (∀ r : ℚ_[3], r ^ 2 ≠ -1 + 0 * r) := ⟨fun r ↦ by simpa using not_sq_eq_neg_one r⟩

lemma nnnorm_add_le_max (x y : ℚ_[3]) : ‖x + y‖₊ ≤ max ‖x‖₊ ‖y‖₊ := by
  rw [← NNReal.coe_le_coe, NNReal.coe_max]
  exact Padic.nonarchimedean x y

/-- `v(a + b i) = max(|a|₃, |b|₃)`. -/
def vQ3iFun (z : Q3i) : ℝ≥0 := max ‖z.re‖₊ ‖z.im‖₊

lemma vQ3iFun_sq (z : Q3i) : vQ3iFun z ^ 2 = ‖z.re ^ 2 + z.im ^ 2‖₊ := by
  ext
  simp only [vQ3iFun, NNReal.coe_pow, NNReal.coe_max, coe_nnnorm]
  rw [norm_sq_add_sq]

lemma norm_eq (z : Q3i) : QuadraticAlgebra.norm z = z.re ^ 2 + z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]; ring

/-- The valuation of `ℚ₃(i)`. -/
def vQ3i : Valuation Q3i ℝ≥0 where
  toFun := vQ3iFun
  map_zero' := by simp [vQ3iFun]
  map_one' := by simp [vQ3iFun, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' z w := by
    refine (pow_left_inj₀ zero_le zero_le two_ne_zero).1 ?_
    simp only [mul_pow, vQ3iFun_sq, ← nnnorm_mul, ← norm_eq, ← map_mul]
  map_add_le_max' z w := by
    simp only [vQ3iFun, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
    refine max_le ((nnnorm_add_le_max _ _).trans ?_) ((nnnorm_add_le_max _ _).trans ?_)
    · exact max_le_max (le_max_left _ _) (le_max_left _ _)
    · exact max_le_max (le_max_right _ _) (le_max_right _ _)

instance : Valued Q3i ℝ≥0 := Valued.mk' vQ3i

lemma v_def (z : Q3i) : Valued.v z = max ‖z.re‖₊ ‖z.im‖₊ := rfl

/-- `ℤ₃ → 𝒪[ℚ₃(i)]`. -/
def intHom : ℤ_[3] →+* Valued.integer Q3i :=
  ((algebraMap ℚ_[3] Q3i).comp (algebraMap ℤ_[3] ℚ_[3])).codRestrict _ fun a ↦ by
    rw [Valuation.mem_integer_iff, v_def]
    simp [QuadraticAlgebra.algebraMap_eq, ← NNReal.coe_le_one, PadicInt.norm_le_one]

instance : Algebra ℤ_[3] (Valued.integer Q3i) := intHom.toAlgebra

open MvPowerSeries.WithPiTopology in
/-- Evaluation at `0` gives the constant coefficient. -/
lemma eval₂_id_zero {S : Type*} [CommRing S] [UniformSpace S] [T2Space S]
    (f : PowerSeries S) : PowerSeries.eval₂ (RingHom.id S) 0 f = PowerSeries.constantCoeff f := by
  classical
  unfold PowerSeries.eval₂ MvPowerSeries.eval₂
  split_ifs with H
  · rw [MvPolynomial.eval₂_zero'_apply, RingHom.id_apply]
    conv_rhs => rw [← H.choose_spec]
    exact (MvPolynomial.coeff_coe _ _).symm
  · have := (MvPolynomial.toMvPowerSeries_isDenseInducing (R := S) (σ := Unit)).comap_nhds_neBot f
    refine Filter.Tendsto.limUnder_eq ?_
    have h : (MvPolynomial.eval₂ (RingHom.id S) fun _ ↦ (0 : S)) =
        fun p : MvPolynomial Unit S ↦ MvPowerSeries.constantCoeff (p : MvPowerSeries Unit S) :=
      funext fun p ↦ by
        rw [MvPolynomial.eval₂_zero'_apply, RingHom.id_apply]
        exact (MvPolynomial.coeff_coe _ _).symm
    rw [h]
    exact ((continuous_constantCoeff S).tendsto f).comp Filter.tendsto_comap

/-- `±3` is not a square in `ℚ₃`: its valuation is odd. -/
lemma sq_ne_three (r : ℚ_[3]) (s : ℚ_[3]) (hs : s = 3 ∨ s = -3) : r ^ 2 ≠ s := by
  intro h
  have hn : ‖r‖ ^ 2 = (3 : ℝ)⁻¹ := by
    have h3 : ‖s‖ = (3 : ℝ)⁻¹ := by
      rcases hs with rfl | rfl
      · exact_mod_cast Padic.norm_p (p := 3)
      · rw [norm_neg]; exact_mod_cast Padic.norm_p (p := 3)
    rw [← norm_pow, h, h3]
  have hr : r ≠ 0 := by rintro rfl; norm_num at hn
  rw [Padic.norm_eq_zpow_neg_valuation hr, ← zpow_natCast, ← zpow_mul, ← zpow_neg_one] at hn
  have := zpow_right_injective₀ (by norm_num : (0 : ℝ) < (3 : ℕ)) (by norm_num) hn
  omega

/-- `ℚ₃(i)` has no primitive cube root of unity. -/
lemma eq_one_of_pow_three (y : Q3i) (hy : y ^ 3 = 1) : y = 1 := by
  have h : (y - 1) * (y ^ 2 + y + 1) = 0 := by linear_combination hy
  rcases mul_eq_zero.1 h with h | h
  · exact sub_eq_zero.1 h
  exfalso
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  simp only [pow_two, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
    QuadraticAlgebra.re_zero,
    QuadraticAlgebra.im_zero] at hre him
  have hb : y.im * (2 * y.re + 1) = 0 := by linear_combination him
  rcases mul_eq_zero.1 hb with hb | ha
  · exact sq_ne_three (2 * y.re + 1) (-3) (.inr rfl)
      (by linear_combination 4 * hre + 4 * hb * y.im)
  · exact sq_ne_three (2 * y.im) 3 (.inl rfl)
      (by linear_combination (-4) * hre + (2 * y.re + 1) * ha)

lemma eq_one_of_pow_three_pow (m : ℕ) (y : Q3i) (hy : y ^ 3 ^ m = 1) : y = 1 := by
  induction m generalizing y with
  | zero => simpa using hy
  | succ m ih => exact eq_one_of_pow_three y (ih _ (by rwa [← pow_mul, ← pow_succ']))

/-- `Λ_e ∩ ℚ₃(i) = {0}` for `𝔾̂_m` over `ℤ₃`: `ℚ₃(i)` has no non-trivial `3`-power root of
unity. -/
lemma val_eq_zero_of_mem_piTorsion (x : (multiplicative (p := 3)).law.toFormalGroup.Points Q3i)
    (hx : x ∈ (multiplicative (p := 3)).piTorsion Q3i (3 : ℤ_[3])) : (x.val : Q3i) = 0 := by
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hx
  have hs : (multiplicative (p := 3)).smul ((3 : ℤ_[3]) ^ m) =
      (((1 + Polynomial.X) ^ 3 ^ m - 1 : Polynomial ℤ_[3]) : PowerSeries ℤ_[3]) := by
    show binom 3 _ - 1 = _
    rw [show (3 : ℤ_[3]) ^ m = ((3 ^ m : ℕ) : ℤ_[3]) by push_cast; rfl, binom_natCast]
    simp
  have h := hm
  simp only [FormalAModule.piPowerTorsion, Set.mem_ofPred_eq,
    FormalAModule.evalSMul_coe _ _ _ _ hs] at h
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_add,
    Polynomial.eval₂_one, Polynomial.eval₂_X, sub_eq_zero] at h
  have h' := congrArg (fun w : Valued.integer Q3i ↦ (w : Q3i)) h
  simp only [SubmonoidClass.coe_pow, Subring.coe_add, OneMemClass.coe_one] at h'
  have := eq_one_of_pow_three_pow m _ h'
  linear_combination this

/-- `[a]_F(0) = 0` in `M_e(ℚ₃(i))`. -/
lemma evalSMul_zero (a : ℤ_[3]) :
    (multiplicative (p := 3)).evalSMul Q3i a 0 = 0 := by
  rw [FormalAModule.evalSMul, eval₂_id_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    (multiplicative (p := 3)).constantCoeff_smul, map_zero]

/-- Complex conjugation `a + b i ↦ a - b i` of `ℚ₃(i)/ℚ₃`, the Frobenius. -/
def conj : Q3i ≃ₐ[ℚ_[3]] Q3i where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_mul' x y := by rw [star_mul, mul_comm]
  map_add' := star_add
  commutes' r := by ext <;> simp [QuadraticAlgebra.algebraMap_eq]

/-- `L_π · K_nr` computed in `ℚ₃(i)` with `K_nr = ℚ₃(i)`. -/
abbrev fieldE : IntermediateField ℚ_[3] Q3i :=
  (multiplicative (p := 3)).adjoinPiTorsion Q3i ℚ_[3] (3 : ℤ_[3]) ⊔ ⊤

/-- `fieldE ≃ ℚ₃(i)`. -/
def equivE : fieldE ≃ₐ[ℚ_[3]] Q3i :=
  (IntermediateField.equivOfEq (sup_top_eq _)).trans IntermediateField.topEquiv

/-- The Frobenius of `ℚ₃(i)` acting on `fieldE`. -/
def frob : Gal(fieldE/ℚ_[3]) := (equivE.trans conj).trans equivE.symm

lemma coe_frob (z : fieldE) : ((frob z : fieldE) : Q3i) = star (z : Q3i) := rfl

/-- `x ↦ v₃(x)`, `ℚ₃^× → ℤ`. -/
def valHom : ℚ_[3]ˣ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (Padic.valuation (u : ℚ_[3]))
  map_one' := by simp [Padic.valuation_one]
  map_mul' u w := by
    rw [Units.val_mul, Padic.valuation_mul u.ne_zero w.ne_zero, ofAdd_add]

/-- `s_e(x) = Frob^{v₃(x)}`. -/
def recHom : ℚ_[3]ˣ →* Gal(fieldE/ℚ_[3]) := (zpowersHom _ frob).comp valHom

lemma algebraMap_three_ne_zero : algebraMap ℤ_[3] ℚ_[3] 3 ≠ 0 := by simp

lemma recHom_three : recHom (Units.mk0 _ algebraMap_three_ne_zero) = frob := by
  have hv : Padic.valuation (algebraMap ℤ_[3] ℚ_[3] 3) = 1 := by
    rw [map_ofNat, Padic.valuation_ofNat]; simp
  show zpowersHom _ frob (Multiplicative.ofAdd (Padic.valuation _)) = frob
  rw [Units.val_mk0, hv, zpowersHom_apply, toAdd_ofAdd, zpow_one]

lemma recHom_unit (u : ℤ_[3]ˣ) :
    recHom (Units.map (algebraMap ℤ_[3] ℚ_[3]).toMonoidHom u) = 1 := by
  have hu : ‖(u : ℤ_[3])‖ = 1 := PadicInt.isUnit_iff.1 u.isUnit
  have h0 : ((u : ℤ_[3]) : ℚ_[3]) ≠ 0 := by
    intro h; rw [← PadicInt.padic_norm_e_of_padicInt, h, norm_zero] at hu; exact zero_ne_one hu
  have hv : Padic.valuation ((u : ℤ_[3]) : ℚ_[3]) = 0 := by
    rw [← PadicInt.padic_norm_e_of_padicInt, Padic.norm_eq_zpow_neg_valuation h0] at hu
    have := zpow_right_injective₀ (by norm_num : (0 : ℝ) < (3 : ℕ)) (by norm_num)
      (hu.trans (zpow_zero _).symm)
    omega
  simp [recHom, valHom, hv]

lemma toZMod_lt_one {z : ℤ_[3]} (h : PadicInt.toZMod z = 0) : ‖(z : ℚ_[3])‖₊ < 1 := by
  rw [← NNReal.coe_lt_one, coe_nnnorm, PadicInt.padic_norm_e_of_padicInt]
  exact padicInt_three_mem_max h

lemma card_quot_three : Nat.card (ℤ_[3] ⧸ Ideal.span {(3 : ℤ_[3])}) = 3 := by
  simpa using card_quot_padicInt (p := 3)

/-- `v(ȳ - y³) < 1` for `v(y) ≤ 1`: conjugation is the Frobenius of `ℚ₃(i)`. -/
lemma frobenius_estimate (y : Q3i) (hy : Valued.v y ≤ 1) : Valued.v (star y - y ^ 3) < 1 := by
  rw [v_def, max_le_iff] at hy
  have ha : ‖y.re‖ ≤ 1 := by simpa [← NNReal.coe_le_one] using hy.1
  have hb : ‖y.im‖ ≤ 1 := by simpa [← NNReal.coe_le_one] using hy.2
  set α : ℤ_[3] := ⟨y.re, ha⟩
  set β : ℤ_[3] := ⟨y.im, hb⟩
  have hre : (star y - y ^ 3).re = ((α - α ^ 3 + 3 * α * β ^ 2 : ℤ_[3]) : ℚ_[3]) := by
    rw [PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_pow,
      PadicInt.coe_pow, show ((3 : ℤ_[3]) : ℚ_[3]) = 3 from rfl]
    simp [pow_succ, α, β]; ring
  have him : (star y - y ^ 3).im = ((-β + β ^ 3 - 3 * α ^ 2 * β : ℤ_[3]) : ℚ_[3]) := by
    rw [PadicInt.coe_sub, PadicInt.coe_add, PadicInt.coe_neg, PadicInt.coe_mul, PadicInt.coe_mul,
      PadicInt.coe_pow, PadicInt.coe_pow, show ((3 : ℤ_[3]) : ℚ_[3]) = 3 from rfl]
    simp [pow_succ, α, β]; ring
  rw [v_def, max_lt_iff, hre, him]
  constructor <;> refine toZMod_lt_one ?_ <;> simp only [map_add, map_sub, map_mul, map_pow,
    map_neg, map_ofNat] <;> generalize PadicInt.toZMod α = x <;> generalize PadicInt.toZMod β = w
    <;> revert x w <;> decide

lemma eq_zero_of_torsion (z : fieldE) (x : (multiplicative (p := 3)).law.toFormalGroup.Points Q3i)
    (hx : x ∈ (multiplicative (p := 3)).piTorsion Q3i (3 : ℤ_[3]))
    (hz : (z : Q3i) = x.val) : z = 0 ∧ x.val = 0 := by
  have h0 := val_eq_zero_of_mem_piTorsion x hx
  exact ⟨Subtype.ext (hz.trans h0), Subtype.ext h0⟩

/-- The model `s_e : ℚ₃^× → Gal(L_π · K_nr/ℚ₃)` for the Lubin–Tate formal `ℤ₃`-module `𝔾̂_m`
(`ϖ = 3`, `e(X) = (1 + X)^3 - 1`), computed inside `L = ℚ₃(i)`, the unramified quadratic
extension with `v(a + b i) = max(|a|₃, |b|₃)`, and `K_nr = ℚ₃(i)`. There `Λ_e ∩ L = {0}`, so
`L_π · K_nr = ℚ₃(i)` and `s_e(x) = Frob^{v₃(x)}`: `s_e(3)` is `a + b i ↦ a - b i ≡ (a + b i)^3`
modulo `3`, `s_e(u) = 1` for `u ∈ ℤ₃^×` (Hazewinkel (32.2.2), (31.3.2)). -/
def sE :
    (multiplicative (p := 3)).LubinTateReciprocity Q3i ℚ_[3] (3 : ℤ_[3]) ⊤
      algebraMap_three_ne_zero where
  toMonoidHom := recHom
  frobenius z _ hv := by
    rw [recHom_three, coe_frob, card_quot_three]
    exact frobenius_estimate _ hv
  uniformizer_torsion z x hx hz := by
    obtain ⟨rfl, h⟩ := eq_zero_of_torsion z x hx hz
    simp [h]
  unit_unramified u z _ := by
    rw [recHom_unit, AlgEquiv.one_apply]
  unit_torsion u z x hx hz := by
    obtain ⟨rfl, h⟩ := eq_zero_of_torsion z x hx hz
    rw [h, map_zero, evalSMul_zero]
    rfl

/-- `s_e(3)` is not the identity: it moves `i`. -/
theorem sE_three_ne_one :
    sE.toMonoidHom (Units.mk0 _ algebraMap_three_ne_zero) ≠ 1 := by
  intro h
  have h' := congrArg (fun g : Gal(fieldE/ℚ_[3]) ↦ ((g (equivE.symm ⟨0, 1⟩) : fieldE) : Q3i)) h
  have him := congrArg QuadraticAlgebra.im h'
  simp only [sE, recHom_three, coe_frob, AlgEquiv.one_apply] at him
  change -(1 : ℚ_[3]) = 1 at him
  norm_num at him

end HT.Witnesses.NumberTheory.LocalField.LubinTate
