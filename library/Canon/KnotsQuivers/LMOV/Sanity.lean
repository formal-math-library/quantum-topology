/-
Tests for LMOV functions and invariants.
-/
import Canon.KnotsQuivers.LMOV
import Canon.Lemmas.FurtherTheory.LMOVLimit
import Canon.Lemmas.FurtherTheory.LMOVSeries
import Canon.Lemmas.FoamCategories.KnotsQuivers.AdamsExponential
import Canon.Lemmas.KnotsQuivers.PlethysticSeries
import Canon.Lemmas.QuiverSeries.PlethysticExp
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tests for LMOV functions and invariants

* the series of the unknot has the single function `(a - a⁻¹) / (q - q⁻¹)`, with invariants `1` at
  `a` and `-1` at `a⁻¹`;
* the first three functions of any series are the source's, and the `r`-th one is a universal
  polynomial in the `P_{d₁}(a ^ d₂, q ^ d₂)` with `d₁ d₂ ≤ r`;
* a monomial `a ^ i q ^ j` at `r` gives the geometric series in `a ^ i q ^ j x ^ r`, and sums of
  families give products of series;
* as `q → 1`, `P(q x) / P(x)` tends to the product of the classical invariants, for the unknot the
  root of `(1 - a x) y ^ 2 = 1 - x / a`;
* the invariants are the exponents of the product form, up to any power of `x` and for any number
  of factors, and their sums over `j` the classical ones;
* the functions and the invariants are unique;
* a series with constant term other than `1` has no functions, and a fraction no invariants.
-/

noncomputable section

namespace KnotsQuivers.LMOVSanity

open Homfly MvPolynomial
open PowerSeries (coeff mk rescale)
open FurtherTheory.LMOVLimit (adams_var q_pow_ne_one)

/-- The variables are the images of those of the polynomial ring. -/
lemma aeval_eq (p : MvPolynomial (Fin 2) ℚ) :
    aeval ![(AQField.a : AQField), (AQField.q : AQField)] p =
      algebraMap (MvPolynomial (Fin 2) ℚ) AQField p := by
  have h : (aeval ![(AQField.a : AQField), (AQField.q : AQField)] :
      MvPolynomial (Fin 2) ℚ →ₐ[ℚ] AQField) =
      IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 2) ℚ) AQField :=
    MvPolynomial.algHom_ext fun i => by
      fin_cases i <;> simp [AQField.a, AQField.q, AQField.var]
  exact DFunLike.congr_fun h p

/-- The operation `ψ_1` is the identity. -/
lemma adams_one : AQField.adams 1 = RingHom.id AQField := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) ℚ))
    (MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_)
  · exact DFunLike.congr_fun (Subsingleton.elim
      (((AQField.adams 1).comp (algebraMap (MvPolynomial (Fin 2) ℚ) AQField)).comp C)
      ((algebraMap (MvPolynomial (Fin 2) ℚ) AQField).comp C)) r
  · simpa [AQField.var] using adams_var one_ne_zero i

/-- The action of `ℚ` is multiplication. -/
lemma smul_eq (c : ℚ) (x : AQField) : c • x = algebraMap ℚ AQField c * x := by
  rw [← smul_one_mul c x]
  congr 1
  exact DFunLike.congr_fun (Subsingleton.elim (RingHom.smulOneHom : ℚ →+* AQField)
    (algebraMap ℚ AQField)) c

/-- The operation `ψ_s` raises `q` to the power `s`. -/
lemma adams_q (s : ℕ) (hs : s ≠ 0) :
    AQField.adams s (AQField.q : AQField) = (AQField.q : AQField) ^ s := adams_var hs 1

/-- The denominator is not zero. -/
lemma qdiff_ne_zero : (AQField.q : AQField)⁻¹ - AQField.q ≠ 0 := fun h0 =>
  q_pow_ne_one two_ne_zero
    (by linear_combination (-(AQField.q : AQField)) * h0 + mul_inv_cancel₀ AQField.q.ne_zero)

/-- The functions times `q⁻¹ - q` factorise the series with the denominators `q ^ (-s) - q ^ s`. -/
theorem family_iff (P : PowerSeries AQField) (f : ℕ → AQField) : IsLMOVFamily P f ↔
    f 0 = 0 ∧ P = plethysticExp AQField.adams (AQField.q : AQField) adams_q
      fun d => ((AQField.q : AQField)⁻¹ - AQField.q) * f (d ()) := by
  have h := adamsExp_div algebraicIndependent_var closure_range_var AQField.adams adams_var_pow
    (AQField.q : AQField) adams_q
    (σ := Unit) fun d => ((AQField.q : AQField)⁻¹ - AQField.q) * f (d ())
  rw [IsLMOVFamily, ← h]
  simp only [mul_div_cancel_left₀ _ qdiff_ne_zero]
  rfl

/-- The series of the unknot, `∑ q ^ n ∏_{k < n} (a⁻¹ - a q ^ (2 k)) x ^ n / (q²; q²)_n`. -/
def unknotSeries : PowerSeries AQField :=
  mk fun n => (AQField.q : AQField) ^ n *
    (∏ k ∈ Finset.range n,
      ((AQField.a : AQField)⁻¹ - (AQField.a : AQField) * ((AQField.q : AQField) ^ 2) ^ k)) /
      ∏ i ∈ Finset.Icc 1 n, (1 - ((AQField.q : AQField) ^ 2) ^ i)

/-- The LMOV functions of the unknot. -/
def unknotFunctions (r : ℕ) : AQField :=
  if r = 1 then ((AQField.a : AQField) - (AQField.a : AQField)⁻¹) /
    ((AQField.q : AQField) - (AQField.q : AQField)⁻¹) else 0

/-- The unknot has the single LMOV function `(a - a⁻¹) / (q - q⁻¹)`. -/
theorem unknot : IsLMOVFamily unknotSeries unknotFunctions := by
  rw [family_iff]
  set a : AQField := (AQField.a : AQField) with ha
  set q : AQField := (AQField.q : AQField) with hqdef
  have hq : ∀ n, n ≠ 0 → q ^ n ≠ 1 := fun n hn => q_pow_ne_one hn
  have hq0 : q ≠ 0 := AQField.q.ne_zero
  have hψ : ∀ n, n ≠ 0 → AQField.adams n a = a ^ n := fun n hn => adams_var hn 0
  have hψ' : ∀ n, n ≠ 0 → AQField.adams n a⁻¹ = a⁻¹ ^ n := fun n hn => by
    rw [map_inv₀, hψ n hn, inv_pow]
  refine ⟨by simp [unknotFunctions], ?_⟩
  have hfam : (fun d : Unit →₀ ℕ => (q⁻¹ - q) * unknotFunctions (d ())) =
      degreeOneFamily a⁻¹ + degreeOneFamily (-a) := by
    funext d
    simp only [unknotFunctions, degreeOneFamily, Pi.add_apply, ← ha, ← hqdef]
    by_cases h1 : d () = 1
    · simp only [h1, if_true]
      rw [← neg_sub q⁻¹ q, div_neg, mul_neg, mul_div_cancel₀ _ qdiff_ne_zero]
      ring
    · simp [h1]
  rw [hfam, plethysticExp_add]
  set F : PowerSeries AQField :=
    (plethysticExp AQField.adams q adams_q (degreeOneFamily a⁻¹) : PowerSeries AQField) *
      plethysticExp AQField.adams q adams_q (degreeOneFamily (-a)) with hF
  have hrec : rescale (q ^ 2) F * (1 - PowerSeries.C (a * q) * PowerSeries.X) =
      F * (1 - PowerSeries.C (a⁻¹ * q) * PowerSeries.X) := by
    rw [hF, map_mul, mul_assoc, (rescale_plethysticExp_degreeOne adams_q hψ hq hq0).2,
      (rescale_plethysticExp_degreeOne adams_q hψ' hq hq0).1]
    ring
  ext n
  induction n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hF, map_mul]
    rw [show PowerSeries.constantCoeff
        (plethysticExp AQField.adams q adams_q (degreeOneFamily a⁻¹) :
        PowerSeries AQField) = 1 from constantCoeff_exp_subst (constantCoeff_plethysticSum ..),
      show PowerSeries.constantCoeff (plethysticExp AQField.adams q adams_q (degreeOneFamily (-a)) :
        PowerSeries AQField) = 1 from constantCoeff_exp_subst (constantCoeff_plethysticSum ..)]
    simp [unknotSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n ih =>
    have h := congrArg (PowerSeries.coeff (n + 1)) hrec
    rw [mul_sub, mul_sub, mul_one, mul_one, map_sub, map_sub, ← mul_assoc, ← mul_assoc,
      mul_comm _ PowerSeries.X, mul_comm _ PowerSeries.X, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_C,
      PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, ← ih] at h
    have hd : 1 - (q ^ 2) ^ (n + 1) ≠ 0 := sub_ne_zero.2 fun h' => by
      rw [← pow_mul] at h'
      exact hq _ (by omega) h'.symm
    have hP : ∏ i ∈ Finset.Icc 1 n, (1 - (q ^ 2) ^ i) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2 fun h' => by
        rw [← pow_mul] at h'
        exact hq _ (by simp only [Finset.mem_Icc] at hi; omega) h'.symm
    simp only [unknotSeries, PowerSeries.coeff_mk, ← hqdef, ← ha] at h ⊢
    rw [Finset.prod_range_succ, Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1),
      pow_succ q n, div_eq_iff (mul_ne_zero hP hd)]
    generalize ∏ i ∈ Finset.Icc 1 n, (1 - (q ^ 2) ^ i) = P at h hP ⊢
    generalize ∏ k ∈ Finset.range n, (a⁻¹ - a * (q ^ 2) ^ k) = Q at h ⊢
    generalize a⁻¹ = b at h ⊢
    generalize PowerSeries.coeff (n + 1) F = c at h ⊢
    field_simp at h
    linear_combination h

/-- The functions of a series are unique. -/
theorem unique {P : PowerSeries AQField} {f g : ℕ → AQField} (hf : IsLMOVFamily P f)
    (hg : IsLMOVFamily P g) : f = g := by
  set q : AQField := (AQField.q : AQField) with hqdef
  have hF := ((family_iff P f).1 hf).2
  have hG := ((family_iff P g).1 hg).2
  set S : PowerSeries AQField :=
    plethysticSum AQField.adams q fun d => (q⁻¹ - q) * f (d ()) with hS
  set T : PowerSeries AQField :=
    plethysticSum AQField.adams q fun d => (q⁻¹ - q) * g (d ()) with hT
  have hS0 : PowerSeries.constantCoeff S = 0 := constantCoeff_plethysticSum ..
  have hT0 : PowerSeries.constantCoeff T = 0 := constantCoeff_plethysticSum ..
  have he : (PowerSeries.exp AQField).subst S = (PowerSeries.exp AQField).subst T :=
    hF.symm.trans hG
  have hne : (PowerSeries.exp AQField).subst S ≠ 0 := fun h0 => one_ne_zero
    ((constantCoeff_exp_subst hS0).symm.trans (by rw [h0, map_zero]))
  have hST : S = T := by
    refine PowerSeries.derivative.ext ?_ (hS0.trans hT0.symm)
    refine mul_left_cancel₀ hne ?_
    rw [← derivative_exp_subst hS0, he, derivative_exp_subst hT0]
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · rw [hf.1, hg.1]
    have h := congrArg (PowerSeries.coeff n) hST
    rw [hS, hT, coeff_plethysticSum, coeff_plethysticSum,
      ← Finset.add_sum_erase _ _ (show 1 ∈ (Finset.Icc 1 n).filter (· ∣ n) by
        simp [Nat.one_le_iff_ne_zero, hn]),
      ← Finset.add_sum_erase _ _ (show 1 ∈ (Finset.Icc 1 n).filter (· ∣ n) by
        simp [Nat.one_le_iff_ne_zero, hn]),
      Finset.sum_congr rfl fun s hs => by
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hs
        rw [show f ((Finsupp.single () (n / s) : Unit →₀ ℕ) ()) =
          g ((Finsupp.single () (n / s) : Unit →₀ ℕ) ()) by
            simpa using ih (n / s) (Nat.div_lt_self (by omega) (by omega))]] at h
    have hd : q⁻¹ - q ≠ 0 := fun h0 => q_pow_ne_one two_ne_zero (by
      rw [sub_eq_zero] at h0
      rw [pow_two, ← hqdef]
      nth_rw 1 [← h0]
      exact inv_mul_cancel₀ AQField.q.ne_zero)
    have h1 := add_right_cancel h
    simpa [adams_one, hd] using h1

/-- The first three functions are the polynomials in the coefficients of the series that the
source gives: `P_1`, `P_2 - P_1² / 2 - P_1(a², q²) / 2` and
`P_3 - P_1 P_2 + P_1³ / 3 - P_1(a³, q³) / 3`. -/
theorem first_three_functions {P : PowerSeries AQField} {f : ℕ → AQField}
    (h : IsLMOVFamily P f) :
    f 1 = coeff 1 P ∧
      f 2 = coeff 2 P - coeff 1 P ^ 2 / 2 - AQField.adams 2 (coeff 1 P) / 2 ∧
      f 3 = coeff 3 P - coeff 1 P * coeff 2 P + coeff 1 P ^ 3 / 3 -
        AQField.adams 3 (coeff 1 P) / 3 := by
  obtain ⟨-, rfl⟩ := h
  rw [adamsExp_eq_subst _ _ _ AQField.adams adams_var_pow]
  set S : PowerSeries AQField := adamsSum AQField.adams (PowerSeries.mk f) with hS
  change f 1 = coeff 1 ((PowerSeries.exp AQField).subst S) ∧
    f 2 = coeff 2 ((PowerSeries.exp AQField).subst S) -
      coeff 1 ((PowerSeries.exp AQField).subst S) ^ 2 / 2 -
      AQField.adams 2 (coeff 1 ((PowerSeries.exp AQField).subst S)) / 2 ∧
    f 3 = coeff 3 ((PowerSeries.exp AQField).subst S) -
      coeff 1 ((PowerSeries.exp AQField).subst S) * coeff 2 ((PowerSeries.exp AQField).subst S) +
      coeff 1 ((PowerSeries.exp AQField).subst S) ^ 3 / 3 -
      AQField.adams 3 (coeff 1 ((PowerSeries.exp AQField).subst S)) / 3
  have hcoeff : ∀ n, coeff n S = ∑ s ∈ Finset.Icc 1 n with s ∣ n,
      (s : AQField)⁻¹ * AQField.adams s (f (n / s)) := fun n => by
    classical
    show adamsSum AQField.adams (PowerSeries.mk f) (Finsupp.single () n) = _
    rw [adamsSum, Finsupp.degree_single]
    refine Finset.sum_congr ?_ fun s _ => ?_
    · ext s; simp
    · rw [Finsupp.mapRange_single]
      simp [MvPowerSeries.coeff_apply, PowerSeries.mk]
  have hS0 : PowerSeries.constantCoeff S = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hcoeff]; simp
  have hd := derivative_exp_subst hS0
  set E : PowerSeries AQField := (PowerSeries.exp AQField).subst S with hE
  have hE0 : PowerSeries.constantCoeff E = 1 := constantCoeff_exp_subst hS0
  have e1 := congrArg (PowerSeries.coeff 0) hd
  have e2 := congrArg (PowerSeries.coeff 1) hd
  have e3 := congrArg (PowerSeries.coeff 2) hd
  simp [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, hE0] at e1 e2 e3
  have s1 : coeff 1 S = f 1 := by simp [hcoeff, Finset.filter_singleton, adams_one]
  have s2 : coeff 2 S = f 2 + AQField.adams 2 (f 1) / 2 := by
    rw [hcoeff, show (Finset.Icc 1 2).filter (· ∣ 2) = {1, 2} by decide,
      Finset.sum_pair (by decide)]
    simp [adams_one]
    ring
  have s3 : coeff 3 S = f 3 + AQField.adams 3 (f 1) / 3 := by
    rw [hcoeff, show (Finset.Icc 1 3).filter (· ∣ 3) = {1, 3} by decide,
      Finset.sum_pair (by decide)]
    simp [adams_one]
    ring
  rw [s1] at e1 e2 e3
  rw [s2] at e2 e3
  rw [s3] at e3
  rw [e1] at e2 e3 ⊢
  exact ⟨rfl, by linear_combination -(1 / 2 : AQField) * e2,
    by linear_combination -(1 / 3 : AQField) * e3 + (f 1 / 3) * e2⟩

/-- A series with constant term one has functions. -/
theorem exists_family {P : PowerSeries AQField} (hP : PowerSeries.constantCoeff P = 1) :
    ∃ f, IsLMOVFamily P f := by
  obtain ⟨g, ⟨hg0, hg⟩, -⟩ := QuiverSeries.existsUnique_plethysticExp (ψ := AQField.adams)
    (q := (AQField.q : AQField)) adams_q (fun x => by rw [adams_one]; rfl) qdiff_ne_zero
    (P := (P : MvPowerSeries Unit AQField)) hP
  refine ⟨fun r => g (Finsupp.single () r) / ((AQField.q : AQField)⁻¹ - AQField.q),
    (family_iff P _).2 ⟨by simp [hg0], hg.trans ?_⟩⟩
  congr 1
  funext d
  rw [mul_div_cancel₀ _ qdiff_ne_zero, ← Finsupp.unique_single d]

/-- The product form: the single function `a ^ i q ^ j / (q - q⁻¹)` in degree `r` is that of
`∏_{k < M} (1 - a ^ i q ^ (j + 2 k + 1) x ^ r)` times the series with `j + 2 M` in place of `j`. -/
theorem product_form {r : ℕ} (hr : r ≠ 0) (i j : ℤ) (M : ℕ) {P Q : PowerSeries AQField}
    (hP : IsLMOVFamily P (Pi.single r
      (((AQField.a ^ i * AQField.q ^ j : AQFieldˣ) : AQField) /
        ((AQField.q : AQField) - (AQField.q : AQField)⁻¹))))
    (hQ : IsLMOVFamily Q (Pi.single r
      (((AQField.a ^ i * AQField.q ^ j : AQFieldˣ) : AQField) * (AQField.q : AQField) ^ (2 * M) /
        ((AQField.q : AQField) - (AQField.q : AQField)⁻¹)))) :
    P = Q * ∏ k ∈ Finset.range M, (1 - MvPowerSeries.monomial (Finsupp.single () r)
      (((AQField.a ^ i * AQField.q ^ j : AQFieldˣ) : AQField) *
        (AQField.q : AQField) ^ (2 * k + 1))) := by
  set c : AQField := ((AQField.a ^ i * AQField.q ^ j : AQFieldˣ) : AQField) with hcdef
  set q : AQField := (AQField.q : AQField) with hqdef
  have hne : q ^ 2 ≠ 1 := q_pow_ne_one two_ne_zero
  have hc : ∀ s, s ≠ 0 → AQField.adams s c = c ^ s := fun s hs => by
    rw [hcdef, Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
      map_zpow₀, map_zpow₀, show AQField.adams s (AQField.a : AQField) = _ from adams_var hs 0,
      adams_q s hs, mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
      ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm i, mul_comm j]
    rfl
  have hd : (Finsupp.single () r : Unit →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.2 hr
  have key := adamsExp_monomial_div_mul_prod algebraicIndependent_var closure_range_var
    AQField.adams adams_var_pow
    (adams_q) hc hne AQField.q.ne_zero hd M
  have hfam : ∀ x : AQField,
      (PowerSeries.mk (Pi.single r (x / (q - q⁻¹))) : MvPowerSeries Unit AQField) =
        -MvPowerSeries.monomial (Finsupp.single () r) (x / (q⁻¹ - q)) := fun x => by
    rw [← map_neg, ← div_neg, neg_sub]
    refine MvPowerSeries.ext fun e => ?_
    rw [Finsupp.unique_single e, MvPowerSeries.coeff_monomial]
    change Pi.single r _ ((Finsupp.single () (e default)) ()) = _
    simp [Pi.single_apply]
  have hneg : ∀ f : MvPowerSeries Unit AQField,
      adamsExp (fun i => (AQField.var i : AQField)) algebraicIndependent_var closure_range_var
          (-f) *
        adamsExp (fun i => (AQField.var i : AQField)) algebraicIndependent_var closure_range_var f =
        1 := fun f => by
    rw [← adamsExp_add algebraicIndependent_var closure_range_var AQField.adams adams_var_pow,
      neg_add_cancel,
      adamsExp_zero algebraicIndependent_var closure_range_var AQField.adams adams_var_pow]
  have hA := hneg (MvPowerSeries.monomial (Finsupp.single () r) (c / (q⁻¹ - q)))
  have hB := hneg (MvPowerSeries.monomial (Finsupp.single () r) (c * q ^ (2 * M) / (q⁻¹ - q)))
  rw [← key] at hB
  rw [hP.2, hQ.2, hfam, hfam]
  generalize adamsExp (fun i => (AQField.var i : AQField)) algebraicIndependent_var
    closure_range_var (-MvPowerSeries.monomial (Finsupp.single () r) (c / (q⁻¹ - q))) = A' at hA ⊢
  generalize adamsExp (fun i => (AQField.var i : AQField)) algebraicIndependent_var
    closure_range_var (-MvPowerSeries.monomial (Finsupp.single () r)
      (c * q ^ (2 * M) / (q⁻¹ - q))) = B' at hB ⊢
  generalize ∏ k ∈ Finset.range M,
    (1 - MvPowerSeries.monomial (Finsupp.single () r) (c * q ^ (2 * k + 1))) = Z at hB ⊢
  linear_combination (-A') * hB + (B' * Z) * hA

/-- The operation `ψ_s` after `ψ_t` is `ψ_{s t}`. -/
lemma adams_comp {s t : ℕ} (hs : s ≠ 0) (ht : t ≠ 0) (x : AQField) :
    AQField.adams s (AQField.adams t x) = AQField.adams (s * t) x := by
  have h : (AQField.adams s).comp (AQField.adams t) = AQField.adams (s * t) :=
    RingHom.eq_of_eqOn_of_field_closure_eq_top closure_range_var fun _ hy => by
      obtain ⟨i, rfl⟩ := hy
      rw [RingHom.comp_apply, adams_var ht i, map_pow, adams_var hs i,
        adams_var (mul_ne_zero hs ht) i, ← pow_mul]
  exact DFunLike.congr_fun h x

/-- The function `f_r` is one polynomial with rational coefficients, for every series, in the
`P_{d₁}(a ^ d₂, q ^ d₂)` with `d₁ d₂ ≤ r`. -/
theorem universal_polynomial {r : ℕ} (hr : r ≠ 0) :
    ∃ Q : MvPolynomial (ℕ × ℕ) ℚ,
      (↑Q.vars ⊆ {d : ℕ × ℕ | 1 ≤ d.1 ∧ 1 ≤ d.2 ∧ d.1 * d.2 ≤ r}) ∧
      ∀ (P : PowerSeries AQField) (f : ℕ → AQField), IsLMOVFamily P f →
        f r = aeval (fun d : ℕ × ℕ => AQField.adams d.2 (coeff d.1 P)) Q := by
  obtain ⟨Q, hQ, hQ'⟩ := FurtherTheory.LMOVSeries.exists_universal_polynomial AQField.adams
    adams_one (fun _ _ hs ht x => adams_comp hs ht x) hr
  refine ⟨Q, mem_supported.1 hQ, fun P f h => ?_⟩
  simpa using hQ' P (PowerSeries.mk f)
    (h.2.trans (adamsExp_eq_subst _ _ _ AQField.adams adams_var_pow _))

/-- A single function `a ^ i q ^ j` at `r` gives the geometric series in `a ^ i q ^ j x ^ r`: the
powers of both variables follow that of `x`. -/
theorem geometric {r : ℕ} (hr : r ≠ 0) (i j : ℤ) {P : PowerSeries AQField}
    (h : IsLMOVFamily P (Pi.single r ((AQField.a ^ i * AQField.q ^ j : AQFieldˣ) : AQField))) :
    P * (1 - PowerSeries.monomial r ((AQField.a ^ i * AQField.q ^ j : AQFieldˣ) : AQField)) =
      1 := by
  set c : AQField := ((AQField.a ^ i * AQField.q ^ j : AQFieldˣ) : AQField) with hcdef
  have hc : ∀ s, s ≠ 0 → AQField.adams s c = c ^ s := fun s hs => by
    rw [hcdef, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_mul,
      map_zpow₀, map_zpow₀, show AQField.adams s (AQField.a : AQField) = _ from adams_var hs 0,
      adams_q s hs, mul_pow]
    simp only [← zpow_natCast, ← zpow_mul, mul_comm _ (s : ℤ)]
    rfl
  have hfam : (PowerSeries.mk (Pi.single r c) : PowerSeries AQField) =
      PowerSeries.monomial r c := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_monomial, Pi.single_apply]
  rw [h.2, hfam]
  exact adamsExp_monomial_mul algebraicIndependent_var closure_range_var AQField.adams
    adams_var_pow hc (Finsupp.single_ne_zero.2 hr)

/-- The series of a sum of families is the product of the series. -/
theorem family_mul {P Q : PowerSeries AQField} {f g : ℕ → AQField} (hf : IsLMOVFamily P f)
    (hg : IsLMOVFamily Q g) : IsLMOVFamily (P * Q) (f + g) := by
  refine ⟨by simp [hf.1, hg.1], ?_⟩
  rw [hf.2, hg.2, show PowerSeries.mk (f + g) = PowerSeries.mk f + PowerSeries.mk g by ext; simp]
  exact (adamsExp_add algebraicIndependent_var closure_range_var AQField.adams adams_var_pow
    _ _).symm

open FurtherTheory.LMOVLimit in
/-- The classical limit: the coefficient at `x ^ n` of `P(q x) / P(x)` is a fraction `p / d` with
`d (a, 1) ≠ 0`, and its value at `q = 1` is the coefficient of
`∏_{r,i} (1 - a ^ i x ^ r) ^ (-r b_{r,i} / 2)`, `b_{r,i} = ∑_j N_{r,i,j}`, whatever the fraction.
The factors with `r > n` do not enter it. -/
theorem classical_limit {P : PowerSeries AQField} {f : ℕ → AQField} (h : IsLMOVFamily P f)
    {N : ℕ → ℤ × ℤ →₀ ℚ} (hN : ∀ r, 1 ≤ r → IsLMOVInvariants (f r) (N r)) (n : ℕ)
    (y : RatFunc ℚ) :
    (∃ p d : MvPolynomial (Fin 2) ℚ, aeval ![RatFunc.X, (1 : RatFunc ℚ)] d ≠ 0 ∧
      coeff n (rescale (AQField.q : AQField) P * P⁻¹) *
          algebraMap (MvPolynomial (Fin 2) ℚ) AQField d =
        algebraMap (MvPolynomial (Fin 2) ℚ) AQField p ∧
      y * aeval ![RatFunc.X, (1 : RatFunc ℚ)] d = aeval ![RatFunc.X, (1 : RatFunc ℚ)] p) ↔
      y = coeff n (∏ r ∈ Finset.Icc 1 n, ∏ i ∈ (N r).support.image Prod.fst,
        (PowerSeries.binomialSeries (RatFunc ℚ)
            (-((r : ℚ) * ∑ ij ∈ (N r).support with ij.1 = i, N r ij) / 2)).subst
          (-PowerSeries.monomial r (RatFunc.X ^ i : RatFunc ℚ))) := by
  have hP : P = (PowerSeries.exp AQField).subst
      (adamsSum AQField.adams (PowerSeries.mk f) : PowerSeries AQField) :=
    h.2.trans (adamsExp_eq_subst _ _ _ AQField.adams adams_var_pow _)
  have hlim := hasLimitAtOne_ratio f N hN n
  rw [← hP] at hlim
  exact ⟨fun hy => HasLimitAtOne.unique hy hlim, fun e => e ▸ hlim⟩

/-- A series with constant term other than one has no functions. -/
theorem none {P : PowerSeries AQField} (hP : PowerSeries.constantCoeff P ≠ 1) (f : ℕ → AQField) :
    ¬ IsLMOVFamily P f := fun h => by
  have := congrArg PowerSeries.constantCoeff ((family_iff P f).1 h).2
  rw [show PowerSeries.constantCoeff (plethysticExp AQField.adams (AQField.q : AQField)
    adams_q (fun d => ((AQField.q : AQField)⁻¹ - AQField.q) * f (d ())) : PowerSeries AQField) = 1
    from
      constantCoeff_exp_subst (constantCoeff_plethysticSum ..)] at this
  exact hP this

/-- A value in degree zero is not allowed. -/
theorem not_at_zero : ¬ IsLMOVFamily 1 (fun r => if r = 0 then 1 else 0) := fun h => by
  simpa using h.1

/-- The invariants are the coefficients of `(q - q⁻¹) f`. -/
theorem invariants_iff (f : AQField) (N : ℤ × ℤ →₀ ℚ) : IsLMOVInvariants f N ↔
    ((AQField.q : AQField) - (AQField.q : AQField)⁻¹) * f =
      N.sum fun ij c => c • ((AQField.a ^ ij.1 * AQField.q ^ ij.2 : AQFieldˣ) : AQField) := by
  have hd : (AQField.q : AQField) - (AQField.q : AQField)⁻¹ ≠ 0 := by
    rw [← neg_sub]; exact neg_ne_zero.2 qdiff_ne_zero
  rw [IsLMOVInvariants, eq_div_iff hd, mul_comm]

/-- The invariants of the unknot: `1` at `a` and `-1` at `a⁻¹`. -/
theorem unknot_invariants : IsLMOVInvariants (unknotFunctions 1)
    (Finsupp.single (1, 0) 1 - Finsupp.single (-1, 0) 1) := by
  rw [IsLMOVInvariants, Finsupp.sum_sub_index (fun _ _ _ => by
    rw [smul_eq, smul_eq, smul_eq, map_sub, sub_mul])]
  simp [unknotFunctions, smul_eq]

/-- The invariants are the exponents of the source's product form: if `g` has the one invariant
`1` at `(i, j)` and `g'` the one at `(i, j + 2 M)`, the series with the single function `g` in
degree `r` is that of `g'` times `∏_{k < M} (1 - x ^ r a ^ i q ^ (j + 2 k + 1))`. -/
theorem invariants_product_form {r : ℕ} (hr : r ≠ 0) (i j : ℤ) (M : ℕ) {g g' : AQField}
    (hg : IsLMOVInvariants g (Finsupp.single (i, j) 1))
    (hg' : IsLMOVInvariants g' (Finsupp.single (i, j + 2 * M) 1)) {P Q : PowerSeries AQField}
    (hP : IsLMOVFamily P (Pi.single r g)) (hQ : IsLMOVFamily Q (Pi.single r g')) :
    P = Q * ∏ k ∈ Finset.range M, (1 - MvPowerSeries.monomial (Finsupp.single () r)
      (((AQField.a ^ i * AQField.q ^ j : AQFieldˣ) : AQField) *
        (AQField.q : AQField) ^ (2 * k + 1))) := by
  refine product_form hr i j M ?_ ?_
  · rw [IsLMOVInvariants, Finsupp.sum_single_index (by simp [smul_eq]), one_smul] at hg
    rwa [← hg]
  · rw [IsLMOVInvariants, Finsupp.sum_single_index (by simp [smul_eq]), one_smul] at hg'
    convert hQ using 2
    rw [hg', zpow_add, ← zpow_natCast (AQField.q : AQField)]
    push_cast
    ring

open FurtherTheory.LMOVLimit in
/-- The series of the functions of the unknot has a limit `y` of `P(q x) / P(x)`, coefficient by
coefficient, and `y` satisfies the algebraic equation `(1 - a x) y ^ 2 = 1 - x / a`. -/
theorem unknot_classical_limit {P : PowerSeries AQField} (h : IsLMOVFamily P unknotFunctions) :
    ∃ Y : PowerSeries (RatFunc ℚ),
      (∀ n, ∃ p d : MvPolynomial (Fin 2) ℚ, aeval ![RatFunc.X, (1 : RatFunc ℚ)] d ≠ 0 ∧
        coeff n (rescale (AQField.q : AQField) P * P⁻¹) *
            algebraMap (MvPolynomial (Fin 2) ℚ) AQField d =
          algebraMap (MvPolynomial (Fin 2) ℚ) AQField p ∧
        coeff n Y * aeval ![RatFunc.X, (1 : RatFunc ℚ)] d =
          aeval ![RatFunc.X, (1 : RatFunc ℚ)] p) ∧
      (1 - PowerSeries.monomial 1 (RatFunc.X : RatFunc ℚ)) * Y ^ 2 =
        1 - PowerSeries.monomial 1 (RatFunc.X : RatFunc ℚ)⁻¹ := by
  set N : ℕ → ℤ × ℤ →₀ ℚ := fun r =>
    if r = 1 then Finsupp.single (1, 0) 1 - Finsupp.single (-1, 0) 1 else 0 with hNdef
  have hN : ∀ r, 1 ≤ r → IsLMOVInvariants (unknotFunctions r) (N r) := fun r _ => by
    rcases eq_or_ne r 1 with rfl | h1
    · simpa [hNdef] using unknot_invariants
    · simp [hNdef, unknotFunctions, h1, IsLMOVInvariants]
  obtain ⟨B, hB⟩ : ∃ B : ℚ → PowerSeries (RatFunc ℚ), ∀ c,
      B c = PowerSeries.map (algebraMap ℚ (RatFunc ℚ)) (PowerSeries.binomialSeries ℚ c) :=
    ⟨_, fun _ => rfl⟩
  have hB' : ∀ c, PowerSeries.binomialSeries (RatFunc ℚ) c = B c := fun c => by
    ext k
    rw [binomialSeries_ratFunc, hB]
    simp
  have hBadd : ∀ c d, B (c + d) = B c * B d := fun c d => by
    rw [hB, hB, hB, PowerSeries.binomialSeries_add, map_mul]
  have hB0 : B 0 = 1 := by rw [hB, PowerSeries.binomialSeries_zero, map_one]
  have hB1 : B 1 = 1 + PowerSeries.X := by
    rw [hB, show (1 : ℚ) = ((1 : ℕ) : ℚ) from Nat.cast_one.symm, PowerSeries.binomialSeries_nat]
    simp
  have hsub : ∀ u : RatFunc ℚ, PowerSeries.HasSubst (-PowerSeries.monomial 1 u) := fun u =>
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_neg, PowerSeries.coeff_monomial,
        if_neg zero_ne_one, neg_zero])
  refine ⟨(B (-1 / 2)).subst (-PowerSeries.monomial 1 (RatFunc.X : RatFunc ℚ)) *
    (B (1 / 2)).subst (-PowerSeries.monomial 1 (RatFunc.X : RatFunc ℚ)⁻¹), fun n => ?_, ?_⟩
  · refine (classical_limit h hN n _).2 ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hc : ∀ c (u : RatFunc ℚ),
          PowerSeries.constantCoeff ((B c).subst (-PowerSeries.monomial 1 u)) = 1 := fun c u => by
        have e : B c = PowerSeries.binomialSeries (RatFunc ℚ) c := (hB' c).symm
        rw [e, show PowerSeries.binomialSeries (RatFunc ℚ) c = _ from binomialSeries_ratFunc c,
          show (PowerSeries.mk fun k => ((Ring.choose c k : ℚ) : RatFunc ℚ)) =
            @PowerSeries.binomialSeries ℚ _ _ (RatFunc ℚ) _ Algebra.toSMul c by
            ext k; simp [Algebra.smul_def],
          binomialSeries_subst_monomial c one_ne_zero,
          KnotsQuivers.constantCoeff_exp_subst (constantCoeff_powOneSubLog _ _ _)]
      rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty]
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_one, hc, mul_one]
    congr 1
    rw [Finset.prod_eq_single_of_mem 1 (Finset.mem_Icc.2 ⟨le_rfl, hn⟩) fun r _ hr => by
      simp [hNdef, hr]]
    have hsupp : (N 1).support = {((1 : ℤ), (0 : ℤ)), (-1, 0)} := by
      ext ij
      simp only [hNdef, if_pos, Finsupp.mem_support_iff, Finsupp.sub_apply, Finset.mem_insert,
        Finset.mem_singleton, Finsupp.single_apply]
      rcases eq_or_ne ((1 : ℤ), (0 : ℤ)) ij with rfl | h1
      · simp
      · rcases eq_or_ne ((-1 : ℤ), (0 : ℤ)) ij with rfl | h2
        · simp
        · simp [h1, h2, h1.symm, h2.symm]
    rw [hsupp, Finset.image_insert, Finset.image_singleton, Finset.prod_pair (by decide),
      Finset.filter_insert, Finset.filter_singleton, Finset.filter_insert, Finset.filter_singleton]
    simp [hNdef, hB', zpow_neg]
  · have e1 : B (-1 / 2) ^ 2 * B 1 = 1 := by
      rw [pow_two, ← hBadd, ← hBadd]
      norm_num [hB0]
    have e2 : B (1 / 2) ^ 2 = B 1 := by
      rw [pow_two, ← hBadd]
      norm_num
    rw [mul_pow, ← PowerSeries.coe_substAlgHom (hsub _), ← PowerSeries.coe_substAlgHom (hsub _),
      ← map_pow, ← map_pow, e2, ← mul_assoc]
    have h1 : ∀ u : RatFunc ℚ,
        PowerSeries.substAlgHom (hsub u) (B 1) = 1 - PowerSeries.monomial 1 u := fun u => by
      rw [hB1, map_add, map_one, PowerSeries.substAlgHom_X, sub_eq_add_neg]
    rw [← h1, ← map_mul, mul_comm (B 1), e1, map_one, one_mul, h1]

/-- The product form with any integral invariants: up to `x ^ n`, the series of the functions
`f r` is that of `q ^ (2 M) f r` times the product of the
`(1 - x ^ r a ^ i q ^ (j + 2 k + 1)) ^ N r (i, j)` over `k < M`. -/
theorem product_form_exponents {P Q : PowerSeries AQField} {f : ℕ → AQField} (M : ℕ)
    (hP : IsLMOVFamily P f)
    (hQ : IsLMOVFamily Q fun r => (AQField.q : AQField) ^ (2 * M) * f r)
    {N : ℕ → ℤ × ℤ →₀ ℤ}
    (hN : ∀ r, 1 ≤ r → IsLMOVInvariants (f r) ((N r).mapRange Int.cast Int.cast_zero)) (n : ℕ) :
    coeff n (P * ∏ x ∈ (Finset.Icc 1 n).sigma fun r => (N r).support, (∏ k ∈ Finset.range M,
        (1 - PowerSeries.monomial x.1
          (((AQField.a ^ x.2.1 * AQField.q ^ x.2.2 : AQFieldˣ) : AQField) *
          (AQField.q : AQField) ^ (2 * k + 1)))) ^ (-N x.1 x.2).toNat) =
      coeff n (Q * ∏ x ∈ (Finset.Icc 1 n).sigma fun r => (N r).support, (∏ k ∈ Finset.range M,
        (1 - PowerSeries.monomial x.1
          (((AQField.a ^ x.2.1 * AQField.q ^ x.2.2 : AQFieldˣ) : AQField) *
          (AQField.q : AQField) ^ (2 * k + 1)))) ^ (N x.1 x.2).toNat) := by
  classical
  set q : AQField := (AQField.q : AQField) with hqdef
  set I := (Finset.Icc 1 n).sigma fun r => (N r).support
  let E : PowerSeries AQField → PowerSeries AQField := fun g =>
    adamsExp (fun i => (AQField.var i : AQField)) algebraicIndependent_var closure_range_var g
  have hEadd : ∀ g h, E (g + h) = E g * E h :=
    adamsExp_add algebraicIndependent_var closure_range_var AQField.adams adams_var_pow
  have hE0 : E 0 = 1 :=
    adamsExp_zero algebraicIndependent_var closure_range_var AQField.adams adams_var_pow
  have hEsum : ∀ g : (Σ _ : ℕ, ℤ × ℤ) → PowerSeries AQField,
      E (∑ x ∈ I, g x) = ∏ x ∈ I, E (g x) := fun g =>
    adamsExp_sum algebraicIndependent_var closure_range_var AQField.adams adams_var_pow I g
  have hEne : ∀ g, E g ≠ 0 := fun g h0 => by
    have := hEadd g (-g)
    rw [h0, zero_mul, add_neg_cancel, hE0] at this
    exact one_ne_zero this
  have hEnsmul : ∀ (m : ℕ) g, E (m • g) = E g ^ m := fun m g => by
    induction m with
    | zero => rw [zero_smul, hE0, pow_zero]
    | succ m ih => rw [succ_nsmul, hEadd, ih, pow_succ]
  let G : AQField → (Σ _ : ℕ, ℤ × ℤ) → PowerSeries AQField := fun w x => PowerSeries.monomial x.1
    (((AQField.a ^ x.2.1 * AQField.q ^ x.2.2 : AQFieldˣ) : AQField) * w / (q - q⁻¹))
  let Z : (Σ _ : ℕ, ℤ × ℤ) → PowerSeries AQField := fun x => ∏ k ∈ Finset.range M,
    (1 - PowerSeries.monomial x.1
          (((AQField.a ^ x.2.1 * AQField.q ^ x.2.2 : AQFieldˣ) : AQField) *
      q ^ (2 * k + 1)))
  have hfun : ∀ (r : ℕ) (w : AQField),
      PowerSeries.mk (Pi.single r w) = PowerSeries.monomial r w := fun r w => by
    ext m
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_monomial, Pi.single_apply]
  have hbase : ∀ x ∈ I, E (G 1 x) = E (G (q ^ (2 * M)) x) * Z x := fun x hx => by
    have hr : x.1 ≠ 0 :=
      Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 (Finset.mem_sigma.1 hx).1).1
    have h := product_form hr x.2.1 x.2.2 M (P := E (G 1 x)) (Q := E (G (q ^ (2 * M)) x))
      ⟨by simp [Ne.symm hr], by rw [hfun]; simp only [E, G, mul_one, ← hqdef]⟩
      ⟨by simp [Ne.symm hr], by rw [hfun]⟩
    exact h
  have hint : ∀ x ∈ I, E (N x.1 x.2 • G 1 x) * Z x ^ (-N x.1 x.2).toNat =
      E (N x.1 x.2 • G (q ^ (2 * M)) x) * Z x ^ (N x.1 x.2).toNat := fun x hx => by
    have hz : ∀ g, E (N x.1 x.2 • g) * E g ^ (-N x.1 x.2).toNat = E g ^ (N x.1 x.2).toNat :=
      fun g => by
        rw [← hEnsmul, ← hEnsmul, ← hEadd, ← natCast_zsmul g (-N x.1 x.2).toNat,
          ← natCast_zsmul g (N x.1 x.2).toNat, ← add_zsmul]
        congr 2
        omega
    refine mul_right_cancel₀ (pow_ne_zero (-N x.1 x.2).toNat (hEne (G (q ^ (2 * M)) x))) ?_
    rw [mul_assoc, ← mul_pow, mul_comm (Z x), ← hbase x hx, hz, hbase x hx,
      mul_right_comm _ (Z x ^ _), hz, ← mul_pow]
  have hfam : ∀ (g : ℕ → AQField) (w : AQField), (∀ r, g r = w * f r) → ∀ m ≤ n, m ≠ 0 →
      g m = coeff m (∑ x ∈ I, N x.1 x.2 • G w x) := fun g w hg m hm hm0 => by
    rw [hg, hN m (Nat.one_le_iff_ne_zero.2 hm0), map_sum, Finset.sum_sigma,
      Finset.sum_eq_single_of_mem m (Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hm0, hm⟩)
        fun r _ hr => Finset.sum_eq_zero fun ij _ => by
          rw [map_zsmul, PowerSeries.coeff_monomial, if_neg (Ne.symm hr), zsmul_zero],
      Finsupp.sum_mapRange_index (fun ij => by simp [smul_eq]), Finsupp.sum, Finset.sum_div,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [map_zsmul, PowerSeries.coeff_monomial, if_pos rfl, zsmul_eq_mul, smul_eq, map_intCast,
      ← hqdef]
    ring
  have hagree : ∀ (R : PowerSeries AQField) (g : ℕ → AQField) (w : AQField), IsLMOVFamily R g →
      (∀ r, g r = w * f r) →
      ∀ m ≤ n, coeff m R = coeff m (E (∑ x ∈ I, N x.1 x.2 • G w x)) := fun R g w hR hg m hm => by
    rw [hR.2]
    refine coeff_adamsExp_congr algebraicIndependent_var closure_range_var AQField.adams
      adams_var_pow fun d hd hdm => ?_
    obtain ⟨j, rfl⟩ : ∃ j, d = Finsupp.single () j := ⟨d (), Finsupp.unique_single d⟩
    have hj : j ≤ m := by simpa using hdm ()
    exact (PowerSeries.coeff_mk j g).trans
      (hfam g w hg j (hj.trans hm) fun h0 => hd (by simp [h0]))
  have hswap : ∀ (A B C : PowerSeries AQField), (∀ m ≤ n, coeff m A = coeff m B) →
      coeff n (A * C) = coeff n (B * C) := fun A B C h => by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun pq hpq => ?_
    have := Finset.mem_antidiagonal.1 hpq
    rw [h pq.1 (by omega)]
  refine (hswap _ _ _ (hagree P f 1 hP fun r => (one_mul _).symm)).trans (Eq.trans ?_
    (hswap _ _ _ (hagree Q _ (q ^ (2 * M)) hQ fun r => rfl)).symm)
  rw [hEsum, hEsum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl hint)

/-- A family of monomials as a polynomial, after multiplication by `a ^ M q ^ M`. -/
lemma shifted (N : ℤ × ℤ →₀ ℚ) : ∃ M : ℕ, ∀ ij ∈ N.support, -(M : ℤ) ≤ ij.1 ∧ -(M : ℤ) ≤ ij.2 := by
  refine ⟨N.support.sup fun ij => max ij.1.natAbs ij.2.natAbs, fun ij h => ?_⟩
  have := Finset.le_sup (f := fun ij : ℤ × ℤ => max ij.1.natAbs ij.2.natAbs) h
  simp only [max_le_iff] at this
  omega

/-- The polynomial of a shifted family. -/
def shiftedPolynomial (M : ℕ) (N : ℤ × ℤ →₀ ℚ) : MvPolynomial (Fin 2) ℚ :=
  ∑ ij ∈ N.support, monomial (Finsupp.single 0 (ij.1 + M).toNat +
    Finsupp.single 1 (ij.2 + M).toNat) (N ij)

/-- The shifted polynomial takes the value `a ^ M q ^ M (q - q⁻¹) f`. -/
lemma aeval_shiftedPolynomial {f : AQField} {N : ℤ × ℤ →₀ ℚ} (h : IsLMOVInvariants f N) {M : ℕ}
    (hM : ∀ ij ∈ N.support, -(M : ℤ) ≤ ij.1 ∧ -(M : ℤ) ≤ ij.2) :
    algebraMap (MvPolynomial (Fin 2) ℚ) AQField (shiftedPolynomial M N) =
      (AQField.a : AQField) ^ M * (AQField.q : AQField) ^ M *
        (((AQField.q : AQField) - (AQField.q : AQField)⁻¹) * f) := by
  rw [← aeval_eq, shiftedPolynomial, map_sum, (invariants_iff f N).1 h, Finsupp.sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  obtain ⟨h1, h2⟩ := hM ij hij
  rw [aeval_monomial, Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
    Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), smul_eq,
    Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← zpow_natCast _ (ij.1 + (M : ℤ)).toNat, ← zpow_natCast _ (ij.2 + (M : ℤ)).toNat,
    Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
    zpow_add₀ AQField.a.ne_zero, zpow_add₀ AQField.q.ne_zero, zpow_natCast, zpow_natCast]
  ring

/-- The classical invariants `b_i = ∑_j N (i, j)` are the coefficients of `(q - q⁻¹) f` at
`q = 1`: if it is the polynomial `p` over `a ^ M q ^ M`, then `b_i` is the coefficient of
`a ^ (i + M)` in `p (a, 1)`. -/
theorem classical_invariants {f : AQField} {N : ℤ × ℤ →₀ ℚ} (h : IsLMOVInvariants f N) {M : ℕ}
    (hM : ∀ ij ∈ N.support, -(M : ℤ) ≤ ij.1 ∧ -(M : ℤ) ≤ ij.2) {p : MvPolynomial (Fin 2) ℚ}
    (hp : algebraMap (MvPolynomial (Fin 2) ℚ) AQField p =
      (AQField.a : AQField) ^ M * (AQField.q : AQField) ^ M *
        (((AQField.q : AQField) - (AQField.q : AQField)⁻¹) * f))
    (i : ℤ) (hi : -(M : ℤ) ≤ i) :
    (aeval ![(Polynomial.X : Polynomial ℚ), 1] p).coeff (i + M).toNat =
      ∑ ij ∈ N.support with ij.1 = i, N ij := by
  obtain rfl : p = shiftedPolynomial M N :=
    IsFractionRing.injective _ AQField (hp.trans (aeval_shiftedPolynomial h hM).symm)
  rw [shiftedPolynomial, map_sum, Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have := (hM ij hij).1
  rw [aeval_monomial, Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
    Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
    Polynomial.algebraMap_eq, Polynomial.coeff_C_mul_X_pow]
  exact if_congr (by omega) rfl rfl

/-- The invariants are unique. -/
theorem invariants_unique {f : AQField} {N N' : ℤ × ℤ →₀ ℚ} (h : IsLMOVInvariants f N)
    (h' : IsLMOVInvariants f N') : N = N' := by
  classical
  have h0 : IsLMOVInvariants 0 (N - N') := by
    rw [invariants_iff, Finsupp.sum_sub_index (fun _ _ _ => by
      rw [smul_eq, smul_eq, smul_eq, map_sub, sub_mul]), ← (invariants_iff f N).1 h,
      ← (invariants_iff f N').1 h', sub_self, mul_zero]
  obtain ⟨M, hM⟩ := shifted (N - N')
  have hp : shiftedPolynomial M (N - N') = 0 := IsFractionRing.injective _ AQField (by
    rw [aeval_shiftedPolynomial h0 hM, mul_zero, mul_zero, map_zero])
  rw [← sub_eq_zero]
  ext ij
  by_contra hne
  have hmem : ij ∈ (N - N').support := Finsupp.mem_support_iff.2 hne
  have := congrArg (MvPolynomial.coeff (Finsupp.single 0 (ij.1 + M).toNat +
    Finsupp.single 1 (ij.2 + M).toNat)) hp
  rw [shiftedPolynomial, coeff_sum, Finset.sum_eq_single_of_mem ij hmem, coeff_monomial,
    if_pos rfl] at this
  · exact hne (by simpa using this)
  · intro kl hkl hne'
    rw [coeff_monomial, if_neg]
    intro he
    have e0 := DFunLike.congr_fun he 0
    have e1 := DFunLike.congr_fun he 1
    simp at e0 e1
    have := hM kl hkl
    have := hM ij hmem
    exact hne' (Prod.ext (by omega) (by omega))

/-- The function `1 / ((q - q⁻¹) (1 - q))` has no invariants. -/
theorem no_invariants (N : ℤ × ℤ →₀ ℚ) : ¬ IsLMOVInvariants
    ((1 - (AQField.q : AQField))⁻¹ / ((AQField.q : AQField) - (AQField.q : AQField)⁻¹)) N := by
  intro h
  have hd : (AQField.q : AQField) - (AQField.q : AQField)⁻¹ ≠ 0 := by
    rw [← neg_sub]; exact neg_ne_zero.2 qdiff_ne_zero
  obtain ⟨M, hM⟩ := shifted N
  have h1 := aeval_shiftedPolynomial h hM
  rw [mul_div_cancel₀ _ hd] at h1
  have hne : 1 - (AQField.q : AQField) ≠ 0 :=
    sub_ne_zero.2 fun he => q_pow_ne_one one_ne_zero (by rw [pow_one, ← he])
  have h2 : shiftedPolynomial M N * (1 - X 1) = X 0 ^ M * X 1 ^ M :=
    IsFractionRing.injective _ AQField (by
      rw [map_mul, h1, mul_assoc, ← aeval_eq (1 - X 1), ← aeval_eq (X 0 ^ M * X 1 ^ M)]
      simp [inv_mul_cancel₀ hne])
  simpa using congrArg (eval fun _ => (1 : ℚ)) h2

end KnotsQuivers.LMOVSanity

end
