import Canon.NumberTheory.LocalField.LubinTate.Reciprocity
import Mathlib.Algebra.CharP.Quotient
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Canon.NumberTheory.LocalField.LubinTate.Reciprocity.Sanity
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Polynomial.GaussLemma

open scoped NNReal

noncomputable section

open FormalGroup (𝔾ₘ 𝔾ₘ_toPowerSeries)

namespace HT.Witnesses.NumberTheory.LocalField.LubinTate.Reciprocity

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

variable (p)

/-- `ℤ_p → 𝒪[ℂ_p]`. -/
instance algebraIntegers : Algebra ℤ_[p] (Valued.integer ℂ_[p]) :=
  Valued.integerAlgebra ℚ_[p] ℤ_[p] (fun a ↦ PadicInt.norm_le_one a) ℂ_[p] fun k ↦ by
    rw [IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p], ← PadicComplex.coe_eq,
      PadicComplex.valuation_extends, PadicAlgCl.valuation_def]
    exact NNReal.eq (PadicAlgCl.norm_extends p k)

lemma natCast_not_isUnit : ¬ IsUnit (p : Valued.integer ℂ_[p]) := by
  rw [(Valuation.integer.integers _).isUnit_iff_valuation_eq_one]
  push_cast
  rw [PadicComplex.valuation_p]
  intro h
  have h1 : (1 : ℝ≥0) < p := by exact_mod_cast hp.out.one_lt
  rw [one_div, inv_eq_one] at h
  exact h1.ne' h

/-- `ζ_p, ζ_{p^2}, …`: `ζ_p` a primitive `p`-th root of unity, `ζ_{p^{m+2}}^p = ζ_{p^{m+1}}`. -/
def towerAux : ℕ → ℂ_[p]
  | 0 => (HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] p).choose
  | n + 1 => (IsAlgClosed.exists_pow_nat_eq (towerAux n) hp.out.pos).choose

/-- `ζ_{p^m}`, with `ζ_1 = 1`. -/
def tower : ℕ → ℂ_[p]
  | 0 => 1
  | n + 1 => towerAux p n

lemma tower_succ_pow (m : ℕ) : tower p (m + 1) ^ p = tower p m := by
  cases m with
  | zero => exact (HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] p).choose_spec.pow_eq_one
  | succ n => exact (IsAlgClosed.exists_pow_nat_eq (towerAux p n) hp.out.pos).choose_spec

lemma tower_pow (m : ℕ) : tower p m ^ p ^ m = 1 := by
  induction m with
  | zero => simp [tower]
  | succ m ih => rw [pow_succ', pow_mul, tower_succ_pow, ih]

lemma tower_one_ne_one : tower p 1 ≠ 1 :=
  (HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] p).choose_spec.ne_one hp.out.one_lt

lemma tower_mem_integer (m : ℕ) : tower p m ∈ Valued.integer ℂ_[p] := by
  rw [Valuation.mem_integer_iff]
  have h := congrArg Valued.v (tower_pow p m)
  rw [map_pow, map_one] at h
  by_contra hv
  exact (one_lt_pow₀ (not_le.mp hv) (pow_ne_zero m hp.out.ne_zero)).ne' h

/-- `ζ_{p^m} ∈ 𝒪[ℂ_p]`. -/
def towerInt (m : ℕ) : Valued.integer ℂ_[p] := ⟨tower p m, tower_mem_integer p m⟩

lemma towerInt_pow (m : ℕ) : towerInt p m ^ p ^ m = 1 :=
  Subtype.ext (by simpa [towerInt] using tower_pow p m)

lemma towerInt_succ_pow (m : ℕ) : towerInt p (m + 1) ^ p = towerInt p m :=
  Subtype.ext (by simpa [towerInt] using tower_succ_pow p m)

/-- `ζ - 1 ∈ 𝓂[ℂ_p]` for a `p`-power root of unity `ζ`: mod `p`, `(ζ - 1)^{p^m} = ζ^{p^m} - 1`. -/
lemma sub_one_mem_maximalIdeal {z : Valued.integer ℂ_[p]} {m : ℕ} (hz : z ^ p ^ m = 1) :
    z - 1 ∈ Valued.maximalIdeal ℂ_[p] := by
  have hpn : (p : Valued.integer ℂ_[p]) ∈ nonunits _ := natCast_not_isUnit p
  have := CharP.quotient (Valued.integer ℂ_[p]) p hpn
  have h0 : Ideal.Quotient.mk (Ideal.span {(p : Valued.integer ℂ_[p])}) ((z - 1) ^ p ^ m) = 0 := by
    rw [map_pow, map_sub, map_one, sub_pow_char_pow, ← map_pow, hz, map_one, one_pow, sub_self]
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
  have hmax : (p : Valued.integer ℂ_[p]) ∈ Valued.maximalIdeal ℂ_[p] := hpn
  exact (IsLocalRing.maximalIdeal.isMaximal _).isPrime.mem_of_pow_mem _
    ((Valued.maximalIdeal ℂ_[p]).mem_of_dvd h0 hmax)

/-- The point `ξ_m = ζ_{p^m} - 1` of `𝔾̂_m(ℂ_p)`. -/
def xi (m : ℕ) : (multiplicative (p := p)).law.toFormalGroup.Points ℂ_[p] :=
  ⟨towerInt p m - 1, sub_one_mem_maximalIdeal p (towerInt_pow p m)⟩

/-- `[n](x) = (1 + x)^n - 1` in `𝒪[ℂ_p]` for `n ∈ ℕ`. -/
lemma evalSMul_natCast (n : ℕ) (x : Valued.integer ℂ_[p]) :
    (multiplicative (p := p)).evalSMul ℂ_[p] (n : ℤ_[p]) x = (1 + x) ^ n - 1 := by
  have h : PowerSeries.map (algebraMap ℤ_[p] (Valued.integer ℂ_[p]))
      ((multiplicative (p := p)).smul (n : ℤ_[p])) =
      (((1 + Polynomial.X) ^ n - 1 : Polynomial (Valued.integer ℂ_[p])) :
        PowerSeries (Valued.integer ℂ_[p])) := by
    change PowerSeries.map _ (binom p (n : ℤ_[p]) - 1) = _
    rw [binom_natCast]
    simp
  rw [FormalAModule.evalSMul, h, PowerSeries.eval₂_coe]
  simp

/-- `ξ = (ζ_{p^m} - 1)_m` lies in `T_e = T_p(𝔾̂_m)`. -/
theorem xi_mem_piTateModule :
    xi p ∈ (multiplicative (p := p)).piTateModule ℂ_[p] (p : ℤ_[p]) := by
  refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
  · change (multiplicative (p := p)).evalSMul ℂ_[p] ((p : ℤ_[p]) ^ m) (towerInt p m - 1) = 0
    rw [← Nat.cast_pow, evalSMul_natCast, add_sub_cancel, towerInt_pow, sub_self]
  · change (multiplicative (p := p)).evalSMul ℂ_[p] (p : ℤ_[p]) (towerInt p (m + 1) - 1) =
      towerInt p m - 1
    rw [evalSMul_natCast, add_sub_cancel, towerInt_succ_pow]

/-- `ξ_1 = ζ_p - 1 ≠ 0`. -/
theorem xi_one_ne_zero : (xi p 1).val ≠ 0 := by
  intro h
  apply tower_one_ne_one p
  have h' := congrArg Subtype.val h
  simpa [xi, towerInt, sub_eq_zero] using h'

/-- The comparison `α_γ(X) = X : γ*F_e → F_e` for `F_e = 𝔾̂_m` over `ℤ_p` (`ϖ = p`,
`e = (1 + X)^p - 1`), `Ω = ℂ_p`, `R = 𝒪[ℂ_p]`, `ξ_m = ζ_{p^m} - 1`, and `γ` acting trivially on
`𝒪[ℂ_p]` (`σ = id`, the only automorphism of `ℤ_p`): Hazewinkel (32.4.4) at `γ = 1`. -/
def twistComparisonId : (multiplicative (p := p)).TwistComparison (p : ℤ_[p])
    (RingEquiv.refl ℤ_[p]) (Valued.integer ℂ_[p]) ℂ_[p] (RingEquiv.refl _) (xi p) where
  toPowerSeries := PowerSeries.X
  constantCoeff_eq_zero := PowerSeries.constantCoeff_X
  map_add := (FormalGroup.Hom.id ((multiplicative (p := p)).law.toFormalGroup.map
    (algebraMap ℤ_[p] (Valued.integer ℂ_[p])))).map_add
  map_smul a := by
    have hs : PowerSeries.HasSubst (PowerSeries.map (algebraMap ℤ_[p] (Valued.integer ℂ_[p]))
        ((multiplicative (p := p)).smul a)) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff_apply,
          (multiplicative (p := p)).constantCoeff_smul, map_zero])
    change PowerSeries.X.subst (PowerSeries.map _ (PowerSeries.map (RingHom.id _)
      ((multiplicative (p := p)).smul a))) = _
    rw [PowerSeries.map_id, id_eq, PowerSeries.subst_X hs]
    exact (PowerSeries.X_subst _).symm
  map_algebraMap _ := rfl
  mem_tateModule := xi_mem_piTateModule p
  primitive := xi_one_ne_zero p
  apply_map_xi m := by
    rw [PowerSeries.map_X, PowerSeries.eval₂_X]
    rfl

/-- The model: `α_γ(X) = X : γ*F_e → F_e` for the Lubin–Tate formal `ℤ_2`-module `F_e = 𝔾̂_m`
(`ϖ = 2`, `e(X) = (1 + X)^2 - 1 = 2X + X^2`, `[a](X) = (1 + X)^a - 1`), `Ω = ℂ_2`, `R = 𝒪[ℂ_2]`,
`ξ = (ζ_{2^m} - 1)_m` a generator of `T_2(𝔾̂_m)` (`ξ_1 = -2`), `γ` acting trivially on `𝒪[ℂ_2]`
(Hazewinkel (32.4.4) at `γ = 1`). -/
def modelGmTwoAdic : (multiplicative (p := 2)).TwistComparison (2 : ℤ_[2])
    (RingEquiv.refl ℤ_[2]) (Valued.integer ℂ_[2]) ℂ_[2] (RingEquiv.refl _) (xi 2) := by
  simpa using twistComparisonId 2

section Galois

open Polynomial
open scoped Pointwise

omit hp in
/-- `Φ_{p^{k+1}}(X + 1)` is monic. -/
lemma monic_cyclotomic_comp (k : ℕ) : ((cyclotomic (p ^ (k + 1)) ℤ).comp (X + 1)).Monic := by
  rw [show (X + 1 : ℤ[X]) = X + C 1 by simp]
  refine (cyclotomic.monic _ ℤ).comp (monic_X_add_C 1) fun h ↦ ?_
  rw [natDegree_X_add_C] at h
  exact zero_ne_one h.symm

/-- `ℤ_p → 𝒪[ℚ̄_p]`. -/
instance algebraIntegersAlgCl : Algebra ℤ_[p] (Valued.integer (PadicAlgCl p)) :=
  Valued.integerAlgebra ℚ_[p] ℤ_[p] (fun a ↦ PadicInt.norm_le_one a) (PadicAlgCl p) fun k ↦ by
    rw [PadicAlgCl.valuation_def]
    exact NNReal.eq (PadicAlgCl.norm_extends p k)

lemma natCast_not_isUnit_algCl : ¬ IsUnit (p : Valued.integer (PadicAlgCl p)) := by
  rw [(Valuation.integer.integers _).isUnit_iff_valuation_eq_one]
  push_cast
  rw [PadicAlgCl.valuation_p]
  intro h
  have h1 : (1 : ℝ≥0) < p := by exact_mod_cast hp.out.one_lt
  rw [one_div, inv_eq_one] at h
  exact h1.ne' h

/-- `ζ_p, ζ_{p^2}, …` in `ℚ̄_p`. -/
def towerAuxQ : ℕ → PadicAlgCl p
  | 0 => (HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) p).choose
  | n + 1 => (IsAlgClosed.exists_pow_nat_eq (towerAuxQ n) hp.out.pos).choose

/-- `ζ_{p^m} ∈ ℚ̄_p`, with `ζ_1 = 1`. -/
def towerQ : ℕ → PadicAlgCl p
  | 0 => 1
  | n + 1 => towerAuxQ p n

lemma towerQ_succ_pow (m : ℕ) : towerQ p (m + 1) ^ p = towerQ p m := by
  cases m with
  | zero =>
    exact (HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) p).choose_spec.pow_eq_one
  | succ n => exact (IsAlgClosed.exists_pow_nat_eq (towerAuxQ p n) hp.out.pos).choose_spec

lemma towerQ_pow (m : ℕ) : towerQ p m ^ p ^ m = 1 := by
  induction m with
  | zero => simp [towerQ]
  | succ m ih => rw [pow_succ', pow_mul, towerQ_succ_pow, ih]

lemma towerQ_one_ne_one : towerQ p 1 ≠ 1 :=
  (HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) p).choose_spec.ne_one hp.out.one_lt

lemma towerQ_add_pow (m j : ℕ) : towerQ p (m + j) ^ p ^ j = towerQ p m := by
  induction j with
  | zero => simp
  | succ j ih => rw [← add_assoc, pow_succ', pow_mul, towerQ_succ_pow, ih]

/-- `ζ_{p^{k+1}}` is a primitive `p^{k+1}`-th root of unity. -/
lemma isPrimitiveRoot_towerQ (k : ℕ) : IsPrimitiveRoot (towerQ p (k + 1)) (p ^ (k + 1)) := by
  have h := orderOf_eq_prime_pow (p := p) (n := k) (x := towerQ p (k + 1))
    (by rw [add_comm, towerQ_add_pow]; exact towerQ_one_ne_one p) (towerQ_pow p (k + 1))
  rw [← h]
  exact IsPrimitiveRoot.orderOf _

/-- `Φ_{p^{k+1}}(X + 1)` is irreducible over `ℚ_p`: it is Eisenstein over `ℤ_p`. -/
lemma irreducible_cyclotomic_comp (k : ℕ) :
    Irreducible (((cyclotomic (p ^ (k + 1)) ℤ).comp (X + 1)).map (algebraMap ℤ ℚ_[p])) := by
  set f0 := (cyclotomic (p ^ (k + 1)) ℤ).comp (X + 1)
  have hE := cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt p k
  have hmon : f0.Monic := monic_cyclotomic_comp p k
  set P : Ideal ℤ_[p] := Ideal.span {(p : ℤ_[p])}
  have hP : P.IsPrime := (Ideal.span_singleton_prime (by exact_mod_cast hp.out.ne_zero)).2
    PadicInt.prime_p
  set G := f0.map (algebraMap ℤ ℤ_[p])
  have hGmon : G.Monic := hmon.map _
  have hdeg : G.natDegree = f0.natDegree := hmon.natDegree_map _
  have hEG : G.IsEisensteinAt P := by
    refine ⟨?_, fun {n} hn ↦ ?_, ?_⟩
    · rw [hGmon.leadingCoeff]
      exact fun h ↦ hP.ne_top ((Ideal.eq_top_iff_one _).2 h)
    · rw [hdeg] at hn
      have h := hE.mem hn
      rw [Ideal.submodule_span_eq, Ideal.mem_span_singleton] at h
      obtain ⟨c, hc⟩ := h
      rw [coeff_map, hc, map_mul, map_natCast]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    · rw [coeff_map, coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_one, zero_add,
        eval_one_cyclotomic_prime_pow, map_natCast, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      rintro ⟨c, hc⟩
      have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      have h1 : (p : ℤ_[p]) * 1 = p * (p * c) := by rw [mul_one, ← mul_assoc, ← sq]; exact hc
      exact PadicInt.prime_p.not_isUnit (IsUnit.of_mul_eq_one c
        (mul_left_cancel₀ hp0 h1).symm)
  have hirr : Irreducible G := hEG.irreducible hP hGmon.isPrimitive (by
    rw [hdeg, natDegree_comp, natDegree_cyclotomic, show (X + 1 : ℤ[X]) = X + C 1 by simp,
      natDegree_X_add_C, mul_one]
    exact Nat.totient_pos.2 (pow_pos hp.out.pos _))
  have h := (hGmon.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[p])).1 hirr
  rwa [Polynomial.map_map, show (algebraMap ℤ_[p] ℚ_[p]).comp (algebraMap ℤ ℤ_[p]) =
    algebraMap ℤ ℚ_[p] from RingHom.ext_int _ _] at h

/-- `ζ - 1` is a root of `Φ_{p^{k+1}}(X + 1)` for a primitive `p^{k+1}`-th root of unity `ζ`. -/
lemma aeval_cyclotomic_comp {k : ℕ} {ζ : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) :
    aeval (ζ - 1) (((cyclotomic (p ^ (k + 1)) ℤ).comp (X + 1)).map (algebraMap ℤ ℚ_[p])) = 0 := by
  rw [aeval_map_algebraMap, aeval_comp, map_add, aeval_X, map_one, sub_add_cancel, aeval_def,
    eval₂_eq_eval_map, map_cyclotomic]
  exact hζ.isRoot_cyclotomic (pow_pos hp.out.pos _)

/-- For `n` prime to `p`, some `τ ∈ Gal(ℚ̄_p/ℚ_p)` has `τ(ζ_{p^{k+1}})^n = ζ_{p^{k+1}}`. -/
lemma exists_gal_pow_level {n : ℕ} (hn : n.Coprime p) (k : ℕ) :
    ∃ τ : Gal(PadicAlgCl p/ℚ_[p]), τ (towerQ p (k + 1)) ^ n = towerQ p (k + 1) := by
  set N := p ^ (k + 1)
  have hζ := isPrimitiveRoot_towerQ p k
  have hN : 1 < N := Nat.one_lt_pow (Nat.succ_ne_zero k) hp.out.one_lt
  obtain ⟨c, -, hc⟩ := Nat.exists_mul_mod_eq_one_of_coprime (Nat.Coprime.pow_right _ hn) hN
  have hcN : c.Coprime N := Nat.coprime_of_mul_modEq_one n (by
    rw [Nat.ModEq, mul_comm, hc, Nat.mod_eq_of_lt hN])
  have hζc := hζ.pow_of_coprime c hcN
  have hirr := irreducible_cyclotomic_comp p k
  have hmon : (((cyclotomic N ℤ).comp (X + 1)).map (algebraMap ℤ ℚ_[p])).Monic :=
    (monic_cyclotomic_comp p k).map _
  have hm : minpoly ℚ_[p] (towerQ p (k + 1) ^ c - 1) = minpoly ℚ_[p] (towerQ p (k + 1) - 1) := by
    rw [← minpoly.eq_of_irreducible_of_monic hirr (aeval_cyclotomic_comp p hζc) hmon,
      ← minpoly.eq_of_irreducible_of_monic hirr (aeval_cyclotomic_comp p hζ) hmon]
  obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit (PadicAlgCl p)).1 hm
  refine ⟨τ, ?_⟩
  have hτ' : τ (towerQ p (k + 1)) = towerQ p (k + 1) ^ c := by
    change τ (towerQ p (k + 1) - 1) = _ at hτ
    rwa [map_sub, map_one, sub_left_inj] at hτ
  rw [hτ', ← pow_mul, ← Nat.div_add_mod (c * n) N, mul_comm c n, hc, pow_add, pow_mul,
    hζ.pow_eq_one, one_pow, one_mul, pow_one]

/-- In `Gal(L/K)` with `L/K` algebraic, `{τ | P (τ x)}` is closed (and open) for every `P`. -/
lemma isClosed_setOf_apply {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsIntegral K L] (x : L) (P : L → Prop) : IsClosed {τ : Gal(L/K) | P (τ x)} := by
  have hopen : ∀ Q : L → Prop, IsOpen {τ : Gal(L/K) | Q (τ x)} := fun Q ↦ by
    rw [isOpen_iff_forall_mem_open]
    intro τ hτ
    refine ⟨τ • (MulAction.stabilizer Gal(L/K) x : Set Gal(L/K)), fun ρ hρ ↦ ?_,
      (stabilizer_isOpen_of_isIntegral x).leftCoset τ, ⟨1, one_mem _, mul_one τ⟩⟩
    rw [mem_leftCoset_iff, SetLike.mem_coe, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def,
      AlgEquiv.mul_apply] at hρ
    have h : ρ x = τ x := by
      have h' := congrArg τ hρ
      rwa [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h'
    change Q (ρ x)
    rw [h]
    exact hτ
  have h := hopen fun y ↦ ¬ P y
  rw [← isOpen_compl_iff]
  convert h using 1
  ext τ
  simp

/-- Some `τ ∈ Gal(ℚ̄_p/ℚ_p)` acts on the whole tower by `τ(ζ_{p^m})^n = ζ_{p^m}`: the levels of
`exists_gal_pow_level` are glued by compactness of the Krull topology. -/
theorem exists_gal_pow {n : ℕ} (hn : n.Coprime p) :
    ∃ τ : Gal(PadicAlgCl p/ℚ_[p]), ∀ m, τ (towerQ p m) ^ n = towerQ p m := by
  let S : ℕ → Set Gal(PadicAlgCl p/ℚ_[p]) := fun m ↦ {τ | τ (towerQ p m) ^ n = towerQ p m}
  have hcl : ∀ m, IsClosed (S m) := fun m ↦
    isClosed_setOf_apply (towerQ p m) fun y ↦ y ^ n = towerQ p m
  have hanti : ∀ m, S (m + 1) ⊆ S m := fun m τ hτ ↦ by
    change τ (towerQ p m) ^ n = towerQ p m
    change τ (towerQ p (m + 1)) ^ n = towerQ p (m + 1) at hτ
    rw [← towerQ_succ_pow, map_pow, ← pow_mul, mul_comm, pow_mul, hτ]
  have hne : ∀ m, (S m).Nonempty := fun m ↦ by
    cases m with
    | zero => exact ⟨1, by change (1 : Gal(PadicAlgCl p/ℚ_[p])) 1 ^ n = 1; simp⟩
    | succ k => exact exists_gal_pow_level p hn k
  obtain ⟨τ, hτ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hanti
    hne (hcl 0).isCompact hcl
  exact ⟨τ, fun m ↦ Set.mem_iInter.1 hτ m⟩

/-- `τ ∈ Gal(ℚ̄_p/ℚ_p)` preserves the valuation of `ℚ̄_p` (the spectral norm). -/
lemma valuation_gal (τ : Gal(PadicAlgCl p/ℚ_[p])) (x : PadicAlgCl p) :
    Valued.v (τ x) = Valued.v x := by
  rw [PadicAlgCl.valuation_def, PadicAlgCl.valuation_def]
  exact NNReal.eq (by
    simp only [coe_nnnorm, ← PadicAlgCl.spectralNorm_eq]
    exact (spectralNorm_eq_of_equiv τ x).symm)

/-- The ring automorphism of `𝒪[ℚ̄_p]` induced by `τ ∈ Gal(ℚ̄_p/ℚ_p)`. -/
def integerEquiv (τ : Gal(PadicAlgCl p/ℚ_[p])) :
    Valued.integer (PadicAlgCl p) ≃+* Valued.integer (PadicAlgCl p) where
  toFun x := ⟨τ (x : PadicAlgCl p), (Valuation.mem_integer_iff _ _).2
    ((valuation_gal p τ (x : PadicAlgCl p)).trans_le ((Valuation.mem_integer_iff _ _).1 x.2))⟩
  invFun x := ⟨τ.symm (x : PadicAlgCl p), (Valuation.mem_integer_iff _ _).2
    ((valuation_gal p τ.symm (x : PadicAlgCl p)).trans_le ((Valuation.mem_integer_iff _ _).1 x.2))⟩
  left_inv x := Subtype.ext (τ.symm_apply_apply (x : PadicAlgCl p))
  right_inv x := Subtype.ext (τ.apply_symm_apply (x : PadicAlgCl p))
  map_mul' x y := Subtype.ext (map_mul τ (x : PadicAlgCl p) y)
  map_add' x y := Subtype.ext (map_add τ (x : PadicAlgCl p) y)

/-- `ζ_{p^m} ∈ 𝒪[ℚ̄_p]`. -/
def towerQInt (m : ℕ) : Valued.integer (PadicAlgCl p) :=
  ⟨towerQ p m, by
    rw [Valuation.mem_integer_iff]
    have h := congrArg Valued.v (towerQ_pow p m)
    rw [map_pow, map_one] at h
    by_contra hv
    exact (one_lt_pow₀ (not_le.mp hv) (pow_ne_zero m hp.out.ne_zero)).ne' h⟩

lemma towerQInt_pow (m : ℕ) : towerQInt p m ^ p ^ m = 1 :=
  Subtype.ext (by simpa [towerQInt] using towerQ_pow p m)

lemma towerQInt_succ_pow (m : ℕ) : towerQInt p (m + 1) ^ p = towerQInt p m :=
  Subtype.ext (by simpa [towerQInt] using towerQ_succ_pow p m)

lemma sub_one_mem_maximalIdeal_algCl {z : Valued.integer (PadicAlgCl p)} {m : ℕ}
    (hz : z ^ p ^ m = 1) : z - 1 ∈ Valued.maximalIdeal (PadicAlgCl p) := by
  have hpn : (p : Valued.integer (PadicAlgCl p)) ∈ nonunits _ := natCast_not_isUnit_algCl p
  have := CharP.quotient (Valued.integer (PadicAlgCl p)) p hpn
  have h0 : Ideal.Quotient.mk (Ideal.span {(p : Valued.integer (PadicAlgCl p))})
      ((z - 1) ^ p ^ m) = 0 := by
    rw [map_pow, map_sub, map_one, sub_pow_char_pow, ← map_pow, hz, map_one, one_pow, sub_self]
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
  have hmax : (p : Valued.integer (PadicAlgCl p)) ∈ Valued.maximalIdeal (PadicAlgCl p) := hpn
  exact (IsLocalRing.maximalIdeal.isMaximal _).isPrime.mem_of_pow_mem _
    ((Valued.maximalIdeal (PadicAlgCl p)).mem_of_dvd h0 hmax)

/-- The point `ξ_m = ζ_{p^m} - 1` of `𝔾̂_m(ℚ̄_p)`. -/
def xiQ (m : ℕ) : (multiplicative (p := p)).law.toFormalGroup.Points (PadicAlgCl p) :=
  ⟨towerQInt p m - 1, sub_one_mem_maximalIdeal_algCl p (towerQInt_pow p m)⟩

/-- `[n](x) = (1 + x)^n - 1` in `𝒪[ℚ̄_p]` for `n ∈ ℕ`. -/
lemma evalSMul_natCast_algCl (n : ℕ) (x : Valued.integer (PadicAlgCl p)) :
    (multiplicative (p := p)).evalSMul (PadicAlgCl p) (n : ℤ_[p]) x = (1 + x) ^ n - 1 := by
  have h : PowerSeries.map (algebraMap ℤ_[p] (Valued.integer (PadicAlgCl p)))
      ((multiplicative (p := p)).smul (n : ℤ_[p])) =
      (((1 + Polynomial.X) ^ n - 1 : Polynomial (Valued.integer (PadicAlgCl p))) :
        PowerSeries (Valued.integer (PadicAlgCl p))) := by
    change PowerSeries.map _ (binom p (n : ℤ_[p]) - 1) = _
    rw [binom_natCast]
    simp
  rw [FormalAModule.evalSMul, h, PowerSeries.eval₂_coe]
  simp

/-- `ξ = (ζ_{p^m} - 1)_m` lies in `T_e = T_p(𝔾̂_m)` over `ℚ̄_p`. -/
theorem xiQ_mem_piTateModule :
    xiQ p ∈ (multiplicative (p := p)).piTateModule (PadicAlgCl p) (p : ℤ_[p]) := by
  refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
  · change (multiplicative (p := p)).evalSMul (PadicAlgCl p) ((p : ℤ_[p]) ^ m)
      (towerQInt p m - 1) = 0
    rw [← Nat.cast_pow, evalSMul_natCast_algCl, add_sub_cancel, towerQInt_pow, sub_self]
  · change (multiplicative (p := p)).evalSMul (PadicAlgCl p) (p : ℤ_[p])
      (towerQInt p (m + 1) - 1) = towerQInt p m - 1
    rw [evalSMul_natCast_algCl, add_sub_cancel, towerQInt_succ_pow]

/-- `ξ_1 = ζ_p - 1 ≠ 0`. -/
theorem xiQ_one_ne_zero : (xiQ p 1).val ≠ 0 := by
  intro h
  apply towerQ_one_ne_one p
  have h' := congrArg Subtype.val h
  simpa [xiQ, towerQInt, sub_eq_zero] using h'

variable {p}

/-- An element `γ ∈ Gal(ℚ̄_p/ℚ_p)` acting on `μ_{p^∞}` by `ζ ↦ ζ^{1/n}` (`n` prime to `p`). -/
def galInvPow {n : ℕ} (hn : n.Coprime p) : Gal(PadicAlgCl p/ℚ_[p]) :=
  (exists_gal_pow p hn).choose

lemma galInvPow_pow {n : ℕ} (hn : n.Coprime p) (m : ℕ) :
    galInvPow hn (towerQ p m) ^ n = towerQ p m :=
  (exists_gal_pow p hn).choose_spec m

/-- The comparison `α_γ = [n]_e : γ*F_e → F_e` for `F_e = 𝔾̂_m` over `ℤ_p`, `Ω = ℚ̄_p`,
`R = ℤ_p`, `ξ_m = ζ_{p^m} - 1`, and `γ = galInvPow hn`, acting on `Λ_e` by `[n⁻¹]_e`
(`σ = id` on `ℤ_p`): Hazewinkel (32.4.5), `α_{r(u)} = [u]_e`, at `u = n`. -/
def twistComparisonPow {n : ℕ} (hn : n.Coprime p) :
    (multiplicative (p := p)).TwistComparison (p : ℤ_[p]) (RingEquiv.refl ℤ_[p]) ℤ_[p]
      (PadicAlgCl p) (integerEquiv p (galInvPow hn)) (xiQ p) where
  toPowerSeries := (multiplicative (p := p)).smul (n : ℤ_[p])
  constantCoeff_eq_zero := (multiplicative (p := p)).constantCoeff_smul _
  map_add := by
    have h := ((multiplicative (p := p)).reducedSMul (algebraMap ℤ_[p] ℤ_[p]) (n : ℤ_[p])).map_add
    rw [FormalAModule.twist_refl]
    simpa [FormalAModule.reducedSMul, Algebra.algebraMap_self, PowerSeries.map_id] using h
  map_smul a := by
    rw [FormalAModule.twist_refl, Algebra.algebraMap_self, PowerSeries.map_id, id_eq,
      ← (multiplicative (p := p)).smul_mul, ← (multiplicative (p := p)).smul_mul, mul_comm]
  map_algebraMap a := Subtype.ext ((galInvPow hn).commutes _)
  mem_tateModule := xiQ_mem_piTateModule p
  primitive := xiQ_one_ne_zero p
  apply_map_xi m := by
    change (multiplicative (p := p)).evalSMul (PadicAlgCl p) (n : ℤ_[p])
      (integerEquiv p (galInvPow hn) (towerQInt p m - 1)) = towerQInt p m - 1
    rw [evalSMul_natCast_algCl, map_sub, map_one, add_sub_cancel]
    congr 1
    exact Subtype.ext (galInvPow_pow hn m)

/-- `γ ≠ 1`: if `n ≢ 1` mod `p^{k+1}`, then `γ = galInvPow hn` moves `ξ_{k+1} = ζ_{p^{k+1}} - 1`. -/
theorem integerEquiv_galInvPow_xiQ_ne {n : ℕ} (hn : n.Coprime p) (k : ℕ)
    (hn1 : ¬ p ^ (k + 1) ∣ n - 1) (hn0 : 1 ≤ n) :
    integerEquiv p (galInvPow hn) (xiQ p (k + 1)).val ≠ (xiQ p (k + 1)).val := by
  intro h
  have h1 : galInvPow hn (towerQ p (k + 1)) = towerQ p (k + 1) := by
    have h' := congrArg Subtype.val h
    simpa [xiQ, integerEquiv, towerQInt] using h'
  have h2 := galInvPow_pow hn (k + 1)
  rw [h1] at h2
  have hζ := isPrimitiveRoot_towerQ p k
  have h3 : towerQ p (k + 1) ^ (n - 1) = 1 := by
    have hne : towerQ p (k + 1) ≠ 0 := hζ.ne_zero (pow_ne_zero _ hp.out.ne_zero)
    rw [← mul_left_inj' hne, one_mul, ← pow_succ, Nat.sub_add_cancel hn0, h2]
  exact hn1 (hζ.dvd_of_pow_eq_one _ h3)

end Galois

/-- The model: `α_γ = [3]_e = (1 + X)^3 - 1 : γ*F_e → F_e` for the Lubin–Tate formal
`ℤ_2`-module `F_e = 𝔾̂_m` (`ϖ = 2`, `e(X) = (1 + X)^2 - 1`), `Ω = ℚ̄_2`, `R = ℤ_2`,
`ξ = (ζ_{2^m} - 1)_m` a generator of `T_2(𝔾̂_m)`, and `γ ∈ Gal(ℚ̄_2/ℚ_2)` acting on `μ_{2^∞}` by
`[3⁻¹]_e` (`ζ_4 ↦ ζ_4^3 = ζ_4⁻¹`, so `γ ≠ 1`): Hazewinkel (32.4.5), `α_{r(u)} = [u]_e` at
`u = 3`. -/
def modelGmTwoAdicThree : (multiplicative (p := 2)).TwistComparison (2 : ℤ_[2])
    (RingEquiv.refl ℤ_[2]) ℤ_[2] (PadicAlgCl 2)
    (integerEquiv 2 (galInvPow (p := 2) (n := 3) (by norm_num))) (xiQ 2) := by
  simpa using twistComparisonPow (p := 2) (n := 3) (by norm_num)

/-- The `γ` of `modelGmTwoAdicThree` is not the identity: it moves `ξ_2 = ζ_4 - 1`. -/
theorem modelGmTwoAdicThree_ne_id :
    integerEquiv 2 (galInvPow (p := 2) (n := 3) (by norm_num)) (xiQ 2 2).val ≠ (xiQ 2 2).val :=
  integerEquiv_galInvPow_xiQ_ne _ 1 (by norm_num) (by norm_num)

end HT.Witnesses.NumberTheory.LocalField.LubinTate.Reciprocity
