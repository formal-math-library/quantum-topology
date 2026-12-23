import Canon.RingTheory.FormalGroup.FormalAModule.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.PowerSeries.Inverse

noncomputable section

open FormalGroup (𝔾ₘ 𝔾ₘ_toPowerSeries)

namespace HT.Witnesses.RingTheory.FormalGroup.FormalAModule.Basic

section Multiplicative

variable (R : Type*) [CommRing R]

/-- The unit `1 + X` of `R[[X]]`. -/
def onePlusX : (PowerSeries R)ˣ :=
  IsUnit.unit (PowerSeries.isUnit_iff_constantCoeff (φ := (1 + PowerSeries.X : PowerSeries R)).mpr
    (by rw [map_add, map_one, PowerSeries.constantCoeff_X, add_zero]; exact isUnit_one))

variable {R}

/-- Substitution of `g` as a monoid map (for `Units.map`). -/
abbrev substHom {τ : Type} {g : MvPowerSeries τ R} (hg : PowerSeries.HasSubst g) :
    PowerSeries R →* MvPowerSeries τ R :=
  ((PowerSeries.substAlgHom hg : PowerSeries R →ₐ[R] MvPowerSeries τ R) :
    PowerSeries R →+* MvPowerSeries τ R)

theorem val_onePlusX : (onePlusX R : PowerSeries R) = 1 + PowerSeries.X := rfl

theorem constantCoeff_onePlusX_zpow (a : ℤ) :
    (↑(onePlusX R ^ a) : PowerSeries R).constantCoeff = 1 := by
  have h : Units.map (PowerSeries.constantCoeff (R := R) : PowerSeries R →* R) (onePlusX R) = 1 :=
    Units.ext (by simp [val_onePlusX])
  have h' := Units.coe_map (PowerSeries.constantCoeff (R := R) : PowerSeries R →* R)
    (onePlusX R ^ a)
  rw [map_zpow, h, one_zpow, Units.val_one] at h'
  exact h'.symm

theorem coeff_one_onePlusX_zpow_add_one (a : ℤ) :
    PowerSeries.coeff 1 (↑(onePlusX R ^ (a + 1)) : PowerSeries R) =
      PowerSeries.coeff 1 (↑(onePlusX R ^ a) : PowerSeries R) + 1 := by
  rw [zpow_add_one, Units.val_mul, val_onePlusX, mul_add, mul_one, map_add,
    PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_onePlusX_zpow]

theorem coeff_one_onePlusX_zpow (a : ℤ) :
    PowerSeries.coeff 1 (↑(onePlusX R ^ a) : PowerSeries R) = a := by
  induction a using Int.induction_on with
  | zero => simp
  | succ n ih => rw [coeff_one_onePlusX_zpow_add_one, ih]; push_cast; rfl
  | pred n ih =>
    have h := coeff_one_onePlusX_zpow_add_one (R := R) (-(n : ℤ) - 1)
    rw [sub_add_cancel, ih] at h
    push_cast at h ⊢
    linear_combination -h

theorem subst_onePlusX_zpow {τ : Type} {g : MvPowerSeries τ R} (hg : PowerSeries.HasSubst g)
    (a : ℤ) : (↑(onePlusX R ^ a) : PowerSeries R).subst g =
      ↑(Units.map (substHom hg) (onePlusX R) ^ a) := by
  rw [← map_zpow, Units.coe_map, ← PowerSeries.coe_substAlgHom hg]
  rfl

theorem val_map_onePlusX {τ : Type} {g : MvPowerSeries τ R} (hg : PowerSeries.HasSubst g) :
    (↑(Units.map (substHom hg) (onePlusX R)) : MvPowerSeries τ R) = 1 + g := by
  rw [Units.coe_map, val_onePlusX]
  show PowerSeries.substAlgHom hg (1 + PowerSeries.X) = 1 + g
  rw [map_add, map_one, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hg]

theorem constantCoeff_onePlusX_zpow_sub_one (a : ℤ) :
    ((↑(onePlusX R ^ a) : PowerSeries R) - 1).constantCoeff = 0 := by
  rw [map_sub, constantCoeff_onePlusX_zpow, map_one, sub_self]

theorem hasSubst_onePlusX_zpow_sub_one (a : ℤ) :
    PowerSeries.HasSubst ((↑(onePlusX R ^ a) : PowerSeries R) - 1) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_onePlusX_zpow_sub_one a)

theorem subst_onePlusX_zpow_sub_one {τ : Type} {g : MvPowerSeries τ R}
    (hg : PowerSeries.HasSubst g) (a : ℤ) :
    ((↑(onePlusX R ^ a) : PowerSeries R) - 1).subst g =
      ↑(Units.map (substHom hg) (onePlusX R) ^ a) - 1 := by
  rw [← PowerSeries.coe_substAlgHom hg, map_sub, map_one, PowerSeries.coe_substAlgHom,
    subst_onePlusX_zpow hg]

variable (R) in
/-- The multiplicative formal `ℤ`-module `𝔾̂_m` over `R`: law `X + Y + XY`,
`[a](X) = (1 + X)^a - 1` for `a ∈ ℤ`, `(1 + X)^a` taken in the unit group of `R[[X]]`. -/
def multiplicative : _root_.FormalAModule ℤ R where
  law := { toFormalGroup := 𝔾ₘ }
  smul a := ↑(onePlusX R ^ a) - 1
  constantCoeff_smul := constantCoeff_onePlusX_zpow_sub_one
  smul_map_add a := by
    have hG := PowerSeries.HasSubst.of_constantCoeff_zero (𝔾ₘ (R := R)).zero_constantCoeff
    have hs : MvPowerSeries.HasSubst fun i : Fin 2 ↦
        ((↑(onePlusX R ^ a) : PowerSeries R) - 1).subst
          (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦
        PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) _
          (constantCoeff_onePlusX_zpow_sub_one a)
    have hw : Units.map (substHom hG) (onePlusX R) =
        Units.map (substHom (PowerSeries.HasSubst.X (0 : Fin 2))) (onePlusX R) *
        Units.map (substHom (PowerSeries.HasSubst.X (1 : Fin 2))) (onePlusX R) := by
      ext1
      rw [Units.val_mul, val_map_onePlusX, val_map_onePlusX, val_map_onePlusX,
        𝔾ₘ_toPowerSeries]
      ring
    show _ = (𝔾ₘ (R := R)).toPowerSeries.subst _
    rw [subst_onePlusX_zpow_sub_one hG, hw, mul_zpow, Units.val_mul, 𝔾ₘ_toPowerSeries,
      MvPowerSeries.subst_add hs, MvPowerSeries.subst_add hs, MvPowerSeries.subst_mul hs,
      MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs,
      subst_onePlusX_zpow_sub_one (PowerSeries.HasSubst.X 0),
      subst_onePlusX_zpow_sub_one (PowerSeries.HasSubst.X 1)]
    ring
  smul_add a b := by
    have hs : MvPowerSeries.HasSubst ![(↑(onePlusX R ^ a) : PowerSeries R) - 1,
        (↑(onePlusX R ^ b) : PowerSeries R) - 1] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
        fin_cases i
        exacts [constantCoeff_onePlusX_zpow_sub_one a, constantCoeff_onePlusX_zpow_sub_one b]
    show _ = (𝔾ₘ (R := R)).toPowerSeries.subst _
    rw [𝔾ₘ_toPowerSeries, MvPowerSeries.subst_add hs, MvPowerSeries.subst_add hs,
      MvPowerSeries.subst_mul hs, MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs,
      zpow_add, Units.val_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  smul_mul a b := by
    have h : Units.map (substHom (hasSubst_onePlusX_zpow_sub_one (R := R) b)) (onePlusX R) =
        onePlusX R ^ b := by
      ext1
      rw [val_map_onePlusX, add_sub_cancel]
    rw [subst_onePlusX_zpow_sub_one (hasSubst_onePlusX_zpow_sub_one b), h, ← zpow_mul,
      mul_comm]
  smul_one := by rw [zpow_one, val_onePlusX, add_sub_cancel_left]
  coeff_one_smul a := by
    rw [map_sub, coeff_one_onePlusX_zpow, PowerSeries.coeff_one, if_neg one_ne_zero, sub_zero,
      algebraMap_int_eq, eq_intCast]

theorem multiplicative_smul (a : ℤ) :
    (multiplicative R).smul a = ↑(onePlusX R ^ a) - 1 := rfl

end Multiplicative

/-- `𝔾̂_m` over `ℤ`, the multiplicative formal `ℤ`-module `X + Y + XY`, `[a](X) = (1 + X)^a - 1`. -/
def multiplicativeInt : _root_.FormalAModule ℤ ℤ := multiplicative ℤ

section Hom

variable {A : Type*} [CommRing A] {B : Type*} [CommRing B] [Algebra A B]

/-- `[c]_F` is an endomorphism of the formal `A`-module `F` (`A` is commutative). -/
def smulEnd (M : _root_.FormalAModule A B) (c : A) : M.Hom M where
  toPowerSeries := M.smul c
  constantCoeff_eq_zero := M.constantCoeff_smul c
  map_add := M.smul_map_add c
  map_smul a := by rw [← M.smul_mul, ← M.smul_mul, mul_comm]

end Hom

/-- The endomorphism `[2](X) = (1 + X)² - 1 = 2X + X²` of the formal `ℤ`-module `𝔾̂_m` over `ℤ`. -/
def multiplicativeIntTwo : multiplicativeInt.Hom multiplicativeInt := smulEnd _ 2

theorem multiplicativeIntTwo_toPowerSeries :
    multiplicativeIntTwo.toPowerSeries = 2 * PowerSeries.X + PowerSeries.X ^ 2 := by
  show (↑(onePlusX ℤ ^ (2 : ℤ)) : PowerSeries ℤ) - 1 = _
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Units.val_pow_eq_pow_val,
    val_onePlusX]
  ring

section Carlitz

variable (p : ℕ) [Fact p.Prime]

/-- The Frobenius twist `τx = x^p τ` of `𝔽_p(T){τ}` (the one fixed by `DrinfeldModule`). -/
local instance frobAction : MulSemiringAction (Multiplicative ℕ) (RatFunc (ZMod p)) :=
  MulSemiringAction.compHom (RatFunc (ZMod p))
    (powersHom (RatFunc (ZMod p) →+* RatFunc (ZMod p)) (frobenius (RatFunc (ZMod p)) p))

theorem frob_smul (x : RatFunc (ZMod p)) :
    (Multiplicative.ofAdd 1 : Multiplicative ℕ) • x = x ^ p := by
  show (powersHom (RatFunc (ZMod p) →+* RatFunc (ZMod p)) (frobenius (RatFunc (ZMod p)) p))
    (Multiplicative.ofAdd 1) x = x ^ p
  rw [powersHom_apply, toAdd_ofAdd, pow_one, frobenius_def]

variable {p} in
theorem coeff_zero_monomial_mul (n : ℕ) (r : RatFunc (ZMod p))
    (g : SkewPolynomial (RatFunc (ZMod p))) :
    (SkewPolynomial.monomial n r * g).coeff 0 =
      (SkewPolynomial.monomial n r).coeff 0 * g.coeff 0 := by
  induction g using SkewPolynomial.induction with
  | h0 => rw [mul_zero, SkewPolynomial.coeff_zero, mul_zero]
  | ha m s g _ _ ihg =>
    rw [mul_add, SkewPolynomial.coeff_add, SkewPolynomial.coeff_add, ihg, mul_add,
      SkewPolynomial.monomial_mul_monomial, SkewPolynomial.coeff_monomial,
      SkewPolynomial.coeff_monomial, SkewPolynomial.coeff_monomial]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · simp [hm.ne']
    · simp [hn.ne']

variable {p} in
/-- The constant term of a product of twisted polynomials is the product of the constant terms. -/
theorem coeff_zero_mul (f g : SkewPolynomial (RatFunc (ZMod p))) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  induction f using SkewPolynomial.induction with
  | h0 => rw [zero_mul, SkewPolynomial.coeff_zero, zero_mul]
  | ha n r f _ _ ihf =>
    rw [add_mul, SkewPolynomial.coeff_add, SkewPolynomial.coeff_add, ihf, add_mul,
      coeff_zero_monomial_mul]

/-- The constant term `𝔽_p(T){τ} → 𝔽_p(T)`, a ring map. -/
def constTerm : SkewPolynomial (RatFunc (ZMod p)) →+* RatFunc (ZMod p) where
  toFun f := f.coeff 0
  map_one' := SkewPolynomial.coeff_one_zero
  map_mul' := coeff_zero_mul
  map_zero' := SkewPolynomial.coeff_zero 0
  map_add' f g := SkewPolynomial.coeff_add f g 0

/-- `φ_T = T + τ`. -/
def carlitzT : SkewPolynomial (RatFunc (ZMod p)) :=
  SkewPolynomial.CRingHom RatFunc.X + SkewPolynomial.X

theorem commute_carlitzT (c : ZMod p) :
    Commute ((SkewPolynomial.CRingHom.comp RatFunc.C) c) (carlitzT p) := by
  refine Commute.add_right ((Commute.all _ _).map _) ?_
  show SkewPolynomial.C (RatFunc.C c) * SkewPolynomial.X =
    SkewPolynomial.X * SkewPolynomial.monomial 0 (RatFunc.C c)
  rw [SkewPolynomial.C_mul_X_eq_monomial, SkewPolynomial.X_mul_monomial,
    MulSemiringAction.toRingHom_apply, frob_smul, ← map_pow, ZMod.pow_card]

/-- The Carlitz ring map `𝔽_p[T] → 𝔽_p(T){τ}`, `f ↦ f(T + τ)`. -/
def carlitzHom : Polynomial (ZMod p) →+* SkewPolynomial (RatFunc (ZMod p)) :=
  Polynomial.eval₂RingHom' (SkewPolynomial.CRingHom.comp RatFunc.C) (carlitzT p)
    (commute_carlitzT p)

theorem constTerm_comp_carlitzHom :
    (constTerm p).comp (carlitzHom p) = algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) := by
  refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
  · change (Polynomial.eval₂ (SkewPolynomial.CRingHom.comp RatFunc.C) (carlitzT p)
      (Polynomial.C a)).coeff 0 = _
    rw [Polynomial.eval₂_C, RingHom.comp_apply, SkewPolynomial.CRingHom_eq_C,
      SkewPolynomial.coeff_C_zero, RatFunc.algebraMap_C]
  · change (Polynomial.eval₂ (SkewPolynomial.CRingHom.comp RatFunc.C) (carlitzT p)
      Polynomial.X).coeff 0 = _
    rw [Polynomial.eval₂_X, carlitzT, SkewPolynomial.coeff_add, SkewPolynomial.CRingHom_eq_C,
      SkewPolynomial.coeff_C_zero, SkewPolynomial.coeff_X_zero, add_zero, RatFunc.algebraMap_X]

/-- The Carlitz module `φ_T = T + τ` of `𝔽_p[T]` over `𝔽_p(T)`: the rank-one Drinfeld module of
generic characteristic. -/
def carlitz : DrinfeldModule (Polynomial (ZMod p)) (RatFunc (ZMod p)) p where
  toRingHom := carlitzHom p
  injective a b h := RatFunc.algebraMap_injective (ZMod p) (by
    rw [← constTerm_comp_carlitzHom, RingHom.comp_apply, RingHom.comp_apply, h])
  coeff_zero a := by
    rw [← constTerm_comp_carlitzHom]
    rfl
  nontrivial := ⟨Polynomial.X, 1, one_ne_zero, by
    show (Polynomial.eval₂ _ (carlitzT p) Polynomial.X).coeff 1 ≠ 0
    rw [Polynomial.eval₂_X, carlitzT, SkewPolynomial.coeff_add, SkewPolynomial.CRingHom_eq_C,
      SkewPolynomial.coeff_C_ne_zero one_ne_zero, SkewPolynomial.coeff_X_one, zero_add]
    exact one_ne_zero⟩

end Carlitz

/-- The Carlitz module `φ_T = T + τ` of `𝔽₂[T]` over `𝔽₂(T)`. -/
def carlitzTwo : DrinfeldModule (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) 2 := carlitz 2

end HT.Witnesses.RingTheory.FormalGroup.FormalAModule.Basic

