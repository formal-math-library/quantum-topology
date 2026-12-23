import Canon.RingTheory.FormalGroup.FormalAModule.Height
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.PowerSeries.Inverse

noncomputable section

open FormalGroup (𝔾ₘ 𝔾ₘ_toPowerSeries)
open CategoryTheory IsLocalRing

namespace HT.Witnesses.RingTheory.FormalGroup.FormalAModule.Height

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

section Functoriality

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

theorem map_onePlusX : Units.map (PowerSeries.map f : PowerSeries R →* PowerSeries S) (onePlusX R) =
    onePlusX S := by
  ext1
  rw [Units.coe_map, val_onePlusX, val_onePlusX]
  simp

theorem map_multiplicative_smul (a : ℤ) :
    PowerSeries.map f ((multiplicative R).smul a) = (multiplicative S).smul a := by
  rw [multiplicative_smul, multiplicative_smul, map_sub, map_one, ← map_onePlusX f, ← map_zpow,
    Units.coe_map]
  rfl

theorem law_map : (multiplicative R).law.toFormalGroup.map f =
    (multiplicative S).law.toFormalGroup := by
  ext1
  change MvPowerSeries.map f (MvPowerSeries.X 0 + MvPowerSeries.X 1 +
    MvPowerSeries.X 0 * MvPowerSeries.X 1) = _
  simp only [map_add, map_mul, MvPowerSeries.map_X]
  rfl

theorem fgl_eq {F G : _root_.FormalGroup.FGL R} (h : F.toFormalGroup = G.toFormalGroup) :
    F = G := by
  rcases F with ⟨F, _⟩
  rcases G with ⟨G, _⟩
  cases h
  rfl

theorem onePlusX_zpow_injective [Nontrivial R] : Function.Injective (onePlusX R ^ · : ℤ → _) := by
  have key (n : ℕ) (hn : onePlusX R ^ (n : ℤ) = 1) : n = 0 := by
    have h := congrArg Units.val hn
    rw [zpow_natCast, Units.val_pow_eq_pow_val, val_onePlusX, Units.val_one,
      ← Polynomial.coe_X, ← Polynomial.coe_one, ← Polynomial.coe_add, ← Polynomial.coe_pow,
      Polynomial.coe_inj] at h
    have hd := congrArg Polynomial.natDegree h
    rwa [add_comm, ← Polynomial.C_1, Polynomial.natDegree_pow_X_add_C,
      Polynomial.natDegree_C] at hd
  intro a b hab
  have h : onePlusX R ^ (a - b) = 1 := by
    simp only at hab
    rw [zpow_sub, hab, mul_inv_cancel]
  rcases Int.eq_nat_or_neg (a - b) with ⟨n, hn | hn⟩
  · rw [hn] at h
    have := key n h
    omega
  · rw [hn, zpow_neg, inv_eq_one] at h
    have := key n h
    omega

end Functoriality

section Scaled

variable {R : Type*} [CommRing R]

/-- The formal group law `X + Y + cXY`. -/
def scaledMulLaw (c : R) : _root_.FormalGroup R where
  toPowerSeries := MvPowerSeries.X 0 + MvPowerSeries.X 1 +
    c • (MvPowerSeries.X 0 * MvPowerSeries.X 1)
  zero_constantCoeff := by simp
  lin_coeff_X := by
    simp [MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial,
      MvPowerSeries.coeff_monomial, Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]
  lin_coeff_Y := by
    simp [MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial,
      MvPowerSeries.coeff_monomial, Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]
  assoc := by
    open MvPowerSeries in
    obtain aux₁ := HasSubst.cons_subst_zero_left
      (f := (X 0 + X 1 + c • (X 0 * X 1) : MvPowerSeries (Fin 2) R)) (0 : Fin 3) 1 2 (by simp)
    open MvPowerSeries in
    obtain aux₂ := HasSubst.cons_subst_zero_right
      (f := (X 0 + X 1 + c • (X 0 * X 1) : MvPowerSeries (Fin 2) R)) (0 : Fin 3) 1 2 (by simp)
    simp_rw [MvPowerSeries.subst_add aux₁, MvPowerSeries.subst_smul aux₁,
      MvPowerSeries.subst_mul aux₁, MvPowerSeries.subst_X aux₁, MvPowerSeries.subst_add aux₂,
      MvPowerSeries.subst_smul aux₂, MvPowerSeries.subst_mul aux₂, MvPowerSeries.subst_X aux₂]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, MvPowerSeries.subst_add .X_X, Fin.isValue,
      MvPowerSeries.subst_X .X_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, MvPowerSeries.subst_mul .X_X, MvPowerSeries.subst_smul .X_X]
    simp only [MvPowerSeries.smul_eq_C_mul]
    ring

theorem scaledMulLaw_toPowerSeries (c : R) : (scaledMulLaw c).toPowerSeries =
    MvPowerSeries.X 0 + MvPowerSeries.X 1 +
      c • (MvPowerSeries.X 0 * MvPowerSeries.X 1) := rfl

instance (c : R) : (scaledMulLaw c).IsComm where
  comm := by
    simp [scaledMulLaw_toPowerSeries, MvPowerSeries.subst_add .X_X,
      MvPowerSeries.subst_mul .X_X, MvPowerSeries.subst_smul .X_X, MvPowerSeries.subst_X .X_X,
      add_comm, mul_comm]

variable (v : Rˣ)

/-- The unit `1 + v⁻¹X` of `R[[X]]`. -/
def onePlusCX : (PowerSeries R)ˣ :=
  IsUnit.unit (PowerSeries.isUnit_iff_constantCoeff
    (φ := (1 + (↑v⁻¹ : R) • PowerSeries.X : PowerSeries R)).mpr
    (by simp))

theorem val_onePlusCX : (onePlusCX v : PowerSeries R) = 1 + (↑v⁻¹ : R) • PowerSeries.X := rfl

theorem constantCoeff_onePlusCX_zpow (a : ℤ) :
    (↑(onePlusCX v ^ a) : PowerSeries R).constantCoeff = 1 := by
  have h : Units.map (PowerSeries.constantCoeff (R := R) : PowerSeries R →* R) (onePlusCX v) =
      1 := Units.ext (by simp [val_onePlusCX])
  have h' := Units.coe_map (PowerSeries.constantCoeff (R := R) : PowerSeries R →* R)
    (onePlusCX v ^ a)
  rw [map_zpow, h, one_zpow, Units.val_one] at h'
  exact h'.symm

theorem coeff_one_onePlusCX_zpow_add_one (a : ℤ) :
    PowerSeries.coeff 1 (↑(onePlusCX v ^ (a + 1)) : PowerSeries R) =
      PowerSeries.coeff 1 (↑(onePlusCX v ^ a) : PowerSeries R) + ↑v⁻¹ := by
  rw [zpow_add_one, Units.val_mul, val_onePlusCX, mul_add, mul_one, map_add, mul_smul_comm,
    PowerSeries.coeff_smul, PowerSeries.coeff_succ_mul_X,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_onePlusCX_zpow, smul_eq_mul,
    mul_one]

theorem coeff_one_onePlusCX_zpow (a : ℤ) :
    PowerSeries.coeff 1 (↑(onePlusCX v ^ a) : PowerSeries R) = a * ↑v⁻¹ := by
  induction a using Int.induction_on with
  | zero => simp
  | succ n ih => rw [coeff_one_onePlusCX_zpow_add_one, ih]; push_cast; ring
  | pred n ih =>
    have h := coeff_one_onePlusCX_zpow_add_one v (-(n : ℤ) - 1)
    rw [sub_add_cancel, ih] at h
    push_cast at h ⊢
    linear_combination -h

theorem val_map_onePlusCX {τ : Type} {g : MvPowerSeries τ R} (hg : PowerSeries.HasSubst g) :
    (↑(Units.map (substHom hg) (onePlusCX v)) : MvPowerSeries τ R) = 1 + (↑v⁻¹ : R) • g := by
  rw [Units.coe_map, val_onePlusCX]
  show PowerSeries.substAlgHom hg (1 + (↑v⁻¹ : R) • PowerSeries.X) = _
  rw [map_add, map_one, map_smul, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hg]

theorem constantCoeff_scaledSmul (a : ℤ) :
    ((v : R) • ((↑(onePlusCX v ^ a) : PowerSeries R) - 1)).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, constantCoeff_onePlusCX_zpow,
    map_one, sub_self, smul_zero]

theorem subst_scaledSmul {τ : Type} {g : MvPowerSeries τ R} (hg : PowerSeries.HasSubst g)
    (a : ℤ) : ((v : R) • ((↑(onePlusCX v ^ a) : PowerSeries R) - 1)).subst g =
      (v : R) • (↑(Units.map (substHom hg) (onePlusCX v) ^ a) - 1) := by
  rw [← PowerSeries.coe_substAlgHom hg, map_smul, map_sub, map_one, ← map_zpow]
  rfl

theorem inv_mul_v : (↑v⁻¹ : R) * v = 1 := v.inv_mul

/-- The formal `ℤ`-module `X + Y + v⁻¹XY`, `[a](X) = v((1 + v⁻¹X)^a - 1)`: `𝔾̂_m` transported
along the coordinate change `X ↦ vX`. -/
def scaledMul : _root_.FormalAModule ℤ R where
  law := { toFormalGroup := scaledMulLaw (↑v⁻¹ : R) }
  smul a := (v : R) • ((↑(onePlusCX v ^ a) : PowerSeries R) - 1)
  constantCoeff_smul := constantCoeff_scaledSmul v
  smul_map_add a := by
    have hG := PowerSeries.HasSubst.of_constantCoeff_zero
      (scaledMulLaw (↑v⁻¹ : R)).zero_constantCoeff
    have hs : MvPowerSeries.HasSubst fun i : Fin 2 ↦
        ((v : R) • ((↑(onePlusCX v ^ a) : PowerSeries R) - 1)).subst
          (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦
        PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) _
          (constantCoeff_scaledSmul v a)
    have hw : Units.map (substHom hG) (onePlusCX v) =
        Units.map (substHom (PowerSeries.HasSubst.X (0 : Fin 2))) (onePlusCX v) *
        Units.map (substHom (PowerSeries.HasSubst.X (1 : Fin 2))) (onePlusCX v) := by
      ext1
      rw [Units.val_mul, val_map_onePlusCX, val_map_onePlusCX, val_map_onePlusCX,
        scaledMulLaw_toPowerSeries]
      simp only [MvPowerSeries.smul_eq_C_mul]
      ring
    show _ = (scaledMulLaw (↑v⁻¹ : R)).toPowerSeries.subst _
    rw [subst_scaledSmul v hG, hw, mul_zpow, Units.val_mul, scaledMulLaw_toPowerSeries,
      MvPowerSeries.subst_add hs, MvPowerSeries.subst_add hs, MvPowerSeries.subst_smul hs,
      MvPowerSeries.subst_mul hs, MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs,
      subst_scaledSmul v (PowerSeries.HasSubst.X 0), subst_scaledSmul v (PowerSeries.HasSubst.X 1)]
    have h1 : MvPowerSeries.C (↑v⁻¹ : R) * MvPowerSeries.C (v : R) =
        (1 : MvPowerSeries (Fin 2) R) := by rw [← map_mul, inv_mul_v, map_one]
    simp only [MvPowerSeries.smul_eq_C_mul]
    generalize (↑(Units.map (substHom (PowerSeries.HasSubst.X (0 : Fin 2))) (onePlusCX v) ^ a) :
      MvPowerSeries (Fin 2) R) = A
    generalize (↑(Units.map (substHom (PowerSeries.HasSubst.X (1 : Fin 2))) (onePlusCX v) ^ a) :
      MvPowerSeries (Fin 2) R) = B
    linear_combination (-(MvPowerSeries.C (v : R)) * (A - 1) * (B - 1)) * h1
  smul_add a b := by
    have hs : MvPowerSeries.HasSubst
        ![(v : R) • ((↑(onePlusCX v ^ a) : PowerSeries R) - 1),
          (v : R) • ((↑(onePlusCX v ^ b) : PowerSeries R) - 1)] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
        fin_cases i
        exacts [constantCoeff_scaledSmul v a, constantCoeff_scaledSmul v b]
    show _ = (scaledMulLaw (↑v⁻¹ : R)).toPowerSeries.subst _
    rw [scaledMulLaw_toPowerSeries, MvPowerSeries.subst_add hs, MvPowerSeries.subst_add hs,
      MvPowerSeries.subst_smul hs, MvPowerSeries.subst_mul hs, MvPowerSeries.subst_X hs,
      MvPowerSeries.subst_X hs, zpow_add, Units.val_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 : PowerSeries.C (↑v⁻¹ : R) * PowerSeries.C (v : R) = (1 : PowerSeries R) := by
      rw [← map_mul, inv_mul_v, map_one]
    simp only [PowerSeries.smul_eq_C_mul]
    generalize (↑(onePlusCX v ^ a) : PowerSeries R) = A
    generalize (↑(onePlusCX v ^ b) : PowerSeries R) = B
    linear_combination (-(PowerSeries.C (v : R)) * (A - 1) * (B - 1)) * h1
  smul_mul a b := by
    have hb := PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_scaledSmul v b)
    have h : Units.map (substHom hb) (onePlusCX v) = onePlusCX v ^ b := by
      ext1
      rw [val_map_onePlusCX, smul_smul, inv_mul_v, one_smul, add_sub_cancel]
    rw [subst_scaledSmul v hb, h, ← zpow_mul, mul_comm]
  smul_one := by
    rw [zpow_one, val_onePlusCX, add_sub_cancel_left, smul_smul, mul_comm, inv_mul_v, one_smul]
  coeff_one_smul a := by
    rw [PowerSeries.coeff_smul, map_sub, coeff_one_onePlusCX_zpow, PowerSeries.coeff_one,
      if_neg one_ne_zero, sub_zero, smul_eq_mul, mul_left_comm, Units.mul_inv, mul_one,
      algebraMap_int_eq, eq_intCast]

theorem scaledMul_smul (a : ℤ) :
    (scaledMul v).smul a = (v : R) • ((↑(onePlusCX v ^ a) : PowerSeries R) - 1) := rfl

/-- The coordinate change `α(X) = vX`, an isomorphism `𝔾̂_m → X + Y + v⁻¹XY`. -/
def scaleIso : _root_.FormalGroup.Iso (𝔾ₘ (R := R)) (scaledMulLaw (↑v⁻¹ : R)) :=
  have hs (c : R) {σ : Type} {g : MvPowerSeries σ R} (hg : PowerSeries.HasSubst g) :
      (c • PowerSeries.X : PowerSeries R).subst g = c • g := by
    rw [PowerSeries.subst_smul hg, PowerSeries.subst_X hg]
  have hX (c : R) : MvPowerSeries.HasSubst fun i : Fin 2 ↦
      c • (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) :=
    MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun i ↦ PowerSeries.HasSubst.smul_X _ i
  have hf (c : R) : (fun i : Fin 2 ↦ (c • PowerSeries.X : PowerSeries R).subst
      (MvPowerSeries.X i : MvPowerSeries (Fin 2) R)) = fun i ↦ c • MvPowerSeries.X i :=
    funext fun i ↦ hs _ (PowerSeries.HasSubst.X i)
  have h1 : MvPowerSeries.C (↑v⁻¹ : R) * MvPowerSeries.C (v : R) =
      (1 : MvPowerSeries (Fin 2) R) := by rw [← map_mul, inv_mul_v, map_one]
  { hom := (v : R) • PowerSeries.X
    inv := (↑v⁻¹ : R) • PowerSeries.X
    constantCoeff_hom := by simp
    constantCoeff_inv := by simp
    inv_subst_hom := by
      rw [hs _ (PowerSeries.HasSubst.smul_X' _), smul_smul, inv_mul_v, one_smul]
    hom_subst_inv := by
      rw [hs _ (PowerSeries.HasSubst.smul_X' _), smul_smul, Units.mul_inv, one_smul]
    map_hom := by
      rw [hf, hs _ (PowerSeries.HasSubst.of_constantCoeff_zero (𝔾ₘ (R := R)).zero_constantCoeff),
        𝔾ₘ_toPowerSeries, scaledMulLaw_toPowerSeries, MvPowerSeries.subst_add (hX _),
        MvPowerSeries.subst_add (hX _), MvPowerSeries.subst_smul (hX _),
        MvPowerSeries.subst_mul (hX _), MvPowerSeries.subst_X (hX _), MvPowerSeries.subst_X (hX _)]
      simp only [MvPowerSeries.smul_eq_C_mul]
      linear_combination (-(MvPowerSeries.C (v : R)) * MvPowerSeries.X 0 *
        MvPowerSeries.X 1) * h1
    map_inv := by
      rw [hf, hs _ (PowerSeries.HasSubst.of_constantCoeff_zero
          (scaledMulLaw (↑v⁻¹ : R)).zero_constantCoeff),
        𝔾ₘ_toPowerSeries, scaledMulLaw_toPowerSeries, MvPowerSeries.subst_add (hX _),
        MvPowerSeries.subst_add (hX _), MvPowerSeries.subst_mul (hX _),
        MvPowerSeries.subst_X (hX _), MvPowerSeries.subst_X (hX _)]
      simp only [MvPowerSeries.smul_eq_C_mul]
      ring }

variable {S : Type*} [CommRing S] (f : R →+* S)

theorem scaledMulLaw_map (hv : f v = 1) :
    (scaledMulLaw (↑v⁻¹ : R)).map f = (multiplicative S).law.toFormalGroup := by
  have hv' : f (↑v⁻¹ : R) = 1 := by
    calc f ↑v⁻¹ = f v * f ↑v⁻¹ := by rw [hv, one_mul]
      _ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  ext1
  change MvPowerSeries.map f (MvPowerSeries.X 0 + MvPowerSeries.X 1 +
    (↑v⁻¹ : R) • (MvPowerSeries.X 0 * MvPowerSeries.X 1)) = _
  simp only [MvPowerSeries.smul_eq_C_mul, map_add, map_mul, MvPowerSeries.map_X,
    MvPowerSeries.map_C, hv', map_one, one_mul]
  rfl

theorem map_scaledMul_smul (hv : f v = 1) (a : ℤ) :
    PowerSeries.map f ((scaledMul v).smul a) = (multiplicative S).smul a := by
  have hv' : f (↑v⁻¹ : R) = 1 := by
    calc f ↑v⁻¹ = f v * f ↑v⁻¹ := by rw [hv, one_mul]
      _ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have hu : Units.map (PowerSeries.map f : PowerSeries R →* PowerSeries S) (onePlusCX v) =
      onePlusX S := by
    ext1
    rw [Units.coe_map, val_onePlusCX, val_onePlusX]
    simp [PowerSeries.smul_eq_C_mul, hv']
  rw [scaledMul_smul, multiplicative_smul, PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.map_C,
    hv, map_one, one_mul, map_sub, map_one, ← hu, ← map_zpow, Units.coe_map]
  rfl

end Scaled

section Lift

variable (p : ℕ) [Fact p.Prime]

/-- `𝔾̂_m` over `ℤ_p` is a lift of `𝔾̂_m` over `𝔽_p = ℤ_p/(p)`. -/
def multiplicativeLift : (multiplicative (ResidueField ℤ_[p])).Lift ℤ_[p] where
  toFormalAModule := multiplicative ℤ_[p]
  reduction := fgl_eq <| by
    change (multiplicative _).law.toFormalGroup.map (RingHom.id _) =
      (multiplicative ℤ_[p]).law.toFormalGroup.map (residue ℤ_[p])
    rw [law_map, law_map]
  map_smul_residue a := map_multiplicative_smul _ a

theorem p_mem_maximalIdeal : (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] := by
  rw [PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.mem_span_singleton_self _

/-- The unit `1 + p` of `ℤ_p`. -/
def onePlusP : ℤ_[p]ˣ :=
  (IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-(p : ℤ_[p]))
    ((mem_maximalIdeal _).1 (neg_mem (p_mem_maximalIdeal p)))).unit

theorem residue_onePlusP : residue ℤ_[p] (onePlusP p) = 1 := by
  change residue ℤ_[p] (1 - -(p : ℤ_[p])) = 1
  rw [map_sub, map_one, (residue_eq_zero_iff _).2 (neg_mem (p_mem_maximalIdeal p)), sub_zero]

/-- A second lift of `𝔾̂_m` over `𝔽_p` to `ℤ_p`: the law `X + Y + (1 + p)⁻¹XY`,
`[a](X) = (1 + p)((1 + (1 + p)⁻¹X)^a - 1)`. -/
def scaledLift : (multiplicative (ResidueField ℤ_[p])).Lift ℤ_[p] where
  toFormalAModule := scaledMul (onePlusP p)
  reduction := fgl_eq <| by
    change (multiplicative _).law.toFormalGroup.map (RingHom.id _) =
      (scaledMulLaw (↑(onePlusP p)⁻¹ : ℤ_[p])).map (residue ℤ_[p])
    rw [law_map, scaledMulLaw_map _ _ (residue_onePlusP p)]
  map_smul_residue a := map_scaledMul_smul _ _ (residue_onePlusP p) a

/-- The `*`-isomorphism `α(X) = (1 + p)X` from the lift `𝔾̂_m` to the lift `scaledLift p`:
`α ≡ X mod p`, `α ∘ [a] = [a] ∘ α`; it is not strict (`α'(0) = 1 + p ≠ 1`). -/
def scaleStarIso : (multiplicativeLift p).StarIso (scaledLift p) where
  iso := scaleIso (onePlusP p)
  i_eq := rfl
  map_residue := by
    change PowerSeries.map (residue ℤ_[p]) ((onePlusP p : ℤ_[p]) • PowerSeries.X) = _
    rw [PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.map_C, residue_onePlusP, map_one,
      one_mul, PowerSeries.map_X]
  map_smul a := by
    have hX : PowerSeries.HasSubst ((onePlusP p : ℤ_[p]) • PowerSeries.X : PowerSeries ℤ_[p]) :=
      PowerSeries.HasSubst.smul_X' _
    have ha := PowerSeries.HasSubst.of_constantCoeff_zero
      (constantCoeff_onePlusX_zpow_sub_one (R := ℤ_[p]) a)
    have hu : Units.map (substHom hX) (onePlusCX (onePlusP p)) = onePlusX ℤ_[p] := by
      ext1
      rw [val_map_onePlusCX, smul_smul, inv_mul_v, one_smul, val_onePlusX]
    change ((onePlusP p : ℤ_[p]) • PowerSeries.X).subst ((multiplicative ℤ_[p]).smul a) =
      ((scaledMul (onePlusP p)).smul a).subst ((onePlusP p : ℤ_[p]) • PowerSeries.X)
    rw [scaledMul_smul, subst_scaledSmul _ hX, hu, multiplicative_smul,
      PowerSeries.subst_smul ha, PowerSeries.subst_X ha]

/-- The `*`-isomorphism `scaleStarIso p` is not strict. -/
theorem not_isStrict_scaleStarIso : ¬ (scaleStarIso p).IsStrict := by
  intro h
  change PowerSeries.coeff 1 ((onePlusP p : ℤ_[p]) • PowerSeries.X) = 1 at h
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_one_X, smul_eq_mul, mul_one] at h
  change (1 - -(p : ℤ_[p])) = 1 at h
  rw [sub_neg_eq_add, add_eq_left, Nat.cast_eq_zero] at h
  exact (Fact.out : p.Prime).ne_zero h

end Lift

section CharPoly

variable (p : ℕ) [hp : Fact p.Prime]

local notation "kc" => AlgebraicClosure (ZMod p)

/-- The action `b ↦ [b](X) = (1 + X)^b - 1` of `ℤ` on `𝔾̂_m` over `𝔽_p^c`. -/
abbrev mulAction : ℤ → PowerSeries kc := (multiplicative kc).smul

theorem mulAction_natCast_prime : mulAction p p = PowerSeries.X ^ p := by
  have : CharP (PowerSeries kc) p :=
    charP_of_injective_algebraMap (PowerSeries.C_injective (R := kc)) p
  rw [mulAction, multiplicative_smul, zpow_natCast, Units.val_pow_eq_pow_val, val_onePlusX,
    add_pow_char, one_pow, add_sub_cancel_left]

/-- `[b]` commutes with the Frobenius `X^p` of `𝔾̂_m` over `𝔽_p`. -/
theorem mulAction_comm (b : ℤ) :
    (mulAction p b).subst (PowerSeries.X ^ p : PowerSeries kc) =
      (PowerSeries.X ^ p : PowerSeries kc).subst (mulAction p b) := by
  have : CharP (PowerSeries kc) p :=
    charP_of_injective_algebraMap (PowerSeries.C_injective (R := kc)) p
  have hX : PowerSeries.HasSubst (PowerSeries.X ^ p : PowerSeries kc) :=
    PowerSeries.HasSubst.X_pow hp.out.ne_zero
  have hu : Units.map (substHom hX) (onePlusX kc) = onePlusX kc ^ p := by
    ext1
    rw [val_map_onePlusX, Units.val_pow_eq_pow_val, val_onePlusX, add_pow_char, one_pow]
  rw [mulAction, multiplicative_smul, subst_onePlusX_zpow_sub_one hX, hu,
    ← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero
      (constantCoeff_onePlusX_zpow_sub_one b)), map_pow, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero
      (constantCoeff_onePlusX_zpow_sub_one b)), sub_pow_char, one_pow, ← Units.val_pow_eq_pow_val,
    ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

/-- The characteristic `ℤ`-polynomial `Ψ(x) = x - p` of the height-one formal group `𝔾̂_m`
over `𝔽_p`: `A = A_f = ℤ` acts by `[b](X) = (1 + X)^b - 1` over `𝔽_p^c`, the Frobenius is
`φ = X^p = [p]`, and `Ψ(φ) = [-p] +_𝔾 φ = 0`; no monic constant kills `φ`. -/
def multiplicativeCharAPolynomial :
    (multiplicative (ZMod p)).CharAPolynomial kc ℤ (Int.castRingHom (ZMod p)) where
  ι := mulAction p
  ι_injective a b hab := by
    have h : onePlusX kc ^ a = onePlusX kc ^ b := Units.ext (sub_left_injective hab)
    exact onePlusX_zpow_injective h
  constantCoeff_ι := (multiplicative kc).constantCoeff_smul
  ι_map_add b := by
    rw [law_map]
    exact (multiplicative kc).smul_map_add b
  ι_add b c := by
    rw [law_map]
    exact (multiplicative kc).smul_add b c
  ι_mul := (multiplicative kc).smul_mul
  ι_algebraMap a := by
    rw [map_multiplicative_smul]
    rfl
  ι_comm b := by
    rw [Nat.card_zmod]
    exact mulAction_comm p b
  coeff_one_ι b := by
    rw [(multiplicative kc).coeff_one_smul]
    simp
  ι_mem b := by
    refine ⟨1, by rw [(multiplicative (ZMod p)).smul_one]; exact PowerSeries.X_ne_zero,
      Polynomial.C b, ?_⟩
    rw [(multiplicative (ZMod p)).smul_one, PowerSeries.map_X,
      PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero'
        ((multiplicative kc).constantCoeff_smul b)),
      _root_.FormalAModule.frobeniusPolyEval, Polynomial.natDegree_C, law_map]
    simp only [zero_add, List.range_one, List.foldr_cons, List.foldr_nil, Polynomial.coeff_C_zero,
      pow_zero, pow_one, PowerSeries.X_subst, map_multiplicative_smul]
    exact (_root_.FormalGroup.add_zero _ (PowerSeries.HasSubst.of_constantCoeff_zero'
      ((multiplicative kc).constantCoeff_smul b))).symm
  maximal x h0 _ hcomm _ := by
    have : CharP kc p := charP_of_injective_algebraMap (algebraMap (ZMod p) kc).injective p
    have hX : PowerSeries.HasSubst (PowerSeries.X ^ p : PowerSeries kc) :=
      PowerSeries.HasSubst.X_pow hp.out.ne_zero
    rw [Nat.card_zmod] at hcomm
    obtain ⟨y, rfl⟩ := PowerSeries.X_dvd_iff.mpr h0
    have h1 := congrArg (PowerSeries.coeff p) hcomm
    rw [PowerSeries.subst_mul hX, PowerSeries.subst_X hX,
      PowerSeries.subst_pow (PowerSeries.HasSubst.of_constantCoeff_zero' h0),
      PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' h0), mul_pow,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', if_pos le_rfl, if_pos le_rfl,
      Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_subst_X_pow hp.out.ne_zero, map_pow, Algebra.algebraMap_self,
      RingHom.id_apply] at h1
    have hbot : PowerSeries.constantCoeff y ∈ (⊥ : Subfield kc) :=
      (Subfield.mem_bot_iff_pow_eq_self kc p).2 h1.symm
    rw [← ZMod.fieldRange_castHom_eq_bot p] at hbot
    obtain ⟨a, ha⟩ := hbot
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective a
    refine ⟨b, ?_⟩
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, ← ha,
      eq_intCast, map_intCast, map_intCast]
  poly := Polynomial.X - Polynomial.C (p : ℤ)
  monic := Polynomial.monic_X_sub_C _
  eval_eq_zero := by
    rw [_root_.FormalAModule.frobeniusPolyEval, law_map, Polynomial.natDegree_X_sub_C]
    rw [show List.range (1 + 1) = [0, 1] from rfl]
    simp only [List.foldr_cons, List.foldr_nil, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
      Polynomial.coeff_X_one, Polynomial.coeff_C, one_ne_zero, if_false, if_true, zero_sub,
      sub_zero, pow_zero, pow_one, Nat.card_zmod]
    have hX : PowerSeries.HasSubst (PowerSeries.X ^ p : PowerSeries kc) :=
      PowerSeries.HasSubst.X_pow hp.out.ne_zero
    have hs : MvPowerSeries.HasSubst ![(PowerSeries.X ^ p : PowerSeries kc), 0] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
        fin_cases i <;> simp [hp.out.ne_zero]; exact PowerSeries.constantCoeff_X
    have h0 : MvPowerSeries.subst ![(PowerSeries.X ^ p : PowerSeries kc), 0]
        (multiplicative kc).law.toFormalGroup.toPowerSeries = PowerSeries.X ^ p := by
      change MvPowerSeries.subst _ (𝔾ₘ (R := kc)).toPowerSeries = _
      rw [𝔾ₘ_toPowerSeries, MvPowerSeries.subst_add hs, MvPowerSeries.subst_add hs,
        MvPowerSeries.subst_mul hs, MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs]
      simp
    rw [show mulAction p 1 = PowerSeries.X from (multiplicative kc).smul_one,
      PowerSeries.subst_X hX, h0, PowerSeries.X_subst,
      ← mulAction_natCast_prime]
    rw [← (multiplicative kc).smul_add, neg_add_cancel, multiplicative_smul, zpow_zero,
      Units.val_one, sub_self]
  natDegree_le P hP hev := by
    rw [Polynomial.natDegree_X_sub_C]
    by_contra hd
    have h1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP (by omega)
    rw [h1, _root_.FormalAModule.frobeniusPolyEval] at hev
    simp only [Polynomial.natDegree_one, zero_add, List.range_one, List.foldr_cons,
      List.foldr_nil, Polynomial.coeff_one_zero, pow_zero, pow_one, PowerSeries.X_subst,
      show mulAction p 1 = PowerSeries.X from (multiplicative kc).smul_one] at hev
    exact PowerSeries.X_ne_zero ((_root_.FormalGroup.Xzero_eq_X _).symm.trans hev)

end CharPoly

section Three

/-- Hazewinkel §22.4 (lifts): `𝔾̂_m` over `ℤ_3` (`X + Y + XY`, `[a](X) = (1 + X)^a - 1`) is a lift
of `𝔾̂_m` over `𝔽_3 = ℤ_3/(3)`; here `A = ℤ`. -/
def multiplicativeLiftThree : (multiplicative (ResidueField ℤ_[3])).Lift ℤ_[3] :=
  multiplicativeLift 3

/-- Hazewinkel §22.4 (`*`-isomorphisms): `α(X) = 4X` from the lift `𝔾̂_m` of `𝔾̂_m / 𝔽_3` to `ℤ_3`
to the lift `X + Y + 4⁻¹XY`; `α ≡ X mod 3`, `A`-linear, not strict. -/
def scaleStarIsoThree : (multiplicativeLift 3).StarIso (scaledLift 3) :=
  scaleStarIso 3

/-- Hazewinkel §24.5: the characteristic polynomial `Ψ(x) = x - 3` of the height-one formal
`ℤ`-module `𝔾̂_m` over `𝔽_3` (Frobenius `φ = X^3 = [3]`), with `A_f = ℤ` acting over `𝔽_3^c`. -/
def multiplicativeCharAPolynomialThree :
    (multiplicative (ZMod 3)).CharAPolynomial (AlgebraicClosure (ZMod 3)) ℤ
      (Int.castRingHom (ZMod 3)) :=
  multiplicativeCharAPolynomial 3

theorem multiplicativeCharAPolynomialThree_poly :
    multiplicativeCharAPolynomialThree.poly = Polynomial.X - Polynomial.C 3 := rfl

end Three

end HT.Witnesses.RingTheory.FormalGroup.FormalAModule.Height
