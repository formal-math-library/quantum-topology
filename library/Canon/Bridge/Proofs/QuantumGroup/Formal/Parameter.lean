/-
The parameters of the two presentations of the h-adic quantum group over series in a square root.
-/
import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.Bridge.Proofs.QuantumGroup.Datum
import Canon.Lemmas.QuantumGroup.HadicPBW.SqrtBaseChange
import Canon.Lemmas.QuantumGroup.UhRelations
import Canon.QuantumGroup.UhCore
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.KRatio
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootMaps
import Mathlib.Algebra.CharP.Algebra

/-!
# The parameters of `U_√h` in the two parts of the library

At the parameter `t = X / 2` of `QuantumGroup.UhB` the scalars and series of the relations are
those of `Canon.FormalQuantumGroup` at the scalings `d i`, with `ℏ` the square of the variable.

## Main definitions

* `Bridge.UhFormal.scaling`: the symmetrisers as units of the ground field.

## Main statements

* `Bridge.UhFormal.squareParameter_q`: `q_i` at `ℏ = X ^ 2` is `e^{t X}` to the power `d i`.
* `Bridge.UhFormal.squareParameter_kRatio`: the Cartan series of the two commutators agree.
-/

noncomputable section

open PowerSeries

namespace Bridge.UhFormal

open QuantumGroup (CartanDatum UhSqrt)
open QuantumGroup.UhB (cartanArg cartanSeries)

variable {I : Type*} (k : Type*) [Field k] [CharZero k] [Algebra ℚ k] (C : CartanDatum I)

/-- The symmetrisers of a Cartan datum as scalings of the other part of the library's quantum group. -/
def scaling (i : I) : kˣ := Units.mk0 (C.d i : k) (Nat.cast_ne_zero.2 (C.d_pos i).ne')

omit [Algebra ℚ k] in
/-- The scalings are the symmetrisers. -/
@[simp]
theorem scaling_val (i : I) : (scaling k C i : k) = C.d i := rfl

variable {k}

omit [CharZero k] [Algebra ℚ k] in
/-- The substitution `ℏ ↦ X ^ 2` is the base change of the h-adic quantum group. -/
theorem squareParameter_eq_sqrtHom {A : Type*} [CommRing A] [Algebra k A] (u : A⟦X⟧) :
    Canon.HAdic.squareParameter (k := k) u = QuantumGroup.UhB.sqrtHom (RingHom.id A) u := by
  ext n
  rw [Canon.HAdic.coeff_squareParameter, QuantumGroup.UhB.coeff_sqrtHom, RingHom.id_apply]
  exact if_congr even_iff_two_dvd rfl rfl

omit [Field k] [CharZero k] [Algebra ℚ k] in
/-- An exponential with a multiple of the variable substituted is a rescaled exponential. -/
theorem exp_subst_X_mul_C {A : Type*} [CommRing A] [Algebra ℚ A] (c : A) :
    (exp A).subst (X * PowerSeries.C c) = rescale c (exp A) := by
  rw [rescale_eq_subst, smul_eq_C_mul, mul_comm]

omit [CharZero k] in
/-- The parameter `q` at a constant scalar is the formal exponential. -/
theorem q_C (c : k) :
    QuantumGroup.UhB.q k (PowerSeries.C c) = Canon.QuantumGroup.formalExp c := by
  refine Units.ext ?_
  change (exp k).subst (X * PowerSeries.C c) = rescale c (exp k)
  exact exp_subst_X_mul_C c

omit [CharZero k] in
/-- `q` at `n t` is the `n`th power of `q` at `t`. -/
theorem formalExp_nsmul (c : k) (n : ℕ) :
    Canon.QuantumGroup.formalExp c ^ n = Canon.QuantumGroup.formalExp (n * c) := by
  refine Units.ext ?_
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    change (1 : k⟦X⟧) = rescale 0 (exp k)
    rw [rescale_zero_apply, constantCoeff_exp, map_one]
  | succ n ih =>
    rw [pow_succ, Units.val_mul, ih, Nat.cast_succ, add_mul, one_mul]
    change rescale _ (exp k) * rescale _ (exp k) = rescale _ (exp k)
    rw [exp_mul_exp_eq_exp_add]

variable (k) in
omit [CharZero k] in
/-- The parameter `t = X / 2` of `U_√h` is the image of the constant `1 / 2`. -/
theorem parameter_eq :
    UhSqrt.parameter k =
      X * QuantumGroup.UhB.sqrtHom (RingHom.id k) (PowerSeries.C (algebraMap ℚ k (1 / 2))) := by
  rw [QuantumGroup.UhB.sqrtHom_C, RingHom.id_apply, UhSqrt.parameter]
  ext n
  rw [PowerSeries.coeff_smul, ← commute_X (PowerSeries.C _), coeff_C_mul]
  simp [Algebra.smul_def, one_div]

/-- A multiple of the parameter `t = X / 2` by a symmetriser. -/
theorem d_smul_parameter (i : I) :
    (C.d i • UhSqrt.parameter k) =
      X * QuantumGroup.UhB.sqrtHom (RingHom.id k)
        (PowerSeries.C (Canon.FormalQuantumGroup.half (scaling k C) i)) := by
  rw [parameter_eq, Canon.FormalQuantumGroup.half, scaling_val, ← mul_smul_comm, ← map_nsmul,
    ← map_nsmul, nsmul_eq_mul, mul_comm (C.d i : k)]

/-- The parameter `q_i = e^{ℏ d_i / 2}` at `ℏ = X ^ 2`. -/
theorem squareParameter_q (i : I) :
    Canon.HAdic.squareParameter (k := k)
        (Canon.FormalQuantumGroup.q (scaling k C) i : k⟦X⟧) =
      ((QuantumGroup.UhB.q k (UhSqrt.parameter k) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) := by
  rw [squareParameter_eq_sqrtHom, parameter_eq, ← QuantumGroup.UhB.units_map_sqrtHom_q,
    ← map_pow,
    Units.coe_map, q_C, formalExp_nsmul]
  simp [Canon.FormalQuantumGroup.q, Canon.FormalQuantumGroup.half, mul_comm]

omit [CharZero k] in
/-- The exponential of `X T c` in series over `k[T]`. -/
theorem exp_subst_cartanArg_C (c : k) :
    (exp (Polynomial k)).subst (cartanArg k (PowerSeries.C c)) =
      Canon.FormalQuantumGroup.expSeries (k := k) (c • (Polynomial.X : Polynomial k)) := by
  rw [cartanArg, map_C, mul_assoc, ← map_mul, exp_subst_X_mul_C]
  ext n : 1
  rw [coeff_rescale, coeff_exp, Canon.FormalQuantumGroup.expSeries, coeff_mk, one_div,
    IsScalarTower.algebraMap_apply ℚ k (Polynomial k), Polynomial.smul_eq_C_mul,
    Polynomial.smul_eq_C_mul, mul_comm Polynomial.X (Polynomial.C c), Polynomial.algebraMap_eq,
    mul_comm ((Polynomial.C c * Polynomial.X) ^ n)]

/-- At the constant scalar `d_i / 2` the Cartan series is the other part of the library's
`(K_i - K_i⁻¹) / (q_i - q_i⁻¹)` at the variable `T`. -/
theorem cartanSeries_C_half (i : I) :
    cartanSeries k (PowerSeries.C (Canon.FormalQuantumGroup.half (scaling k C) i)) =
      Canon.FormalQuantumGroup.kRatio (k := k) (scaling k C) i (Polynomial.X : Polynomial k) := by
  refine Canon.FormalQuantumGroup.qDiff_mul_left_cancel (scaling k C) i ?_
  rw [Canon.FormalQuantumGroup.qDiff_mul_kRatio]
  set c := Canon.FormalQuantumGroup.half (scaling k C) i with hc
  have h := QuantumGroup.UhB.map_C_mul_cartanSeries (PowerSeries.C c)
  have e : -cartanArg k (PowerSeries.C c) = cartanArg k (PowerSeries.C (-c)) := by
    simp [cartanArg]
  rw [e, exp_subst_cartanArg_C, exp_subst_cartanArg_C, exp_subst_X_mul_C,
    ← mul_neg, ← map_neg, exp_subst_X_mul_C] at h
  rw [Canon.FormalQuantumGroup.qDiff, Canon.FormalQuantumGroup.kSeries,
    Canon.FormalQuantumGroup.kSeries, ← hc, smul_neg, ← neg_smul]
  exact h

/-- The commutator series at `ℏ = X ^ 2` is the Cartan series at `t = X / 2`. -/
theorem squareParameter_kRatio (i : I) :
    Canon.HAdic.squareParameter (k := k)
        (Canon.FormalQuantumGroup.kRatio (k := k) (scaling k C) i
          (Polynomial.X : Polynomial k)) =
      cartanSeries k (C.d i • UhSqrt.parameter k) := by
  rw [← cartanSeries_C_half, squareParameter_eq_sqrtHom, d_smul_parameter,
    ← QuantumGroup.UhB.sqrtHom_cartanSeries, Polynomial.mapRingHom_id]

end Bridge.UhFormal
