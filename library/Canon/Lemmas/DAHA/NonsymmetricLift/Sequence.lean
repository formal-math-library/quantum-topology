/-
The representation of the crossed quantum torus on sequences.
-/
import Canon.Lemmas.DAHA.NonsymmetricLift.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic.FieldSimp

/-!
# The representation on sequences

On functions of an integer with values in a field containing the ground ring, `X` multiplies
the value at `n` by `-q ^ (2 n)`, `Y` is the shift `f ↦ (n ↦ -f (n - 1))` and `s` sends `f` to
`n ↦ -f (-n)`.  The invariant vectors are the odd functions.

## Main definitions

* `DAHA.RankOne.seqPoint`: the number `-q ^ (2 n)`.
* `DAHA.RankOne.seqRep`: the representation.
* `DAHA.RankOne.seqEval`: the action of the Laurent polynomials in `X`.
-/

open scoped LaurentPolynomial

namespace DAHA.RankOne

variable {R : Type*} [CommRing R] (F : Type*) [Field F] [Algebra R F] (q : Rˣ)

/-- The eigenvalue `-q ^ (2 n)` of `X` at the integer `n`. -/
def seqPoint (n : ℤ) : Fˣ := -(Units.map (algebraMap R F : R →* F) q) ^ (2 * n)

/-- The point at `-n` is the inverse of the point at `n`. -/
theorem seqPoint_neg (n : ℤ) : seqPoint F q (-n) = (seqPoint F q n)⁻¹ := by
  rw [seqPoint, seqPoint, mul_neg, zpow_neg, inv_neg]

/-- The point at `n - k` is `q ^ (-2 k)` times the point at `n`. -/
theorem seqPoint_sub (n k : ℤ) :
    (seqPoint F q (n - k) : F) =
      algebraMap R F ((q ^ (-2 * k) : Rˣ) : R) * (seqPoint F q n : F) := by
  rw [seqPoint, seqPoint, show 2 * (n - k) = 2 * n + -2 * k by ring, zpow_add, ← map_zpow,
    ← map_zpow, Units.val_neg, Units.val_neg, Units.val_mul, Units.coe_map, Units.coe_map]
  simp [mul_comm]

/-- The representation on sequences. -/
def seqRep : TorusRep R q (ℤ → F) where
  X :=
    { val :=
        { toFun := fun f n => (seqPoint F q n : F) * f n
          map_add' := fun f g => funext fun n => mul_add _ _ _
          map_smul' := fun r f => funext fun n => mul_smul_comm r _ _ }
      inv :=
        { toFun := fun f n => ((seqPoint F q n)⁻¹ : Fˣ) * f n
          map_add' := fun f g => funext fun n => mul_add _ _ _
          map_smul' := fun r f => funext fun n => mul_smul_comm r _ _ }
      val_inv := LinearMap.ext fun f => funext fun n => Units.mul_inv_cancel_left _ _
      inv_val := LinearMap.ext fun f => funext fun n => Units.inv_mul_cancel_left _ _ }
  Y :=
    { val :=
        { toFun := fun f n => -f (n - 1)
          map_add' := fun f g => funext fun n => neg_add _ _
          map_smul' := fun r f => funext fun n => (smul_neg r (f (n - 1))).symm }
      inv :=
        { toFun := fun f n => -f (n + 1)
          map_add' := fun f g => funext fun n => neg_add _ _
          map_smul' := fun r f => funext fun n => (smul_neg r (f (n + 1))).symm }
      val_inv := LinearMap.ext fun f => funext fun n => by simp
      inv_val := LinearMap.ext fun f => funext fun n => by simp }
  s :=
    { toFun := fun f n => -f (-n)
      map_add' := fun f g => funext fun n => neg_add _ _
      map_smul' := fun r f => funext fun n => (smul_neg r (f (-n))).symm }
  s_mul_s := LinearMap.ext fun f => funext fun n => by simp
  X_mul_Y := LinearMap.ext fun f => funext fun n => by
    rw [LinearMap.smul_apply, Pi.smul_apply, Algebra.smul_def]
    simp only [Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk, seqPoint_sub]
    have h : algebraMap R F ((q : R) ^ 2) * algebraMap R F ((q ^ (-2 * (1 : ℤ)) : Rˣ) : R) = 1 := by
      rw [← map_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
      norm_num
    linear_combination (seqPoint F q n : F) * f (n - 1) * h
  s_mul_X := LinearMap.ext fun f => funext fun n => by
    simp [seqPoint_neg]
  s_mul_Y := LinearMap.ext fun f => funext fun n => by
    simp
    ring_nf

/-- The operator `X` multiplies the value at `n` by the point at `n`. -/
theorem seqRep_X_apply (f : ℤ → F) (n : ℤ) :
    ((seqRep F q).X : Module.End R (ℤ → F)) f n = (seqPoint F q n : F) * f n :=
  rfl

/-- The operator `Y` is the negated shift by one. -/
theorem seqRep_Y_apply (f : ℤ → F) (n : ℤ) :
    ((seqRep F q).Y : Module.End R (ℤ → F)) f n = -f (n - 1) :=
  rfl

/-- The involution is the negated reflection of the argument. -/
theorem seqRep_s_apply (f : ℤ → F) (n : ℤ) : (seqRep F q).s f n = -f (-n) :=
  rfl

/-- The monomials act as weighted translations. -/
theorem seqRep_mono_apply (i k : ℤ) (f : ℤ → F) (n : ℤ) :
    (seqRep F q).mono i k f n =
      ((seqPoint F q n ^ i : Fˣ) : F) * ((((-1) ^ k : ℤˣ) : ℤ) : F) * f (n - k) := by
  have hY : ∀ (k : ℤ) (f : ℤ → F) (n : ℤ), (((seqRep F q).Y ^ k : (Module.End R (ℤ → F))ˣ) :
      Module.End R (ℤ → F)) f n = ((((-1) ^ k : ℤˣ) : ℤ) : F) * f (n - k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro f n
      rw [zpow_add_one, Units.val_mul, Module.End.mul_apply, ih, zpow_add_one, seqRep_Y_apply,
        sub_sub]
      simp
    | pred k ih =>
      intro f n
      rw [zpow_sub_one, Units.val_mul, Module.End.mul_apply, ih, zpow_sub_one]
      show _ * -f (n - -(k : ℤ) + 1) = _
      simp
      ring_nf
  have hX : ∀ (i : ℤ) (f : ℤ → F) (n : ℤ), (((seqRep F q).X ^ i : (Module.End R (ℤ → F))ˣ) :
      Module.End R (ℤ → F)) f n = ((seqPoint F q n ^ i : Fˣ) : F) * f n := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro f n
      rw [zpow_add_one, Units.val_mul, Module.End.mul_apply, ih, zpow_add_one, seqRep_X_apply,
        Units.val_mul, mul_assoc]
    | pred i ih =>
      intro f n
      rw [zpow_sub_one, Units.val_mul, Module.End.mul_apply, ih, zpow_sub_one, Units.val_mul,
        mul_assoc]
      rfl
  rw [TorusRep.mono, Units.val_mul, Module.End.mul_apply, hX, hY, mul_assoc]

/-- The symmetrised monomials on sequences. -/
theorem seqRep_symm_apply (i k : ℤ) (f : ℤ → F) (n : ℤ) :
    (seqRep F q).symm i k f n = ((((-1) ^ k : ℤˣ) : ℤ) : F) *
      (((seqPoint F q n ^ i : Fˣ) : F) * f (n - k) +
        ((seqPoint F q n ^ (-i) : Fˣ) : F) * f (n + k)) := by
  rw [TorusRep.symm, LinearMap.add_apply, Pi.add_apply, seqRep_mono_apply, seqRep_mono_apply]
  rw [show ((-1 : ℤˣ) ^ (-k)) = (-1) ^ k by
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ k) with h | h <;> simp [zpow_neg, h]]
  simp
  ring

/-- Multiplication by `q⁴ - 1` on sequences is bijective when `q⁴ ≠ 1` in the field. -/
theorem seqRep_bijective_smul (hq : algebraMap R F ((q : R) ^ 4 - 1) ≠ 0) :
    Function.Bijective fun f : ℤ → F => ((q : R) ^ 4 - 1) • f := by
  refine ⟨fun f g h => funext fun n => mul_left_cancel₀ hq ?_,
    fun g => ⟨fun n => (algebraMap R F ((q : R) ^ 4 - 1))⁻¹ * g n, funext fun n => ?_⟩⟩
  · simpa [Algebra.smul_def] using congrFun h n
  · simp only [Pi.smul_apply, Algebra.smul_def, mul_inv_cancel_left₀ hq]

/-- The action of the Laurent polynomials in `X` on sequences, through their values. -/
noncomputable def seqEval : R[T;T⁻¹] →+* (ℤ → F) :=
  RingHom.pi fun n => LaurentPolynomial.eval₂ (algebraMap R F) (seqPoint F q n)

/-- Evaluation takes the value of a Laurent polynomial at the point of index `n`. -/
theorem seqEval_apply (f : R[T;T⁻¹]) (n : ℤ) :
    seqEval F q f n = LaurentPolynomial.eval₂ (algebraMap R F) (seqPoint F q n) f :=
  rfl

/-- A power of `X` evaluates to that power of the point. -/
theorem seqEval_T (i n : ℤ) :
    seqEval F q (LaurentPolynomial.T i) n = ((seqPoint F q n ^ i : Fˣ) : F) :=
  LaurentPolynomial.eval₂_T _ _ _

/-- A constant evaluates to itself. -/
theorem seqEval_C (r : R) (n : ℤ) : seqEval F q (LaurentPolynomial.C r) n = algebraMap R F r :=
  LaurentPolynomial.eval₂_C _ _ _

/-- Inverting the variable reflects the values. -/
theorem seqEval_invert (f : R[T;T⁻¹]) (n : ℤ) :
    seqEval F q (LaurentPolynomial.invert f) n = seqEval F q f (-n) := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp [map_add, hf, hg]
  | C_mul_T i r =>
    simp [seqEval_T, seqEval_C, seqPoint_neg, zpow_neg]

/-- The substitution `T ↦ u T` of the Laurent polynomials. -/
noncomputable def seqScaleVar (u : Rˣ) : R[T;T⁻¹] →+* R[T;T⁻¹] :=
  LaurentPolynomial.eval₂ LaurentPolynomial.C
    (Units.map (LaurentPolynomial.C : R →+* R[T;T⁻¹]).toMonoidHom u *
      (LaurentPolynomial.isUnit_T 1).unit)

/-- The powers of the unit `T`. -/
theorem val_unit_T_zpow (i : ℤ) :
    (((LaurentPolynomial.isUnit_T (R := R) 1).unit ^ i : (R[T;T⁻¹])ˣ) : R[T;T⁻¹]) =
      LaurentPolynomial.T i := by
  induction i with
  | zero => simp
  | succ i ih => rw [zpow_add_one, Units.val_mul, ih, LaurentPolynomial.T_add]; rfl
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, ih, LaurentPolynomial.T_sub,
      Units.inv_eq_of_mul_eq_one_right (a := LaurentPolynomial.T (-1))]
    rw [IsUnit.unit_spec, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]

/-- The substitution on a term. -/
theorem seqScaleVar_C_mul_T (u : Rˣ) (r : R) (i : ℤ) :
    seqScaleVar u (LaurentPolynomial.C r * LaurentPolynomial.T i) =
      LaurentPolynomial.C (r * ((u ^ i : Rˣ) : R)) * LaurentPolynomial.T i := by
  rw [seqScaleVar, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, mul_zpow,
    ← map_zpow, Units.val_mul, val_unit_T_zpow, map_mul, mul_assoc]
  rfl

/-- Scaling the variable by `q ^ (-2 k)` translates the values by `k`. -/
theorem seqEval_seqScaleVar (f : R[T;T⁻¹]) (n k : ℤ) :
    seqEval F q (seqScaleVar (q ^ (-2 * k)) f) n = seqEval F q f (n - k) := by
  have h : ((RingHom.comp (Pi.evalRingHom (fun _ : ℤ => F) n) (seqEval F q)).comp
      (seqScaleVar (q ^ (-2 * k)))) = (Pi.evalRingHom (fun _ : ℤ => F) (n - k)).comp (seqEval F q) := by
    refine AddMonoidAlgebra.ringHom_ext (fun r => ?_) fun i => ?_
    · change seqEval F q (seqScaleVar (q ^ (-2 * k)) (LaurentPolynomial.C r)) n =
        seqEval F q (LaurentPolynomial.C r) (n - k)
      simp [seqScaleVar, seqEval_C]
    · change seqEval F q (seqScaleVar (q ^ (-2 * k)) (LaurentPolynomial.T i)) n =
        seqEval F q (LaurentPolynomial.T i) (n - k)
      have h1 : Units.map (Pi.evalRingHom (fun _ : ℤ => F) n |>.comp (seqEval F q)).toMonoidHom
          (Units.map (LaurentPolynomial.C : R →+* R[T;T⁻¹]).toMonoidHom (q ^ (-2 * k)) *
            (LaurentPolynomial.isUnit_T 1).unit) = seqPoint F q (n - k) := Units.ext <| by
        have h2 : algebraMap R F ((q ^ (2 * k) : Rˣ) : R) = algebraMap R F (q : R) ^ (2 * k) :=
          (congrArg Units.val (map_zpow (Units.map (algebraMap R F : R →* F)) q (2 * k))).trans
            (Units.val_zpow_eq_zpow_val _ _)
        simp [seqPoint_sub, seqEval_C, seqEval_T, h2]
      rw [seqScaleVar, LaurentPolynomial.eval₂_T, seqEval_T, ← h1, ← map_zpow]
      rfl
  exact RingHom.congr_fun h f

/-- Monomials in `X` and `Y` commute past Laurent polynomials in `X` up to scaling. -/
theorem seqRep_mono_mul (i k : ℤ) (f : R[T;T⁻¹]) (v : ℤ → F) :
    (seqRep F q).mono i k (seqEval F q f * v) =
      seqEval F q (seqScaleVar (q ^ (-2 * k)) f) * (seqRep F q).mono i k v := by
  funext n
  simp only [seqRep_mono_apply, Pi.mul_apply, seqEval_seqScaleVar]
  ring

/-- The involution commutes past Laurent polynomials in `X` up to inverting the variable. -/
theorem seqRep_s_mul (f : R[T;T⁻¹]) (v : ℤ → F) :
    (seqRep F q).s (seqEval F q f * v) =
      seqEval F q (LaurentPolynomial.invert f) * (seqRep F q).s v := by
  funext n
  simp [seqRep_s_apply, seqEval_invert]

end DAHA.RankOne
