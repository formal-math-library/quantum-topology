/-
The halves of quantum groups and enveloping algebras and their integral forms in the two
parts of the library.
-/
import Canon.KacMoody.CartanMatrix
import Canon.KacMoody.EnvelopingPositive
import Canon.QuantumGroup.LusztigIntegralForm
import Canon.Lemmas.KacMoody.Enveloping
import Canon.Lemmas.KLR.Gamma.Defs
import Canon.Lemmas.QuantumGroup.GabberKac.Main
import Canon.Lemmas.QuantumGroup.LusztigSerre
import Canon.Other.Proofs.QuantumGroup.NegativeHalf
import Canon.Other.Proofs.QuantumGroup.PositiveEnveloping
import Canon.Bridge.Proofs.QuantumGroup.Datum
import Canon.Bridge.Proofs.QuantumGroup.QNumber

/-!
# The halves of quantum groups and enveloping algebras in the two parts of the library

Lusztig's algebra `f`, here the quotient of the free algebra by the radical of the form, is
isomorphic to the algebra presented by the quantum Serre relations in the other part of the library, by the
theorem of Gabber and Kac; the isomorphism matches the integral forms. The positive parts of
the enveloping algebra of a Cartan matrix and their forms over `ℤ` match likewise.

## Main definitions

* `QuantumGroup.LusztigAlgebraB.ofOther`, `QuantumGroup.LusztigAlgebraB.integralFormOfOther`.
* `KacMoody.IsCartanMatrix.toOther`, `KacMoody.EnvelopingPos.ofOther`,
  `KacMoody.U1Plus.ofOther`.
-/

noncomputable section

namespace QuantumGroup

variable {I : Type*} (C : CartanDatum I)

/-- The quantum Serre elements of the two parts of the library agree. -/
theorem otherQuantumSerre_eq {A : Type*} [Ring A] [Algebra (RatFunc ℚ) A] (x : I → A) (i j : I) :
    C.toOther.quantumSerre Canon.qVar x i j =
      qSerre (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ C.d i) (C.serreExp i j)
        (x i) (x j) := by
  simp only [Canon.CartanDatum.quantumSerre, qSerre, otherQBinom_eq]
  rfl

namespace LusztigAlgebraB

/-- The map from the algebra presented by the quantum Serre relations to `f`. -/
def ofOtherHom : Canon.NegativeHalf C.toOther →ₐ[RatFunc ℚ] LusztigAlgebraB C :=
  Canon.NegativeHalf.lift (theta C) fun i j hij => by
    rw [otherQuantumSerre_eq]
    exact qSerre_theta C hij

/-- The value on a generator. -/
@[simp]
theorem ofOtherHom_theta (i : I) : ofOtherHom C (Canon.NegativeHalf.theta i) = theta C i :=
  Canon.NegativeHalf.lift_theta _ _ i

/-- The map from `f` to the algebra presented by the quantum Serre relations, from the theorem
of Gabber and Kac. -/
def toOtherHom : LusztigAlgebraB C →ₐ[RatFunc ℚ] Canon.NegativeHalf C.toOther :=
  (existsUnique_algHom_of_qSerre C (A := Canon.NegativeHalf C.toOther)
    Canon.NegativeHalf.theta fun i j hij => by
      rw [← otherQuantumSerre_eq]
      exact Canon.NegativeHalf.quantumSerre_theta hij).choose

/-- The value on a generator. -/
@[simp]
theorem toOtherHom_theta (i : I) : toOtherHom C (theta C i) = Canon.NegativeHalf.theta i :=
  (existsUnique_algHom_of_qSerre C (A := Canon.NegativeHalf C.toOther)
    Canon.NegativeHalf.theta fun i j hij => by
      rw [← otherQuantumSerre_eq]
      exact Canon.NegativeHalf.quantumSerre_theta hij).choose_spec.1 i

/-- Lusztig's algebra `f` of the two parts of the library. -/
def ofOther : Canon.NegativeHalf C.toOther ≃ₐ[RatFunc ℚ] LusztigAlgebraB C :=
  AlgEquiv.ofAlgHom (ofOtherHom C) (toOtherHom C)
    ((existsUnique_algHom_of_qSerre C (theta C) fun i j hij => qSerre_theta C hij).unique
      (fun i => by simp) fun i => rfl)
    (Canon.NegativeHalf.algHom_ext fun i => by simp)

/-- The value on a generator. -/
@[simp]
theorem ofOther_theta (i : I) : ofOther C (Canon.NegativeHalf.theta i) = theta C i :=
  ofOtherHom_theta C i

/-- The divided powers agree. -/
theorem ofOther_dividedPower (i : I) (n : ℕ) :
    ofOther C (Canon.NegativeHalf.dividedPower i n) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) n := by
  rw [Canon.NegativeHalf.dividedPower, dividedPowerB, Ring.inverse_eq_inv', map_smul, map_pow,
    ofOther_theta, otherQFactorial_eq]
  rfl

/-- A Laurent polynomial at `q` is in `ℤ[q, q⁻¹]`, with the value of the evaluation. -/
theorem coe_laurentEquiv_eq (p : LaurentPolynomial ℤ) :
    ((KLRAlgebra.laurentEquiv p : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) =
      Canon.integralLaurentHom p := by
  rw [KLRAlgebra.coe_laurentEquiv]
  change LaurentPolynomial.eval₂ (algebraMap ℤ (RatFunc ℚ)) _ p =
    LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) _ p
  rw [RingHom.ext_int (algebraMap ℤ (RatFunc ℚ)) (Int.castRingHom (RatFunc ℚ))]
  rfl

/-- The isomorphism takes the integral form to the integral form. -/
theorem ofOther_mem_integralForm_iff (x : Canon.NegativeHalf C.toOther) :
    ofOther C x ∈ integralForm C ↔ x ∈ Canon.NegativeHalf.integralForm C.toOther := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ : ∃ y, ofOther C x = y := ⟨_, rfl⟩
    rw [hy] at hx
    obtain rfl : x = (ofOther C).symm y := by rw [← hy, AlgEquiv.symm_apply_apply]
    clear hy
    induction hx using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨i, n, rfl⟩ := hz
      rw [← ofOther_dividedPower, AlgEquiv.symm_apply_apply]
      exact Canon.NegativeHalf.dividedPower_mem_integralForm i n
    | algebraMap r =>
      obtain ⟨p, rfl⟩ := KLRAlgebra.laurentEquiv.surjective r
      change (ofOther C).symm (algebraMap (RatFunc ℚ) (LusztigAlgebraB C)
        ((KLRAlgebra.laurentEquiv p : laurentSubalgebra ℤ ℚ) : RatFunc ℚ)) ∈ _
      rw [AlgEquiv.commutes, coe_laurentEquiv_eq, ← Canon.NegativeHalf.algebraMap_laurent]
      exact Subalgebra.algebraMap_mem _ p
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨⟨i, n⟩, rfl⟩ := hz
      rw [ofOther_dividedPower]
      exact Algebra.subset_adjoin ⟨i, n, rfl⟩
    | algebraMap p =>
      rw [Canon.NegativeHalf.algebraMap_laurent, AlgEquiv.commutes, ← coe_laurentEquiv_eq]
      exact Subalgebra.algebraMap_mem (integralForm C) (KLRAlgebra.laurentEquiv p)
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

/-- Lusztig's integral forms of the two parts of the library. -/
def integralFormOfOther : Canon.NegativeHalf.integralForm C.toOther ≃+* integralForm C where
  toFun x := ⟨ofOther C x, (ofOther_mem_integralForm_iff C _).2 x.2⟩
  invFun y := ⟨(ofOther C).symm y, (ofOther_mem_integralForm_iff C _).1 (by simp)⟩
  left_inv x := Subtype.ext ((ofOther C).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((ofOther C).apply_symm_apply y.1)
  map_mul' x y := Subtype.ext (map_mul (ofOther C) x.1 y.1)
  map_add' x y := Subtype.ext (map_add (ofOther C) x.1 y.1)

/-- The element underlying the image in the integral form. -/
@[simp]
theorem coe_integralFormOfOther (x : Canon.NegativeHalf.integralForm C.toOther) :
    (integralFormOfOther C x : LusztigAlgebraB C) = ofOther C x :=
  rfl

/-- The isomorphism of integral forms is semilinear over the Laurent polynomials. -/
theorem integralFormOfOther_smul (p : LaurentPolynomial ℤ)
    (x : Canon.NegativeHalf.integralForm C.toOther) :
    integralFormOfOther C (p • x) = KLRAlgebra.laurentEquiv p • integralFormOfOther C x := by
  refine Subtype.ext ?_
  change ofOther C (p • x.1) = _
  rw [Canon.NegativeHalf.laurent_smul_def, map_smul, ← coe_laurentEquiv_eq]
  rfl

/-- An equation `y = q x` in the integral form is the action of `T` in the other part of the library. -/
theorem integralFormOfOther_symm_of_eq_X_smul {x y : integralForm C}
    (hxy : (y : LusztigAlgebraB C) = (RatFunc.X : RatFunc ℚ) • (x : LusztigAlgebraB C)) :
    (integralFormOfOther C).symm y =
      (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • (integralFormOfOther C).symm x := by
  rw [RingEquiv.symm_apply_eq, integralFormOfOther_smul, RingEquiv.apply_symm_apply]
  refine Subtype.ext (hxy.trans ?_)
  change _ = ((KLRAlgebra.laurentEquiv (LaurentPolynomial.T 1) : laurentSubalgebra ℤ ℚ) :
    RatFunc ℚ) • (x : LusztigAlgebraB C)
  rw [KLRAlgebra.coe_laurentEquiv_T, zpow_one]

/-- The divided powers in the integral forms. -/
theorem integralFormOfOther_symm_dividedPower (i : I) (n : ℕ) (x : integralForm C)
    (hx : (x : LusztigAlgebraB C) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n) :
    (integralFormOfOther C).symm x = ⟨Canon.NegativeHalf.dividedPower i n,
      Canon.NegativeHalf.dividedPower_mem_integralForm i n⟩ := by
  rw [RingEquiv.symm_apply_eq]
  exact Subtype.ext (hx.trans (ofOther_dividedPower C i n).symm)

end LusztigAlgebraB

end QuantumGroup

namespace KacMoody

variable {I : Type*}

/-- A Cartan matrix as a generalised Cartan matrix of the other part of the library. -/
@[simps]
def IsCartanMatrix.toOther {a : Matrix I I ℤ} (ha : IsCartanMatrix a) :
    Canon.GeneralizedCartanMatrix I where
  a := a
  a_self := ha.diag
  a_nonpos _ _ hij := ha.nonpos _ _ hij
  a_eq_zero_iff := ha.zero_iff

variable {a : Matrix I I ℤ} (ha : IsCartanMatrix a)

/-- The exponents of the Serre relations agree. -/
theorem IsCartanMatrix.serreExp_eq {i j : I} (hij : i ≠ j) :
    (1 - ha.toOther.a i j).toNat = (-a i j).toNat + 1 := by
  have := ha.nonpos i j hij
  simp only [IsCartanMatrix.toOther_a]
  omega

/-- The Serre element of the other part of the library is a multiple of the Serre sum. -/
theorem IsCartanMatrix.serre_eq_smul_serreSum {A : Type*} [Ring A] [Algebra ℚ A] (x : I → A)
    {i j : I} (hij : i ≠ j) :
    ha.toOther.serre x i j =
      ((-1 : ℚ) ^ ((-a i j).toNat + 1) * (((-a i j).toNat + 1).factorial : ℚ)) •
        serreSum (x i) (x j) ((-a i j).toNat + 1) := by
  rw [Canon.GeneralizedCartanMatrix.serre, ha.serreExp_eq hij, serreSum, Finset.smul_sum,
    ← Finset.sum_range_reflect, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hle : r ≤ (-a i j).toNat + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
  generalize (-a i j).toNat + 1 = n at *
  rw [show n + 1 - 1 - r = n - r by omega, Nat.sub_sub_self hle, dividedPowerB, dividedPowerB,
    smul_mul_assoc, smul_mul_smul_comm, smul_smul, smul_smul, ← Int.cast_smul_eq_zsmul ℚ]
  congr 1
  have h1 : ((-1 : ℚ) ^ n) * (-1 : ℚ) ^ r = (-1 : ℚ) ^ (n - r) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [← pow_add, show r + m + r = 2 * r + m by omega, pow_add, pow_mul, neg_one_sq, one_pow,
      one_mul, Nat.add_sub_cancel_left]
  rw [Nat.choose_symm hle]
  push_cast
  rw [Nat.cast_choose ℚ hle, ← h1]
  field_simp

/-- The map from the positive part of the enveloping algebra of the other part of the library. -/
def EnvelopingPos.ofOtherHom : Canon.PositiveEnvelopingAlgebra ha.toOther →ₐ[ℚ] EnvelopingPos a :=
  Canon.PositiveEnvelopingAlgebra.lift (EnvelopingPos.e a) fun i j hij => by
    rw [ha.serre_eq_smul_serreSum _ hij, EnvelopingPos.serre a hij, smul_zero]

/-- The map to the positive part of the enveloping algebra of the other part of the library. -/
def EnvelopingPos.toOtherHom : EnvelopingPos a →ₐ[ℚ] Canon.PositiveEnvelopingAlgebra ha.toOther :=
  EnvelopingPos.lift (fun i => Canon.PositiveEnvelopingAlgebra.e i) fun i j hij => by
    have h := (ha.serre_eq_smul_serreSum (fun i => Canon.PositiveEnvelopingAlgebra.e i) hij).symm.trans
      (Canon.PositiveEnvelopingAlgebra.serre_e hij)
    exact (smul_eq_zero.1 h).resolve_left
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast Nat.factorial_ne_zero _))

/-- The positive parts of the enveloping algebra in the two parts of the library. -/
def EnvelopingPos.ofOther : Canon.PositiveEnvelopingAlgebra ha.toOther ≃ₐ[ℚ] EnvelopingPos a :=
  AlgEquiv.ofAlgHom (EnvelopingPos.ofOtherHom ha) (EnvelopingPos.toOtherHom ha)
    (EnvelopingPos.hom_ext fun i => by simp [EnvelopingPos.ofOtherHom, EnvelopingPos.toOtherHom])
    (Canon.PositiveEnvelopingAlgebra.algHom_ext fun i => by
      simp [EnvelopingPos.ofOtherHom, EnvelopingPos.toOtherHom])

/-- The divided powers agree. -/
theorem EnvelopingPos.ofOther_dividedPower (i : I) (n : ℕ) :
    EnvelopingPos.ofOther ha (Canon.PositiveEnvelopingAlgebra.dividedPower i n) =
      dividedPowerB (EnvelopingPos.e a i) n := by
  rw [Canon.PositiveEnvelopingAlgebra.dividedPower, map_smul, map_pow]
  simp [EnvelopingPos.ofOther, EnvelopingPos.ofOtherHom, dividedPowerB]

/-- The isomorphism takes the form over `ℤ` to the form over `ℤ`. -/
theorem U1Plus.map_integralForm :
    (Canon.PositiveEnvelopingAlgebra.integralForm ha.toOther).map
      (EnvelopingPos.ofOther ha : Canon.PositiveEnvelopingAlgebra ha.toOther →+*
        EnvelopingPos a) = (U1Plus a).toSubring := by
  rw [Canon.PositiveEnvelopingAlgebra.integralForm, RingHom.map_closure, U1Plus,
    Algebra.adjoin_int]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_range, Prod.exists, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨i, n, rfl⟩, rfl⟩
    exact ⟨i, n, EnvelopingPos.ofOther_dividedPower ha i n⟩
  · rintro ⟨i, n, rfl⟩
    exact ⟨_, ⟨i, n, rfl⟩, EnvelopingPos.ofOther_dividedPower ha i n⟩

/-- The forms over `ℤ` of the positive part in the two parts of the library. -/
def U1Plus.ofOther : Canon.PositiveEnvelopingAlgebra.integralForm ha.toOther ≃+* U1Plus a :=
  ((Canon.PositiveEnvelopingAlgebra.integralForm ha.toOther).equivMapOfInjective _
      (EnvelopingPos.ofOther ha).injective).trans
    (RingEquiv.subringCongr (U1Plus.map_integralForm ha))

/-- The divided powers in the forms over `ℤ`. -/
theorem U1Plus.ofOther_dividedPower (i : I) (n : ℕ) :
    U1Plus.ofOther ha ⟨Canon.PositiveEnvelopingAlgebra.dividedPower i n,
      Canon.PositiveEnvelopingAlgebra.dividedPower_mem_integralForm i n⟩ =
      U1Plus.divPow a i n :=
  Subtype.ext (EnvelopingPos.ofOther_dividedPower ha i n)

end KacMoody
