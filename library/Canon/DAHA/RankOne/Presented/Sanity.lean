import Canon.DAHA.RankOne.CrossedProduct
import Canon.DAHA.RankOne.Operators
import Canon.DAHA.RankOne.Presented
import Canon.Lemmas.DAHA.RankOne.Embedding
import Canon.Lemmas.DAHA.RankOneDeformation.Presented
import Canon.Skein.PeripheralAction.Sanity
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the algebra of type A₁ by generators and relations

* It has the character `T ↦ t`, `X ↦ t⁻¹`, `Y ↦ t` at `q = t²`, and none at `t = 1`, `q = 4`.
* At `t = 1` it maps to the crossed product of the quantum torus with its inversion; so the
  torus embeds, `T` is an involution other than `1`, and `X`, `Y` do not commute.
* The symmetrizer is an idempotent on which `T` acts by `t`; the change of coefficients fixes the
  names of the generators.
* The annihilator of the unit under the regular action is zero, and that of a vector in the zero
  module is all of the symmetric part; membership of `e w e` says `ρ w m = 0`, so no choice of `w`
  matters; that of the empty link of the unknot has the longitude plus `A² + A⁻²` and not the
  meridian.
* At `q ↦ q⁻²` it is the algebra of type A₁ with `(T - t⁻¹) (T + t) = 0` and `X Y = q² T⁻² Y X`,
  by inverting the three generators; and its spherical subalgebra at `t = 1` is that of the
  deformed algebra at trivial parameters, commutative at `A = ±1` and not at `A = 2`; at `q = 1`
  the spherical algebra is commutative for every `t`.
-/

noncomputable section

namespace PresentedSanity

open Skein DAHA.RankOne.Cherednik
open DAHA.RankOne (Letter Cherednik CrossedProduct)

variable {R : Type*} [CommRing R]

theorem detForm_apply (a b : ℤ × ℤ) : detForm a b = a.1 * b.2 - a.2 * b.1 := rfl

/-- The values of a character on the generators. -/
def charValue (t : Rˣ) : Letter → R
  | .T => t
  | .X false => (t⁻¹ : Rˣ)
  | .X true => t
  | .Y false => t
  | .Y true => (t⁻¹ : Rˣ)

/-- The character `T ↦ t`, `X ↦ t⁻¹`, `Y ↦ t` at `q = t²`. -/
def character (t : Rˣ) : Cherednik R (t ^ 2) t →ₐ[R] R :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (charValue t), by
    intro a b h
    induction h <;> simp [charValue, pow_two]⟩

theorem character_gen (t : Rˣ) (a : Letter) :
    character t (gen (t ^ 2) t a) = charValue t a :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem exists_character :
    ∃ f : Cherednik ℚ (Units.mk0 4 (by norm_num)) (Units.mk0 2 two_ne_zero) →ₐ[ℚ] ℚ,
      f (gen _ _ .T) = 2 ∧ f (gen _ _ (.X false)) = 1 / 2 ∧ f (gen _ _ (.Y false)) = 2 := by
  rw [show (Units.mk0 4 (by norm_num) : ℚˣ) = Units.mk0 2 two_ne_zero ^ 2 from
    Units.ext (by norm_num)]
  exact ⟨character _, by simp [character_gen, charValue]⟩

theorem not_exists_character :
    IsEmpty (Cherednik ℚ (Units.mk0 4 (by norm_num)) 1 →ₐ[ℚ] ℚ) := by
  refine ⟨fun f => ?_⟩
  have hq := congrArg f (mk_rel (Units.mk0 4 (by norm_num) : ℚˣ) 1 Rel.commutator)
  have h1 := congrArg f (mk_rel (Units.mk0 4 (by norm_num) : ℚˣ) 1 Rel.quadratic)
  have hX := congrArg f (mk_rel (Units.mk0 4 (by norm_num) : ℚˣ) 1 Rel.X_mul_Xinv)
  have hY := congrArg f (mk_rel (Units.mk0 4 (by norm_num) : ℚˣ) 1 Rel.Y_mul_Yinv)
  simp only [map_mul, map_sub, map_add, map_one, map_zero, AlgHom.commutes, inv_one, Units.val_one,
    Algebra.algebraMap_self, RingHom.id_apply, Units.val_mk0] at hq h1 hX hY
  have : (1 : ℚ) = 4 := by
    linear_combination hq - (f (mk _ 1 (letter (.Y true))) * f (mk _ 1 (letter (.X true))) *
      f (mk _ 1 (letter (.Y false))) * f (mk _ 1 (letter (.X false)))) * h1 -
      (f (mk _ 1 (letter (.X false))) * f (mk _ 1 (letter (.X true)))) * hY - hX
  norm_num at this

/-- The last relation in the form `X Y = q⁻¹ Y X T²`. -/
theorem X_mul_Y (q t : Rˣ) : gen q t (.X false) * gen q t (.Y false) =
    ((q⁻¹ : Rˣ) : R) • (gen q t (.Y false) * gen q t (.X false) * (gen q t .T * gen q t .T)) := by
  have h : (((unitX q t * unitY q t)⁻¹ : (Cherednik R q t)ˣ) : Cherednik R q t) *
      (gen q t (.Y false) * gen q t (.X false) * (gen q t .T * gen q t .T)) =
        algebraMap R (Cherednik R q t) q := by
    simpa [gen, unitX, unitY, mul_assoc] using mk_rel q t Rel.commutator
  rw [Units.inv_mul_eq_iff_eq_mul] at h
  rw [h, ← Algebra.commutes, ← Algebra.smul_def, smul_smul, Units.inv_mul, one_smul]
  rfl

/-- `T` is invertible with inverse `T - (t - t⁻¹)`. -/
theorem T_mul_sub (q t : Rˣ) :
    gen q t .T * (gen q t .T - algebraMap R _ ((t : R) - ↑t⁻¹)) = 1 := by
  have h := mk_rel q t Rel.quadratic
  simp only [map_mul, map_sub, map_add, map_zero, AlgHom.commutes, sub_mul, mul_add] at h
  rw [← map_mul (algebraMap R (Cherednik R q t)), Units.mul_inv, map_one] at h
  rw [gen, map_sub, mul_sub, mul_sub, ← Algebra.commutes (t : R), ← sub_eq_zero, ← h]
  abel

theorem T_mul_symmetrizer (q t : Rˣ) (h : IsUnit ((t : R) + ↑t⁻¹)) :
    gen q t .T * symmetrizer q t h = (t : R) • symmetrizer q t h := by
  rw [symmetrizer, mul_smul_comm, smul_comm (t : R)]
  congr 1
  have e := T_mul_sub q t
  rw [mul_sub, sub_eq_iff_eq_add'] at e
  rw [mul_add, e, Algebra.smul_def, mul_add, ← map_mul, Units.mul_inv, map_one, map_sub, mul_sub,
    Algebra.commutes]
  abel

theorem symmetrizer_mul_self (q t : Rˣ) (h : IsUnit ((t : R) + ↑t⁻¹)) :
    symmetrizer q t h * symmetrizer q t h = symmetrizer q t h := by
  conv_lhs => arg 1; rw [symmetrizer]
  rw [smul_mul_assoc, add_mul, T_mul_symmetrizer, ← Algebra.smul_def, ← add_smul, smul_smul,
    IsUnit.val_inv_mul, one_smul]

theorem symmetrizer_mem_spherical (q t : Rˣ) (h : IsUnit ((t : R) + ↑t⁻¹)) :
    symmetrizer q t h ∈ spherical q t h :=
  ⟨1, by rw [mul_one, symmetrizer_mul_self]⟩

theorem symmetrizer_mul_of_mem (q t : Rˣ) (h : IsUnit ((t : R) + ↑t⁻¹)) {x : Cherednik R q t}
    (hx : x ∈ spherical q t h) : symmetrizer q t h * x = x ∧ x * symmetrizer q t h = x := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨by rw [← mul_assoc, ← mul_assoc, symmetrizer_mul_self],
    by rw [mul_assoc, symmetrizer_mul_self]⟩

/-- All of `e H e` lies in the spherical algebra. -/
theorem symmetrizer_mul_mul_mem (q t : Rˣ) (h : IsUnit ((t : R) + ↑t⁻¹)) (a : Cherednik R q t) :
    symmetrizer q t h * a * symmetrizer q t h ∈ spherical q t h :=
  ⟨a, rfl⟩

/-- At `t = 1` the spherical algebra is that of the symmetric elements of the torus between two
idempotents, on which the annihilator is cut out. -/
theorem spherical_eq_symmetric (A : ℂˣ) (h : IsUnit (((1 : ℂˣ) : ℂ) + ↑(1 : ℂˣ)⁻¹))
    {a : Cherednik ℂ (A ^ 2) 1} (ha : a ∈ spherical (A ^ 2) 1 h) :
    ∃ w : QuantumTorus.symmetricSubalgebra A detForm,
      a = symmetrizer (A ^ 2) 1 h * Cherednik.ofTorus A w * symmetrizer (A ^ 2) 1 h := by
  obtain ⟨b, rfl⟩ := ha
  refine ⟨_, eq_symmetrizer_mul_ofTorus_mul A h ?_⟩
  have he := symmetrizer_mul_self (A ^ 2) (1 : ℂˣ) h
  simp only [← mul_assoc, he]
  rw [mul_assoc _ (symmetrizer (A ^ 2) 1 h) (symmetrizer (A ^ 2) 1 h), he]

section PolynomialRepresentation

open LaurentPolynomial

variable (t : Rˣ)

/-- The values `T (X ^ n)`, `n ≥ 0`, of the Demazure–Lusztig operator, by `T 1 = t` and the rule
`T X = X⁻¹ (T - (t - t⁻¹))`. -/
def positiveValue : ℕ → R[T;T⁻¹]
  | 0 => C (t : R)
  | n + 1 => T (-1) * (positiveValue n - C ((t : R) - ↑t⁻¹) * T (n : ℤ))

/-- The values `T (X ^ (-n))`, by the same rule. -/
def negativeValue : ℕ → R[T;T⁻¹]
  | 0 => C (t : R)
  | n + 1 => T 1 * negativeValue n + C ((t : R) - ↑t⁻¹) * T (Int.negSucc n)

/-- The values `T (X ^ n)` of the Demazure–Lusztig operator `t s + (t - t⁻¹) (s - 1) / (X² - 1)`. -/
def demazureValue : ℤ → R[T;T⁻¹]
  | .ofNat n => positiveValue t n
  | .negSucc n => negativeValue t (n + 1)

/-- The Demazure–Lusztig operator on Laurent polynomials. -/
def demazure : R[T;T⁻¹] →ₗ[R] R[T;T⁻¹] :=
  (Finsupp.linearCombination R (demazureValue t)).comp
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

theorem demazure_T (n : ℤ) : demazure t (T n) = demazureValue t n := by
  show Finsupp.linearCombination R (demazureValue t) (Finsupp.single n (1 : R)) = _
  rw [Finsupp.linearCombination_single, one_smul]

theorem demazure_one : demazure t 1 = (t : R) • (1 : R[T;T⁻¹]) := by
  rw [← T_zero, demazure_T, show demazureValue t 0 = C (t : R) from rfl, T_zero,
    smul_eq_C_mul, mul_one]

theorem demazureValue_add_one (n : ℤ) :
    demazureValue t (n + 1) =
      T (-1) * (demazureValue t n - C ((t : R) - ↑t⁻¹) * T n) := by
  rcases n with n | (_ | n)
  · rfl
  · show negativeValue t 0 = T (-1) * (negativeValue t (0 + 1) - C _ * T (Int.negSucc 0))
    rw [negativeValue.eq_2 t 0, add_sub_cancel_right, ← mul_assoc (T (-1)), ← T_add, neg_add_cancel,
      T_zero, one_mul]
  · show negativeValue t (n + 1) =
      T (-1) * (negativeValue t (n + 1 + 1) - C _ * T (Int.negSucc (n + 1)))
    rw [negativeValue.eq_2 t (n + 1), add_sub_cancel_right, ← mul_assoc (T (-1)), ← T_add,
      neg_add_cancel, T_zero, one_mul]

/-- `T X = X⁻¹ (T - (t - t⁻¹))`. -/
theorem demazure_T_one_mul (f : R[T;T⁻¹]) :
    demazure t (T 1 * f) = T (-1) * (demazure t f - ((t : R) - ↑t⁻¹) • f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    rw [mul_add, map_add, hf, hg, map_add, smul_add]
    ring
  | C_mul_T n a =>
    rw [← smul_eq_C_mul, mul_smul_comm, ← T_add, map_smul, map_smul, add_comm, demazure_T,
      demazure_T, demazureValue_add_one, smul_comm ((t : R) - ↑t⁻¹), ← smul_sub, mul_smul_comm,
      ← smul_eq_C_mul]

/-- `T X⁻¹ = X T + (t - t⁻¹) X⁻¹`. -/
theorem demazure_T_neg_one_mul (f : R[T;T⁻¹]) :
    demazure t (T (-1) * f) = T 1 * demazure t f + ((t : R) - ↑t⁻¹) • (T (-1) * f) := by
  have h := congrArg (T 1 * ·) (demazure_T_one_mul t (T (-1) * f))
  simp only [← mul_assoc, ← T_add, add_neg_cancel, T_zero, one_mul] at h
  rw [h, sub_add_cancel]

/-- Statements about Laurent polynomials by induction on the exponent. -/
theorem monomial_induction {P : R[T;T⁻¹] → Prop} (hadd : ∀ f g, P f → P g → P (f + g))
    (hsmul : ∀ (r : R) f, P f → P (r • f)) (h : ∀ n : ℤ, P (T n)) (f : R[T;T⁻¹]) : P f := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => exact hadd f g hf hg
  | C_mul_T n a => rw [← smul_eq_C_mul]; exact hsmul a _ (h n)

/-- The quadratic relation. -/
theorem demazure_demazure (f : R[T;T⁻¹]) :
    demazure t (demazure t f) = ((t : R) - ↑t⁻¹) • demazure t f + f := by
  revert f
  refine monomial_induction (fun f g hf hg => ?_) (fun r f hf => ?_) fun n => ?_
  · simp only [map_add, hf, hg, smul_add]
    abel
  · simp only [map_smul, hf, smul_add, smul_comm r]
  induction n using Int.induction_on with
  | zero =>
    rw [T_zero, demazure_one, map_smul, demazure_one, smul_smul, smul_smul]
    match_scalars
    linear_combination t.mul_inv
  | succ i ih =>
    rw [add_comm, T_add, demazure_T_one_mul, demazure_T_neg_one_mul, map_sub, map_smul, ih]
    simp only [mul_sub, mul_add, mul_smul_comm, smul_sub]
    abel
  | pred i ih =>
    rw [sub_eq_add_neg, add_comm, T_add, demazure_T_neg_one_mul, map_add, map_smul,
      demazure_T_one_mul, ih, demazure_T_neg_one_mul]
    simp only [mul_sub, mul_add, mul_smul_comm, smul_add]
    abel

/-- `T` commutes with `X + X⁻¹`. -/
theorem demazure_symmetric_mul (f : R[T;T⁻¹]) :
    demazure t ((T 1 + T (-1)) * f) = (T 1 + T (-1)) * demazure t f := by
  rw [add_mul, map_add, demazure_T_one_mul, demazure_T_neg_one_mul, mul_sub, mul_smul_comm,
    add_mul]
  abel

/-- The image of `T + t⁻¹` is symmetric. -/
theorem invert_demazure_add (f : R[T;T⁻¹]) :
    invert (demazure t f + ((t⁻¹ : Rˣ) : R) • f) = demazure t f + ((t⁻¹ : Rˣ) : R) • f := by
  revert f
  refine monomial_induction (fun f g hf hg => ?_) (fun r f hf => ?_) fun n => ?_
  · rw [map_add (demazure t), smul_add, add_add_add_comm, map_add, hf, hg]
  · rw [map_smul (demazure t), smul_comm _ r, ← smul_add, map_smul, hf]
  let v : ℤ → R[T;T⁻¹] := fun k => demazure t (T k) + ((t⁻¹ : Rˣ) : R) • T k
  have hrec : ∀ k : ℤ, (T 1 + T (-1)) * v k = v (k + 1) + v (k - 1) := fun k => by
    have h : (T 1 + T (-1)) * (T k : R[T;T⁻¹]) = T (k + 1) + T (k - 1) := by
      rw [add_mul, ← T_add, ← T_add, add_comm 1, neg_add_eq_sub]
    simp only [v]
    rw [mul_add, ← demazure_symmetric_mul, mul_smul_comm, h, map_add, smul_add]
    abel
  have hx : invert (T 1 + T (-1) : R[T;T⁻¹]) = T 1 + T (-1) := by simp [add_comm]
  suffices H : ∀ k : ℤ, invert (v k) = v k ∧ invert (v (k + 1)) = v (k + 1) from (H n).1
  intro k
  induction k using Int.induction_on with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [v, demazure_one]
    · have e : v (0 + 1) = ((t⁻¹ : Rˣ) : R) • (T (-1) + T 1) := by
        show demazure t (T (0 + 1)) + ((t⁻¹ : Rˣ) : R) • T (0 + 1) = _
        rw [zero_add, ← mul_one (T 1), demazure_T_one_mul, demazure_one, ← sub_smul,
          sub_sub_cancel, mul_smul_comm, mul_one, mul_one, smul_add]
      rw [e, map_smul, add_comm, hx]
  | succ i ih =>
    refine ⟨ih.2, ?_⟩
    have e := hrec (i + 1)
    rw [add_sub_cancel_right] at e
    rw [eq_sub_of_add_eq e.symm, map_sub, map_mul, hx, ih.1, ih.2]
  | pred i ih =>
    refine ⟨?_, by rw [sub_add_cancel]; exact ih.1⟩
    rw [eq_sub_of_add_eq' (hrec (-i)).symm, map_sub, map_mul, hx, ih.1, ih.2]

/-- Cherednik's polynomial representation, for every ring and all parameters: `X` multiplies, `T`
is the Demazure–Lusztig operator and `Y = π T` for the reflection `π f (X) = f (q⁻¹ X⁻¹)`.
So the algebra is nowhere degenerate; the idempotent keeps the constants and projects onto
symmetric polynomials, which the spherical subalgebra preserves. -/
theorem exists_polynomialRepresentation_all (q t : Rˣ) (h : IsUnit ((t : R) + ↑t⁻¹)) :
    ∃ φ : Cherednik R q t →ₐ[R] Module.End R R[T;T⁻¹],
      (∀ f, φ (gen q t (.X false)) f = T 1 * f) ∧
      φ (gen q t .T) 1 = (t : R) • 1 ∧ φ (gen q t (.Y false)) 1 = (t : R) • 1 ∧
      φ (gen q t (.Y false)) (T 1) = ((q : R) * ↑t⁻¹) • T 1 ∧
      φ (symmetrizer q t h) 1 = 1 ∧
      ∀ a ∈ spherical q t h, ∀ f, invert (φ a f) = φ a f := by
  have hπ : ∀ (c : Rˣ) (f : R[T;T⁻¹]),
      invert (DAHA.RankOne.scaleVar c (invert (DAHA.RankOne.scaleVar c f))) = f := by
    intro c f
    induction f using LaurentPolynomial.induction_on' with
    | add f g hf hg => simp [hf, hg]
    | C_mul_T n a =>
      rw [← smul_eq_C_mul]
      simp [DAHA.RankOne.scaleVar_T, smul_smul, mul_assoc]
  let Tu : (Module.End R R[T;T⁻¹])ˣ := ⟨demazure t,
    demazure t - ((t : R) - ↑t⁻¹) • 1,
    LinearMap.ext fun f => by simp [demazure_demazure],
    LinearMap.ext fun f => by simp [demazure_demazure]⟩
  let Xu : (Module.End R R[T;T⁻¹])ˣ := ⟨LinearMap.mulLeft R (T 1), LinearMap.mulLeft R (T (-1)),
    LinearMap.ext fun f => by simp [← mul_assoc],
    LinearMap.ext fun f => by simp [← mul_assoc]⟩
  let P : (Module.End R R[T;T⁻¹])ˣ :=
    ⟨(invert (R := R)).toLinearMap ∘ₗ (DAHA.RankOne.scaleVar q⁻¹).toLinearMap,
      (invert (R := R)).toLinearMap ∘ₗ (DAHA.RankOne.scaleVar q⁻¹).toLinearMap,
      LinearMap.ext fun f => hπ q⁻¹ f, LinearMap.ext fun f => hπ q⁻¹ f⟩
  have hTXT : Tu * Xu * Tu = Xu⁻¹ := Units.ext (LinearMap.ext fun f => by
    simp only [Tu, Xu, Units.val_mul, Units.inv_mk, Module.End.mul_apply, LinearMap.mulLeft_apply]
    rw [demazure_T_one_mul, demazure_demazure, add_sub_cancel_left])
  have hPXP : P * Xu⁻¹ * P = Units.map (algebraMap R (Module.End R R[T;T⁻¹])).toMonoidHom q * Xu :=
    Units.ext (LinearMap.ext fun f => by
      simp only [P, Xu, Units.val_mul, Units.inv_mk, Units.coe_map, MonoidHom.coe_coe,
        RingHom.toMonoidHom_eq_coe, Module.End.mul_apply, LinearMap.mulLeft_apply,
        LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgEquiv.toLinearMap_apply,
        Module.algebraMap_end_apply]
      rw [map_mul, DAHA.RankOne.scaleVar_T, smul_mul_assoc, map_smul, map_mul, invert_T, hπ]
      simp)
  obtain ⟨φ, hT, hX, hY⟩ := exists_algHom (q := q) (t := t) Tu Xu (P * Tu)
    (LinearMap.ext fun f => by
      simp [Tu, demazure_demazure]
      match_scalars <;> first | ring1 | linear_combination -t.mul_inv)
    hTXT
    (by
      rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul, show P⁻¹ = P from Units.ext rfl])
    (by
      have e : (P * Tu)⁻¹ * Xu⁻¹ * (P * Tu) * Xu * Tu ^ 2 =
          Units.map (algebraMap R (Module.End R R[T;T⁻¹])).toMonoidHom q := by
        have hz : Commute (Units.map (algebraMap R (Module.End R R[T;T⁻¹])).toMonoidHom q)
            Tu⁻¹ := Units.ext (Algebra.commutes _ _)
        rw [mul_inv_rev, show P⁻¹ = P from Units.ext rfl, pow_two,
          show Tu⁻¹ * P * Xu⁻¹ * (P * Tu) * Xu * (Tu * Tu) =
            Tu⁻¹ * (P * Xu⁻¹ * P) * (Tu * Xu * Tu) * Tu by group, hPXP, hTXT, ← mul_assoc Tu⁻¹,
          ← hz.eq]
        group
      rw [e, ← Algebra.algebraMap_eq_smul_one]
      rfl)
  have hTf : ∀ f, φ (gen q t .T) f = demazure t f := fun f => LinearMap.congr_fun hT f
  have hYf : ∀ f, φ (gen q t (.Y false)) f =
      invert (DAHA.RankOne.scaleVar q⁻¹ (demazure t f)) := fun f => LinearMap.congr_fun hY f
  have he : ∀ f, φ (symmetrizer q t h) f =
      ((h.unit⁻¹ : Rˣ) : R) • (demazure t f + ((t⁻¹ : Rˣ) : R) • f) := fun f => by
    rw [symmetrizer, map_smul, map_add, AlgHom.commutes, LinearMap.smul_apply,
      LinearMap.add_apply, hTf, Module.algebraMap_end_apply]
  refine ⟨φ, fun f => LinearMap.congr_fun hX f, by rw [hTf, demazure_one], ?_, ?_, ?_,
    fun a ha f => ?_⟩
  · rw [hYf, demazure_one, map_smul, map_smul, map_one, map_one]
  · rw [hYf, ← mul_one (T 1), demazure_T_one_mul, demazure_one, ← sub_smul, sub_sub_cancel,
      mul_smul_comm, mul_one, mul_one, map_smul, map_smul, DAHA.RankOne.scaleVar_T, map_smul,
      invert_T, neg_neg, smul_smul, mul_comm (q : R)]
    simp
  · rw [he, demazure_one, ← add_smul, smul_smul, h.val_inv_mul, one_smul]
  · rw [← (symmetrizer_mul_of_mem q t h ha).1, map_mul, Module.End.mul_apply, he, map_smul,
      invert_demazure_add]

end PolynomialRepresentation

theorem character_symmetrizer (t : Rˣ) (h : IsUnit ((t : R) + ↑t⁻¹)) :
    character t (symmetrizer (t ^ 2) t h) = 1 := by
  rw [symmetrizer, map_smul, map_add, AlgHom.commutes, character_gen, smul_eq_mul]
  exact h.val_inv_mul

theorem baseChange_gen {S : Type*} [CommRing S] (φ : R →+* S) {q t : Rˣ} {q' t' : Sˣ}
    (hq : φ q = q') (ht : φ t = t') (a : Letter) :
    baseChange φ hq ht (gen q t a) = gen q' t' a := by
  let : Algebra R (Cherednik S q' t') :=
    ((algebraMap S (Cherednik S q' t')).comp φ).toAlgebra' fun r x =>
      Algebra.commutes (φ r) x
  exact (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem baseChange_algebraMap {S : Type*} [CommRing S] (φ : R →+* S) {q t : Rˣ} {q' t' : Sˣ}
    (hq : φ q = q') (ht : φ t = t') (r : R) :
    baseChange φ hq ht (algebraMap R _ r) = algebraMap S _ (φ r) := by
  let : Algebra R (Cherednik S q' t') :=
    ((algebraMap S (Cherednik S q' t')).comp φ).toAlgebra' fun r x =>
      Algebra.commutes (φ r) x
  exact AlgHom.commutes (_ : Cherednik R q t →ₐ[R] Cherednik S q' t') r

/-- The generators in the crossed product. -/
def crossedValue (A : Rˣ) : Letter → CrossedProduct R A
  | .T => DAHA.RankOne.s A
  | .X false => DAHA.RankOne.X A
  | .X true => DAHA.RankOne.Xinv A
  | .Y false => DAHA.RankOne.ofTorus A (QuantumTorus.e A detForm (0, -1))
  | .Y true => DAHA.RankOne.Y A

theorem s_mul_ofTorus (A : Rˣ) (a : QuantumTorus R A detForm) :
    DAHA.RankOne.s A * DAHA.RankOne.ofTorus A a =
      DAHA.RankOne.ofTorus A (QuantumTorus.sigma A detForm a) * DAHA.RankOne.s A := by
  show SkewMonoidAlgebra.single _ _ * SkewMonoidAlgebra.single _ _ =
    SkewMonoidAlgebra.single _ _ * SkewMonoidAlgebra.single _ _
  simp only [SkewMonoidAlgebra.single_mul_single, one_mul, mul_one, smul_one]
  rfl

theorem ofTorus_eq_single (A : Rˣ) (a : QuantumTorus R A detForm) :
    DAHA.RankOne.ofTorus A a = SkewMonoidAlgebra.single 1 a := rfl

theorem s_mul_s (A : Rˣ) : DAHA.RankOne.s A * DAHA.RankOne.s A = 1 := by
  simp only [DAHA.RankOne.s, SkewMonoidAlgebra.single_mul_single, smul_one, mul_one,
    SkewMonoidAlgebra.one_def]
  congr 1

/-- At `t = 1` the algebra maps to the crossed product, `Y` going to `e (0, -1)`. -/
def toCrossed (A : Rˣ) : Cherednik R (A ^ 2) 1 →ₐ[R] CrossedProduct R A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (crossedValue A), by
    have hs : ∀ v : ℤ × ℤ, DAHA.RankOne.s A * DAHA.RankOne.ofTorus A (QuantumTorus.e A detForm v) *
        DAHA.RankOne.s A = DAHA.RankOne.ofTorus A (QuantumTorus.e A detForm (-v)) := fun v => by
      rw [s_mul_ofTorus, QuantumTorus.sigma_e, mul_assoc, s_mul_s, mul_one]
    intro a b h
    induction h <;> simp only [map_mul, map_one, map_zero, map_sub, map_add, AlgHom.commutes,
      FreeAlgebra.lift_ι_apply, crossedValue, inv_one, Units.val_one, DAHA.RankOne.X,
      DAHA.RankOne.Xinv, DAHA.RankOne.Y]
    case quadratic => simp [sub_mul, mul_add, s_mul_s]
    case T_X_T => rw [hs]; rfl
    case T_Yinv_T => rw [hs]; rfl
    case commutator =>
      rw [s_mul_s, mul_one, ← map_mul, ← map_mul, ← map_mul, QuantumTorus.e_mul_e,
        smul_mul_assoc, QuantumTorus.e_mul_e, smul_mul_assoc, smul_mul_assoc,
        QuantumTorus.e_mul_e, smul_smul, smul_smul, map_smul]
      simp [detForm_apply, Prod.mk_zero_zero, QuantumTorus.e_zero, Algebra.algebraMap_eq_smul_one,
        pow_two]
    all_goals
      rw [← map_mul, QuantumTorus.e_mul_e]
      simp [detForm_apply, Prod.mk_zero_zero, QuantumTorus.e_zero]⟩

theorem toCrossed_gen (A : Rˣ) (a : Letter) :
    toCrossed A (gen (A ^ 2) 1 a) = crossedValue A a :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- The meridian, the curve with no longitude, goes to `X`. -/
theorem ofTorus_meridian (A : Rˣ) :
    Cherednik.ofTorus A (QuantumTorus.e A detForm (0, 1)) = gen (A ^ 2) 1 (.X false) := by
  rw [Cherednik.ofTorus, QuantumTorus.lift_e]
  simp [unitX]

/-- The longitude, first coordinate, goes to `Y`. -/
theorem ofTorus_longitude (A : Rˣ) :
    Cherednik.ofTorus A (QuantumTorus.e A detForm (1, 0)) = gen (A ^ 2) 1 (.Y false) := by
  rw [Cherednik.ofTorus, QuantumTorus.lift_e]
  simp [unitY]

/-- The curve `(1, 1)` goes to `A⁻¹ Y X`. -/
theorem ofTorus_one_one (A : Rˣ) :
    Cherednik.ofTorus A (QuantumTorus.e A detForm (1, 1)) =
      ((A⁻¹ : Rˣ) : R) • (gen (A ^ 2) 1 (.Y false) * gen (A ^ 2) 1 (.X false)) := by
  rw [Cherednik.ofTorus, QuantumTorus.lift_e]
  simp [unitX, unitY]

/-- The two threaded generators of the symmetric part go to `Y + Y⁻¹` and `X + X⁻¹`. -/
theorem ofTorus_threaded (A : Rˣ) :
    Cherednik.ofTorus A (QuantumTorus.threaded A detForm (1, 0)) =
        gen (A ^ 2) 1 (.Y false) + gen (A ^ 2) 1 (.Y true) ∧
      Cherednik.ofTorus A (QuantumTorus.threaded A detForm (0, 1)) =
        gen (A ^ 2) 1 (.X false) + gen (A ^ 2) 1 (.X true) := by
  constructor <;>
    simp [QuantumTorus.coe_threaded, Cherednik.ofTorus, QuantumTorus.lift_e, unitX, unitY]

/-- In the crossed product, whose first coordinate is the meridian, `e (p, r)` becomes
`e (r, -p)`. -/
theorem toCrossed_ofTorus_e (A : Rˣ) (v : ℤ × ℤ) :
    toCrossed A (Cherednik.ofTorus A (QuantumTorus.e A detForm v)) =
      DAHA.RankOne.ofTorus A (QuantumTorus.e A detForm (v.2, -v.1)) := by
  have hX : Units.map (toCrossed A).toMonoidHom (unitX (A ^ 2) 1) =
      Units.map (DAHA.RankOne.ofTorus A).toMonoidHom (QuantumTorus.eUnit A detForm (1, 0)) :=
    Units.ext (toCrossed_gen A _)
  have hY : Units.map (toCrossed A).toMonoidHom (unitY (A ^ 2) 1) =
      Units.map (DAHA.RankOne.ofTorus A).toMonoidHom (QuantumTorus.eUnit A detForm (0, -1)) :=
    Units.ext (toCrossed_gen A _)
  rw [Cherednik.ofTorus, QuantumTorus.lift_e, map_smul]
  have hv : ((Units.map (toCrossed A).toMonoidHom
      (unitY (A ^ 2) 1 ^ v.1 * unitX (A ^ 2) 1 ^ v.2)) : CrossedProduct R A) =
      DAHA.RankOne.ofTorus A ↑(QuantumTorus.eUnit A detForm (0, -1) ^ v.1 *
        QuantumTorus.eUnit A detForm (1, 0) ^ v.2) := by
    rw [map_mul, map_zpow, map_zpow, hX, hY, ← map_zpow, ← map_zpow, ← map_mul]
    rfl
  refine (congrArg _ hv).trans ?_
  rw [← map_smul]
  congr 1
  rw [Units.val_mul, QuantumTorus.eUnit_zpow, QuantumTorus.eUnit_zpow, QuantumTorus.coe_eUnit,
    QuantumTorus.coe_eUnit, QuantumTorus.e_mul_e, smul_smul]
  all_goals simp [detForm_apply]

/-- The quantum torus embeds at `t = 1`. -/
theorem ofTorus_injective (A : Rˣ) : Function.Injective (Cherednik.ofTorus A) := fun a b h => by
  let f : QuantumTorus R A detForm →ₐ[R] QuantumTorus R A detForm :=
    QuantumTorus.map ((AddMonoidHom.snd ℤ ℤ).prod (-AddMonoidHom.fst ℤ ℤ))
      (fun a b => by simp [detForm_apply]; ring)
  have hf : (toCrossed A).comp (Cherednik.ofTorus A) = (DAHA.RankOne.ofTorus A).comp f :=
    QuantumTorus.algHom_ext fun v => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, toCrossed_ofTorus_e, QuantumTorus.map_e]
      rfl
  have h4 : ((f.comp f).comp f).comp f = AlgHom.id R _ :=
    QuantumTorus.algHom_ext fun v => by simp [f, QuantumTorus.map_e]
  have h' := congrArg (toCrossed A) h
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, hf] at h'
  have h'' : f a = f b := by
    simpa [ofTorus_eq_single] using congrArg (fun x : CrossedProduct R A => x.coeff 1) h'
  exact (DFunLike.congr_fun h4 a).symm.trans
    ((congrArg (fun x => f (f (f x))) h'').trans (DFunLike.congr_fun h4 b))

theorem T_mul_T (A : Rˣ) : gen (A ^ 2) 1 .T * gen (A ^ 2) 1 .T = 1 := by
  simpa using T_mul_sub (A ^ 2) (1 : Rˣ)

theorem symmetrizer_ne_one (A : ℚˣ) (h : IsUnit (((1 : ℚˣ) : ℚ) + ↑(1 : ℚˣ)⁻¹)) :
    symmetrizer (A ^ 2) 1 h ≠ 1 ∧ symmetrizer (A ^ 2) 1 h ≠ 0 := by
  have : Nontrivial (QuantumTorus ℚ A detForm) :=
    ⟨⟨_, _, QuantumTorus.e_ne_zero (0 : ℤ × ℤ)⟩⟩
  constructor <;> intro e <;>
    have e' := congrArg (fun x => (toCrossed A x).coeff (Multiplicative.ofAdd (1 : ZMod 2))) e <;>
    simp [symmetrizer, toCrossed_gen, crossedValue, DAHA.RankOne.s, SkewMonoidAlgebra.one_def,
      -SkewMonoidAlgebra.single_one_one] at e'

theorem X_Y_ne :
    gen ((Units.mk0 2 two_ne_zero : ℚˣ) ^ 2) 1 (.X false) * gen _ 1 (.Y false) ≠
      gen _ 1 (.Y false) * gen _ 1 (.X false) := by
  intro e
  have e' := congrArg (fun x : Cherednik ℚ ((Units.mk0 2 two_ne_zero : ℚˣ) ^ 2) 1 =>
    QuantumTorus.coeff _ detForm ((toCrossed _ x).coeff 1) (1, -1)) e
  simp only [map_mul, toCrossed_gen, crossedValue, DAHA.RankOne.X,
    ← map_mul (DAHA.RankOne.ofTorus _),
    QuantumTorus.e_mul_e] at e'
  simp [ofTorus_eq_single, QuantumTorus.coeff_e, detForm_apply] at e'
  norm_num at e'

theorem isUnit_two : IsUnit (((1 : ℚˣ) : ℚ) + ↑(1 : ℚˣ)⁻¹) := by norm_num

/-- The regular action of the symmetric part on itself. -/
def regular (A : ℚˣ) : QuantumTorus.symmetricSubalgebra A detForm →ₐ[ℚ]
    Module.End ℚ (QuantumTorus.symmetricSubalgebra A detForm) :=
  Algebra.lmul ℚ _

theorem annihilatorIdeal_regular_one (A : ℚˣ) :
    annihilatorIdeal A isUnit_two (regular A) 1 = ⊥ := by
  rw [eq_bot_iff]
  rintro a ⟨w, hw, ha⟩
  obtain rfl : w = 0 := by simpa [regular] using hw
  exact Subtype.ext (ha.trans (by simp))

theorem symmetrizer_not_mem_annihilatorIdeal (A : ℚˣ) :
    (⟨_, symmetrizer_mem_spherical (A ^ 2) 1 isUnit_two⟩ : spherical (A ^ 2) (1 : ℚˣ) isUnit_two) ∉
      annihilatorIdeal A isUnit_two (regular A) 1 := by
  rw [annihilatorIdeal_regular_one, Submodule.mem_bot]
  exact fun e => (symmetrizer_ne_one A isUnit_two).2 (congrArg Subtype.val e)

theorem symmetrizer_mem_annihilatorIdeal (A : ℚˣ) :
    (⟨_, symmetrizer_mem_spherical (A ^ 2) 1 isUnit_two⟩ : spherical (A ^ 2) (1 : ℚˣ) isUnit_two) ∈
      annihilatorIdeal A isUnit_two (regular A) 0 :=
  ⟨1, by simp, by simp [symmetrizer_mul_self]⟩

/-- A map out of the algebra is determined by its values at `T`, `X` and `Y`. -/
theorem algHom_eq_of_generators {S : Type*} [Ring S] [Algebra R S] {q t : Rˣ}
    (f g : Cherednik R q t →ₐ[R] S) (hT : f (gen q t .T) = g (gen q t .T))
    (hX : f (gen q t (.X false)) = g (gen q t (.X false)))
    (hY : f (gen q t (.Y false)) = g (gen q t (.Y false))) : f = g := by
  have hinv : ∀ (u : (Cherednik R q t)ˣ), f (u : Cherednik R q t) = g u →
      f ((u⁻¹ : (Cherednik R q t)ˣ) : Cherednik R q t) = g ((u⁻¹ : (Cherednik R q t)ˣ) :) :=
    fun u h => left_inv_eq_right_inv (a := f (u : Cherednik R q t))
      (by rw [← map_mul, u.inv_mul, map_one]) (by rw [h, ← map_mul, u.mul_inv, map_one])
  refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun a => ?_))
  rcases a with _ | (_ | _) | (_ | _)
  · exact hT
  · exact hX
  · exact hinv (unitX q t) hX
  · exact hY
  · exact hinv (unitY q t) hY

/-- The images of the monomials multiply with the determinant as exponent. -/
theorem ofTorus_mul (A : Rˣ) (a b : ℤ × ℤ) :
    Cherednik.ofTorus A (QuantumTorus.e A detForm a) *
      Cherednik.ofTorus A (QuantumTorus.e A detForm b) =
    ((A ^ (a.1 * b.2 - a.2 * b.1) : Rˣ) : R) •
      Cherednik.ofTorus A (QuantumTorus.e A detForm (a + b)) := by
  rw [← map_mul, QuantumTorus.e_mul_e, map_smul, detForm_apply]

theorem isUnit_one_add_one : IsUnit (((1 : ℂˣ) : ℂ) + ↑(1 : ℂˣ)⁻¹) := by norm_num

/-- The annihilator is a left ideal of the spherical algebra. -/
theorem mul_mem_annihilatorIdeal {M : Type*} [AddCommGroup M] [Module ℂ M] (A : ℂˣ)
    (ρ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[ℂ] Module.End ℂ M) (m : M)
    (a b : spherical (A ^ 2) (1 : ℂˣ) isUnit_one_add_one)
    (hb : b ∈ annihilatorIdeal A isUnit_one_add_one ρ m) :
    a * b ∈ annihilatorIdeal A isUnit_one_add_one ρ m := by
  obtain ⟨v, hv, hbv⟩ := hb
  obtain ⟨w, hw⟩ := spherical_eq_symmetric A isUnit_one_add_one a.2
  refine ⟨w * v, by rw [map_mul, Module.End.mul_apply, hv, map_zero], ?_⟩
  set e := symmetrizer (A ^ 2) (1 : ℂˣ) isUnit_one_add_one with he
  have hee : e * e = e := symmetrizer_mul_self _ _ _
  have hcomm : e * Cherednik.ofTorus A v = Cherednik.ofTorus A v * e := by
    rw [he, symmetrizer_one, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one,
      gen_T_mul_ofTorus, show QuantumTorus.sigma A detForm (v : QuantumTorus ℂ A detForm) = v from
        v.2]
  show (a : Cherednik ℂ (A ^ 2) 1) * b = _
  rw [hw, hbv, show e * Cherednik.ofTorus A w * e * (e * Cherednik.ofTorus A v * e) =
    e * Cherednik.ofTorus A w * (e * e) * (Cherednik.ofTorus A v * e) from by
      simp only [mul_assoc]]
  rw [hee, mul_assoc _ e, ← mul_assoc e, hcomm, Subalgebra.coe_mul, map_mul]
  simp only [mul_assoc, hee]

/-- Membership does not depend on the representative: `e v e` is in the annihilator if and only
if `v` kills the vector. -/
theorem mem_annihilatorIdeal_iff {M : Type*} [AddCommGroup M] [Module ℂ M] (A : ℂˣ)
    (ρ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[ℂ] Module.End ℂ M) (m : M)
    (v : QuantumTorus.symmetricSubalgebra A detForm) :
    (⟨_, symmetrizer_mul_mul_mem _ _ isUnit_one_add_one (Cherednik.ofTorus A v)⟩ :
        spherical (A ^ 2) (1 : ℂˣ) isUnit_one_add_one) ∈
        annihilatorIdeal A isUnit_one_add_one ρ m ↔ ρ v m = 0 := by
  refine ⟨fun ⟨w, hw, e⟩ => ?_, fun h => ⟨v, h, rfl⟩⟩
  rw [injective_symmetrizer_mul_ofTorus_mul A isUnit_one_add_one e]
  exact hw

/-- The peripheral ideal of the unknot, in coordinates with the longitude first: it contains the
longitude plus `A² + A⁻²` and the framing relation between the curve of slope one and the
meridian, each sandwiched by the symmetrizer, and it does not contain the sandwiched meridian. -/
theorem annihilatorIdeal_unknot (A : ℂˣ) {ρ}
    (hρ : IsKnotPeripheralAction (R := ℂ) Knot.SphereTube.greatCircle A ρ) :
    let I := annihilatorIdeal A isUnit_one_add_one (ρ.comp (swapCoordinates A))
      (KnotSkeinModule.empty Knot.SphereTube.greatCircle ℂ A)
    let sandwich := fun v : QuantumTorus.symmetricSubalgebra A detForm =>
      (⟨_, symmetrizer_mul_mul_mem _ _ isUnit_one_add_one (Cherednik.ofTorus A v)⟩ :
        spherical (A ^ 2) (1 : ℂˣ) isUnit_one_add_one)
    sandwich (QuantumTorus.threaded A detForm (1, 0) +
        algebraMap ℂ _ ((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) ∈ I ∧
      sandwich (QuantumTorus.threaded A detForm (-1, 1) +
        ((A⁻¹ : ℂˣ) : ℂ) ^ 3 • QuantumTorus.threaded A detForm (0, 1)) ∈ I ∧
      sandwich (QuantumTorus.threaded A detForm (0, 1)) ∉ I := by
  obtain ⟨hy, hz, hli⟩ := PeripheralActionTests.greatCircle_values hρ
  intro I sandwich
  refine ⟨?_, ?_, fun hmem => ?_⟩
  · refine (mem_annihilatorIdeal_iff A _ _ _).2 ?_
    rw [AlgHom.comp_apply, map_add, AlgHom.commutes, swapCoordinates_threaded,
      show ((((1 : ℤ), (0 : ℤ))).2, -(((1 : ℤ), (0 : ℤ))).1) = -((0 : ℤ), (1 : ℤ)) by simp,
      QuantumTorus.threaded_neg, map_add, AlgHom.commutes, LinearMap.add_apply, hy,
      Module.algebraMap_end_apply, neg_add_cancel]
  · refine (mem_annihilatorIdeal_iff A _ _ _).2 ?_
    rw [AlgHom.comp_apply, map_add, map_smul, swapCoordinates_threaded, swapCoordinates_threaded,
      map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    simp only [neg_neg, neg_zero]
    rw [hz, ← add_smul, neg_add_cancel, zero_smul]
  · have h := (mem_annihilatorIdeal_iff A _ _ _).1 hmem
    rw [AlgHom.comp_apply, swapCoordinates_threaded] at h
    exact hli.ne_zero 1 (by simpa using h)

/-- Two characters of the commutative torus: all monomials to `1`, and `e v` to `(-1) ^ v.2`. -/
def twoCharacters : QuantumTorus ℂ 1 detForm →ₐ[ℂ] ℂ × ℂ :=
  QuantumTorus.lift (fun v => ((1 : ℂ), (-1 : ℂ) ^ v.2))
    (fun a b => by simp [zpow_add₀]) (by simp [Prod.ext_iff])

/-- The two characters acting on their values. -/
def characterAction : QuantumTorus.symmetricSubalgebra (1 : ℂˣ) detForm →ₐ[ℂ]
    Module.End ℂ (ℂ × ℂ) :=
  (Algebra.lmul ℂ (ℂ × ℂ)).comp (twoCharacters.comp (QuantumTorus.symmetricSubalgebra _ _).val)

/-- The meridian minus two, as a symmetric element. -/
def meridianSubTwo : QuantumTorus.symmetricSubalgebra (1 : ℂˣ) detForm :=
  ⟨QuantumTorus.e 1 detForm (0, 1) + QuantumTorus.e 1 detForm (-(0, 1)) - 2,
    show QuantumTorus.sigma 1 detForm _ = _ by
      simp [map_sub, map_add, QuantumTorus.sigma_e, map_ofNat, add_comm]⟩

/-- A proper nonzero annihilator: that of `(1, 0)` contains `e (X + X⁻¹ - 2) e`, does not
contain `e`, and `X + X⁻¹ - 2` does not annihilate the whole module. -/
theorem annihilatorIdeal_proper :
    (∃ a ∈ annihilatorIdeal 1 isUnit_one_add_one characterAction ((1, 0) : ℂ × ℂ),
      (a : Cherednik ℂ (1 ^ 2) 1) = symmetrizer (1 ^ 2) 1 isUnit_one_add_one *
        Cherednik.ofTorus 1 meridianSubTwo * symmetrizer (1 ^ 2) 1 isUnit_one_add_one) ∧
    characterAction meridianSubTwo ≠ 0 := by
  have h : twoCharacters (meridianSubTwo : QuantumTorus ℂ 1 detForm) = (0, -4) := by
    simp [meridianSubTwo, twoCharacters, QuantumTorus.lift_e, map_ofNat, Prod.ext_iff]
    norm_num
  refine ⟨⟨⟨_, symmetrizer_mul_mul_mem _ _ _ (Cherednik.ofTorus 1 meridianSubTwo)⟩,
    ⟨meridianSubTwo, ?_, rfl⟩, rfl⟩, fun e => ?_⟩
  · simp [characterAction, h]
  · simpa [characterAction, h, Prod.ext_iff] using DFunLike.congr_fun e ((1, 1) : ℂ × ℂ)

/-- The last relation between the units. -/
theorem commutator_units (q t : Rˣ) :
    (unitY q t)⁻¹ * (unitX q t)⁻¹ * unitY q t * unitX q t * (unitT * unitT) = scalar q :=
  Units.ext (by simpa [gen, unitT, unitX, unitY] using mk_rel q t Rel.commutator)

/-- The relations of the algebra in the form of type A₁: after inverting `T`, `X` and `Y`, at
`q⁻²` in place of `q`, they are `(T - t⁻¹) (T + t) = 0`, `T X T = X⁻¹`, `T Y⁻¹ T = Y` and
`X Y = q² T⁻² Y X`. -/
theorem inverses_satisfy_typeA1 (q t : Rˣ) :
    let T := (unitT (q := (q ^ 2)⁻¹) (t := t))⁻¹
    let X := (unitX (q ^ 2)⁻¹ t)⁻¹
    let Y := (unitY (q ^ 2)⁻¹ t)⁻¹
    ((T : Cherednik R (q ^ 2)⁻¹ t) - ((t⁻¹ : Rˣ) : R) • 1) *
          ((T : Cherednik R (q ^ 2)⁻¹ t) + (t : R) • 1) = 0 ∧
      T * X * T = X⁻¹ ∧ T * Y⁻¹ * T = Y ∧
      ((X * Y : (Cherednik R (q ^ 2)⁻¹ t)ˣ) : Cherednik R (q ^ 2)⁻¹ t) =
        ((q : R) ^ 2) • ((T⁻¹ * T⁻¹ * Y * X : (Cherednik R (q ^ 2)⁻¹ t)ˣ) :
          Cherednik R (q ^ 2)⁻¹ t) := by
  intro T X Y
  let H := Cherednik R (q ^ 2)⁻¹ t
  set T₀ := unitT (q := (q ^ 2)⁻¹) (t := t) with hT₀
  set X₀ := unitX (q ^ 2)⁻¹ t
  set Y₀ := unitY (q ^ 2)⁻¹ t
  have hX : T₀ * X₀ * T₀ = X₀⁻¹ := unitT_mul_unitX_mul_unitT
  have hY : T₀ * Y₀⁻¹ * T₀ = Y₀ :=
    Units.ext (by simpa [gen, T₀, Y₀, unitT, unitY] using mk_rel (q ^ 2)⁻¹ t Rel.T_Yinv_T)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hTi : ((T₀⁻¹ : Hˣ) : H) = gen (q ^ 2)⁻¹ t .T - ((t : R) - ((t⁻¹ : Rˣ) : R)) • 1 := rfl
    have e1 : (T : H) - ((t⁻¹ : Rˣ) : R) • 1 = gen (q ^ 2)⁻¹ t .T - (t : R) • 1 := by
      rw [show T = T₀⁻¹ from rfl, hTi, sub_smul]
      abel
    have e2 : (T : H) + (t : R) • 1 = gen (q ^ 2)⁻¹ t .T + ((t⁻¹ : Rˣ) : R) • 1 := by
      rw [show T = T₀⁻¹ from rfl, hTi, sub_smul]
      abel
    rw [e1, e2, gen_T_quadratic]
  · show T₀⁻¹ * X₀⁻¹ * T₀⁻¹ = X₀⁻¹⁻¹
    rw [← mul_inv_rev, ← mul_inv_rev, ← mul_assoc, hX]
  · show T₀⁻¹ * Y₀⁻¹⁻¹ * T₀⁻¹ = Y₀⁻¹
    rw [← mul_inv_rev, ← mul_inv_rev, ← mul_assoc, hY]
  · have hc : Y₀⁻¹ * X₀⁻¹ * Y₀ * X₀ * (T₀ * T₀) = scalar (q ^ 2)⁻¹ :=
      commutator_units (q ^ 2)⁻¹ t
    have hz : ∀ g : Hˣ, Commute (scalar (q ^ 2)) g := fun g => Units.ext (Algebra.commutes _ _)
    have hsi : (scalar (q ^ 2)⁻¹ : Hˣ) = (scalar (q ^ 2))⁻¹ := map_inv _ _
    rw [hsi] at hc
    have e : X * Y = scalar (q ^ 2) * (T⁻¹ * T⁻¹ * Y * X) := by
      show X₀⁻¹ * Y₀⁻¹ = scalar (q ^ 2) * (T₀⁻¹⁻¹ * T₀⁻¹⁻¹ * Y₀⁻¹ * X₀⁻¹)
      have e' : Y₀ * X₀ * (T₀ * T₀) = X₀ * Y₀ * (scalar (q ^ 2))⁻¹ := by
        rw [← hc]
        group
      have e'' : scalar (q ^ 2) * (T₀ * T₀) = (Y₀ * X₀)⁻¹ * (X₀ * Y₀) := by
        rw [(hz _).eq, ← eq_mul_inv_iff_mul_eq, mul_assoc, ← e']
        group
      simp only [inv_inv, ← mul_assoc] at e'' ⊢
      rw [e'']
      group
    rw [e, Units.val_mul, ← Units.val_pow_eq_pow_val, Algebra.smul_def]
    rfl

/-- Conversely units with the relations of type A₁ give one representation, which takes each
generator to the inverse of the unit of the same name. -/
theorem existsUnique_of_typeA1 {S : Type*} [Ring S] [Algebra R S] (q t : Rˣ) (T X Y : Sˣ)
    (hquad : ((T : S) - ((t⁻¹ : Rˣ) : R) • 1) * ((T : S) + (t : R) • 1) = 0)
    (hX : T * X * T = X⁻¹) (hY : T * Y⁻¹ * T = Y)
    (hc : ((X * Y : Sˣ) : S) = ((q : R) ^ 2) • ((T⁻¹ * T⁻¹ * Y * X : Sˣ) : S)) :
    ∃! f : Cherednik R (q ^ 2)⁻¹ t →ₐ[R] S, f (gen _ _ .T) = ↑T⁻¹ ∧
      f (gen _ _ (.X false)) = ↑X⁻¹ ∧ f (gen _ _ (.Y false)) = ↑Y⁻¹ := by
  set z : Sˣ := Units.map (algebraMap R S).toMonoidHom (q ^ 2) with hzdef
  have hz : ∀ g : Sˣ, Commute z g := fun g => Units.ext (Algebra.commutes _ _)
  have e : X * Y = z * (T⁻¹ * T⁻¹ * Y * X) := by
    refine Units.ext (hc.trans ?_)
    rw [Algebra.smul_def, Units.val_mul z, ← Units.val_pow_eq_pow_val]
    rfl
  have hTi : ((T⁻¹ : Sˣ) : S) = (T : S) + ((t : R) - ((t⁻¹ : Rˣ) : R)) • 1 := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [← sub_eq_zero, ← hquad]
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    match_scalars <;> first | ring1 | linear_combination t.mul_inv
  obtain ⟨f, hT', hX', hY'⟩ := exists_algHom (q := (q ^ 2)⁻¹) (t := t) T⁻¹ X⁻¹ Y⁻¹
    (by
      rw [hTi, sub_smul, ← hquad]
      congr 1 <;> abel)
    (by rw [← mul_inv_rev, ← mul_inv_rev, ← mul_assoc, hX])
    (by rw [← mul_inv_rev, ← mul_inv_rev, ← mul_assoc, hY])
    (by
      have e' : Y⁻¹⁻¹ * X⁻¹⁻¹ * Y⁻¹ * X⁻¹ * T⁻¹ ^ 2 = z⁻¹ := by
        rw [inv_inv, inv_inv, pow_two,
          show Y * X * Y⁻¹ * X⁻¹ * (T⁻¹ * T⁻¹) = Y * X * (X * Y)⁻¹ * (T⁻¹ * T⁻¹) by group, e,
          mul_inv_rev, ← ((hz (T⁻¹ * T⁻¹ * Y * X)⁻¹).inv_left).eq, ← mul_assoc (Y * X) z⁻¹,
          ← ((hz (Y * X)).inv_left).eq]
        group
      rw [e', hzdef, ← map_inv, ← Algebra.algebraMap_eq_smul_one]
      rfl)
  exact ⟨f, ⟨hT', hX', hY'⟩, fun g hg => algHom_eq_of_generators g f (hg.1.trans hT'.symm)
    (hg.2.1.trans hX'.symm) (hg.2.2.trans hY'.symm)⟩

open DAHA.RankOne (DifferenceAlgebra toDifferenceAlgebra deformedAlgebra sphericalAlgebra
  affineHeckeOperator spherePart) in
/-- At trivial parameters the algebra lands onto the deformed algebra. -/
theorem mem_deformedAlgebra_one_iff (A : ℂˣ) (x : DifferenceAlgebra ℂ A) :
    x ∈ deformedAlgebra A 1 1 ↔
      ∃ a : Cherednik ℂ (A ^ 2) 1, toDifferenceAlgebra A (toCrossedProduct A a) = x := by
  have hT0 : affineHeckeOperator A (1 : ℂˣ) 1 =
      toDifferenceAlgebra A (DAHA.RankOne.s A * DAHA.RankOne.Y A) := by
    simp [affineHeckeOperator]
  constructor
  · intro hx
    obtain ⟨a, ha⟩ : x ∈ ((toDifferenceAlgebra A).comp (toCrossedProduct A)).range := by
      rw [DAHA.RankOne.deformedAlgebra_eq_adjoin] at hx
      refine Algebra.adjoin_le ?_ hx
      rintro y (rfl | rfl | rfl | rfl)
      exacts [⟨gen _ _ (.X false),
          congrArg (toDifferenceAlgebra A) (toCrossedProduct_gen_X A false)⟩,
        ⟨gen _ _ (.X true), congrArg (toDifferenceAlgebra A) (toCrossedProduct_gen_X A true)⟩,
        ⟨gen _ _ .T, congrArg (toDifferenceAlgebra A) (toCrossedProduct_gen_T A)⟩,
        ⟨gen _ _ .T * gen _ _ (.Y true), by
          rw [hT0]
          show toDifferenceAlgebra A (toCrossedProduct A _) = _
          rw [map_mul (toCrossedProduct A), toCrossedProduct_gen_T, toCrossedProduct_gen_Y]
          rfl⟩]
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    have hg : ∀ y ∈ ({toDifferenceAlgebra A (DAHA.RankOne.X A),
        toDifferenceAlgebra A (DAHA.RankOne.Xinv A), toDifferenceAlgebra A (DAHA.RankOne.s A),
        affineHeckeOperator A 1 1} : Set (DifferenceAlgebra ℂ A)),
        y ∈ deformedAlgebra A (1 : ℂˣ) 1 := fun y hy => by
      rw [DAHA.RankOne.deformedAlgebra_eq_adjoin]; exact Algebra.subset_adjoin hy
    have hs := hg (toDifferenceAlgebra A (DAHA.RankOne.s A)) (by simp)
    induction a using mul_induction with
    | h1 => rw [map_one, map_one]; exact one_mem _
    | hsmul r z hz => rw [map_smul, map_smul]; exact Subalgebra.smul_mem _ hz r
    | hadd z w hz hw => rw [map_add, map_add]; exact add_mem hz hw
    | hgen b z hz =>
      rw [map_mul, map_mul]
      refine mul_mem ?_ hz
      rcases b with _ | (_ | _) | (_ | _)
      · rw [toCrossedProduct_gen_T]; exact hs
      · rw [toCrossedProduct_gen_X]; exact hg _ (by simp [DAHA.RankOne.X])
      · rw [toCrossedProduct_gen_X]; exact hg _ (by simp [DAHA.RankOne.Xinv])
      · have e : toCrossedProduct A (gen (A ^ 2) 1 (.Y false)) =
            DAHA.RankOne.s A * DAHA.RankOne.Y A * DAHA.RankOne.s A := by
          rw [toCrossedProduct_gen_Y, DAHA.RankOne.Y, s_mul_ofTorus, mul_assoc, s_mul_s, mul_one,
            QuantumTorus.sigma_e]
          rfl
        rw [e, map_mul, ← hT0]
        exact mul_mem (hg _ (by simp)) hs
      · have e : toCrossedProduct A (gen (A ^ 2) 1 (.Y true)) =
            DAHA.RankOne.s A * (DAHA.RankOne.s A * DAHA.RankOne.Y A) := by
          rw [toCrossedProduct_gen_Y, ← mul_assoc, s_mul_s, one_mul]
          rfl
        rw [e, map_mul, ← hT0]
        exact mul_mem hs (hg _ (by simp))

/-- The spherical subalgebra at `t = 1` is the spherical subalgebra of the deformed algebra at
trivial parameters, read in the algebra of q-difference operators. -/
theorem spherical_eq_sphericalAlgebra (A : ℂˣ) (x : DAHA.RankOne.DifferenceAlgebra ℂ A) :
    x ∈ DAHA.RankOne.sphericalAlgebra A 1 1 ↔
      ∃ a ∈ spherical (A ^ 2) (1 : ℂˣ) isUnit_one_add_one,
        DAHA.RankOne.toDifferenceAlgebra A (toCrossedProduct A a) = x := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, rfl⟩ := (mem_deformedAlgebra_one_iff A b).1 hb
    exact ⟨_, symmetrizer_mul_mul_mem _ _ isUnit_one_add_one a, by
      simp only [map_mul, toCrossedProduct_symmetrizer]⟩
  · rintro ⟨a, ⟨b, rfl⟩, rfl⟩
    exact ⟨_, (mem_deformedAlgebra_one_iff A _).2 ⟨b, rfl⟩, by
      simp only [map_mul, toCrossedProduct_symmetrizer]⟩

/-- The product of two symmetric elements between idempotents. -/
theorem spherical_mul (A : ℂˣ) (v w : QuantumTorus.symmetricSubalgebra A detForm) :
    let e := symmetrizer (A ^ 2) (1 : ℂˣ) isUnit_one_add_one
    e * Cherednik.ofTorus A v * e * (e * Cherednik.ofTorus A w * e) =
      e * Cherednik.ofTorus A (v * w : QuantumTorus.symmetricSubalgebra A detForm) * e := by
  intro e
  have hee : e * e = e := symmetrizer_mul_self _ _ _
  have hcomm : e * Cherednik.ofTorus A w = Cherednik.ofTorus A w * e := by
    simp only [e, symmetrizer_one, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul,
      mul_one, gen_T_mul_ofTorus, show QuantumTorus.sigma A detForm
        (w : QuantumTorus ℂ A detForm) = w from w.2]
  rw [show e * Cherednik.ofTorus A v * e * (e * Cherednik.ofTorus A w * e) =
    e * Cherednik.ofTorus A v * (e * e) * (Cherednik.ofTorus A w * e) from by
      simp only [mul_assoc], hee, mul_assoc _ e, ← mul_assoc e (Cherednik.ofTorus A w), hcomm,
    Subalgebra.coe_mul, map_mul]
  simp only [mul_assoc, hee]

/-- At `A = ±1` the spherical subalgebra at `t = 1` is commutative. -/
theorem spherical_comm (A : ℂˣ) (hA : A ^ 2 = 1) {a b : Cherednik ℂ (A ^ 2) 1}
    (ha : a ∈ spherical (A ^ 2) (1 : ℂˣ) isUnit_one_add_one)
    (hb : b ∈ spherical (A ^ 2) (1 : ℂˣ) isUnit_one_add_one) : a * b = b * a := by
  obtain ⟨v, rfl⟩ := spherical_eq_symmetric A isUnit_one_add_one ha
  obtain ⟨w, rfl⟩ := spherical_eq_symmetric A isUnit_one_add_one hb
  have hcomm : ∀ x y : QuantumTorus ℂ A detForm, x * y = y * x := by
    intro x y
    refine LinearMap.congr_fun (QuantumTorus.linearMap_ext (q := A) (ω := detForm)
      (f := LinearMap.mulRight ℂ y) (g := LinearMap.mulLeft ℂ y) fun a => ?_) x
    show QuantumTorus.e A detForm a * y = y * QuantumTorus.e A detForm a
    refine LinearMap.congr_fun (QuantumTorus.linearMap_ext (q := A) (ω := detForm)
      (f := LinearMap.mulLeft ℂ (QuantumTorus.e A detForm a))
      (g := LinearMap.mulRight ℂ (QuantumTorus.e A detForm a)) fun b => ?_) y
    show QuantumTorus.e A detForm a * QuantumTorus.e A detForm b =
      QuantumTorus.e A detForm b * QuantumTorus.e A detForm a
    rw [QuantumTorus.e_mul_e, QuantumTorus.e_mul_e, add_comm b a,
      show A ^ detForm a b = A ^ detForm b a from by
        rw [show detForm a b = detForm b a + 2 * detForm a b by simp only [detForm_apply]; ring,
          zpow_add, zpow_mul, show A ^ (2 : ℤ) = 1 from (zpow_natCast A 2).trans hA, one_zpow,
          mul_one]]
  rw [spherical_mul, spherical_mul, show v * w = w * v from Subtype.ext (hcomm _ _)]

/-- At `A = 2` it is not commutative: `X + X⁻¹` and `Y + Y⁻¹` between idempotents. -/
theorem spherical_not_comm :
    ∃ a ∈ spherical ((Units.mk0 2 two_ne_zero : ℂˣ) ^ 2) (1 : ℂˣ) isUnit_one_add_one,
      ∃ b ∈ spherical ((Units.mk0 2 two_ne_zero : ℂˣ) ^ 2) (1 : ℂˣ) isUnit_one_add_one,
        a * b ≠ b * a := by
  set A : ℂˣ := Units.mk0 2 two_ne_zero with hA
  let v := QuantumTorus.threaded (R := ℂ) A detForm (1, 0)
  let w := QuantumTorus.threaded (R := ℂ) A detForm (0, 1)
  refine ⟨_, symmetrizer_mul_mul_mem _ _ _ (Cherednik.ofTorus A v), _,
    symmetrizer_mul_mul_mem _ _ _ (Cherednik.ofTorus A w), fun h => ?_⟩
  rw [spherical_mul, spherical_mul] at h
  have key : ∀ u : QuantumTorus.symmetricSubalgebra A detForm,
      DAHA.RankOne.spherePart A (toCrossedProduct A (symmetrizer (A ^ 2) (1 : ℂˣ)
        isUnit_one_add_one * Cherednik.ofTorus A u *
        symmetrizer (A ^ 2) (1 : ℂˣ) isUnit_one_add_one)) = Cherednik.swapCoordinates A u :=
    fun u => by
      rw [map_mul (toCrossedProduct A), map_mul (toCrossedProduct A), toCrossedProduct_symmetrizer,
        toCrossedProduct_ofTorus,
        ← coe_swapCoordinates, DAHA.RankOne.half_comm, mul_assoc, DAHA.RankOne.half_mul_half,
        DAHA.RankOne.spherePart_ofTorus_mul_half]
  have h' := congrArg (fun z => Cherednik.swapCoordinates A
    (DAHA.RankOne.spherePart A (toCrossedProduct A z))) h
  simp only [key, Cherednik.swapCoordinates_swapCoordinates] at h'
  have h'' := congrArg (fun z : QuantumTorus.symmetricSubalgebra A detForm =>
    QuantumTorus.coeff A detForm (z : QuantumTorus ℂ A detForm) (1, 1)) h'
  simp [v, w, QuantumTorus.coe_threaded, add_mul, mul_add, QuantumTorus.e_mul_e,
    QuantumTorus.coeff_e, detForm_apply, hA] at h''
  norm_num at h''

/-- At `q = 1` the spherical algebra is commutative, for every `t`. -/
theorem spherical_comm_of_q_one (t : Rˣ) (h : IsUnit ((t : R) + ↑t⁻¹))
    {a b : Cherednik R 1 t} (ha : a ∈ spherical 1 t h) (hb : b ∈ spherical 1 t h) :
    a * b = b * a := by
  set T := gen (1 : Rˣ) t .T
  set X := gen (1 : Rˣ) t (.X false)
  set X' := gen (1 : Rˣ) t (.X true)
  set Y := gen (1 : Rˣ) t (.Y false)
  set Y' := gen (1 : Rˣ) t (.Y true)
  set e := symmetrizer (1 : Rˣ) t h
  set c : R := (t : R) - ↑t⁻¹ with hc
  set T' := T - c • (1 : Cherednik R 1 t) with hT'def
  have hTT : T * T = c • T + 1 := gen_T_mul_gen_T
  have hTi : T * T' = 1 := by rw [hT'def, mul_sub, hTT, mul_smul_comm, mul_one]; abel
  have hiT : T' * T = 1 := by rw [hT'def, sub_mul, hTT, smul_mul_assoc, one_mul]; abel
  have hX : X * X' = 1 := (unitX 1 t).mul_inv
  have hX₂ : X' * X = 1 := (unitX 1 t).inv_mul
  have hY : Y * Y' = 1 := (unitY 1 t).mul_inv
  have hY₂ : Y' * Y = 1 := (unitY 1 t).inv_mul
  have hTXT : T * X * T = X' := by
    have := mk_rel (1 : Rˣ) t Rel.T_X_T
    rw [map_mul, map_mul] at this
    exact this
  have hTYT : T * Y' * T = Y := by
    have := mk_rel (1 : Rˣ) t Rel.T_Yinv_T
    rw [map_mul, map_mul] at this
    exact this
  have hcom : Y * X * (T * T) = X * Y := by
    have h0 : Y' * X' * Y * X * (T * T) = 1 := by
      have := mk_rel (1 : Rˣ) t Rel.commutator
      simp only [map_mul, Units.val_one, map_one] at this
      exact this
    calc Y * X * (T * T) = X * Y * (Y' * X' * Y * X * (T * T)) := by
          simp only [← mul_assoc]
          rw [mul_assoc X Y Y', hY, mul_one, hX, one_mul]
      _ = X * Y := by rw [h0, mul_one]
  have hTX : T * X = X' * T' := by rw [← hTXT, mul_assoc, hTi, mul_one]
  have hXT : X * T = T' * X' := by rw [← hTXT, ← mul_assoc, ← mul_assoc, hiT, one_mul]
  have hTY : T * Y' = Y * T' := by rw [← hTYT, mul_assoc, hTi, mul_one]
  have hYT : Y' * T = T' * Y := by rw [← hTYT, ← mul_assoc, ← mul_assoc, hiT, one_mul]
  have hXY : X * Y = c • (Y * X * T) + Y * X := by
    rw [← hcom, hTT, mul_add, mul_smul_comm, mul_one]
  have hX'Y : X' * Y = Y * X' - c • (Y * X * T) := by
    have h1 : X' * Y * (X * (T * T)) = Y := by
      rw [mul_assoc, ← mul_assoc Y, hcom, ← mul_assoc, hX₂, one_mul]
    have h2 : X' * Y = Y * (T' * (T' * X')) := by
      conv_rhs => rw [← h1]
      simp only [mul_assoc]
      rw [← mul_assoc T T', hTi, one_mul, ← mul_assoc T T', hTi, one_mul, hX, mul_one]
    rw [h2, ← hXT, hT'def, sub_mul, smul_mul_assoc, one_mul, mul_sub, mul_smul_comm, ← mul_assoc,
      ← mul_assoc, mul_assoc Y X T, mul_assoc Y T X, mul_assoc Y (T * X) T, hTXT]
  have hY'X : Y' * X = X * Y' + c • (Y * X * T) := by
    have h1 : Y' * X = X * (T * T) * Y' := by
      calc Y' * X = Y' * (X * Y) * Y' := by rw [mul_assoc, mul_assoc X, hY, mul_one]
        _ = X * (T * T) * Y' := by rw [← hcom]; simp only [← mul_assoc, hY₂, one_mul]
    rw [h1, hTT, mul_add, mul_one, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc X T, hTY,
      ← mul_assoc, ← hcom, mul_assoc (Y * X), mul_assoc T T T', hTi, mul_one, add_comm]
  let x := X + X'
  let y := Y + Y'
  have hxT : Commute x T := by
    show (X + X') * T = T * (X + X')
    rw [add_mul, mul_add, hXT, hTX, hT'def]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    abel
  have hyT : Commute y T := by
    show (Y + Y') * T = T * (Y + Y')
    rw [add_mul, mul_add, hYT, hTY, hT'def]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    abel
  have hxY : Commute x Y := by
    show (X + X') * Y = Y * (X + X')
    rw [add_mul, mul_add, hXY, hX'Y]
    abel
  have hyX : Commute y X := by
    show (Y + Y') * X = X * (Y + Y')
    rw [add_mul, mul_add, hXY, hY'X]
    abel
  have hxX : Commute x X := ((Commute.refl X).add_left (by show X' * X = X * X'; rw [hX, hX₂]))
  have hyY : Commute y Y := ((Commute.refl Y).add_left (by show Y' * Y = Y * Y'; rw [hY, hY₂]))
  have hcen : ∀ z, Commute z T → Commute z X → Commute z Y →
      z ∈ Subalgebra.center R (Cherednik R 1 t) := fun z zT zX zY => by
    rw [Subalgebra.mem_center_iff]
    intro w
    induction w using mul_induction with
    | h1 => rw [one_mul, mul_one]
    | hsmul r w hw => rw [smul_mul_assoc, mul_smul_comm, hw]
    | hadd v w hv hw => rw [add_mul, mul_add, hv, hw]
    | hgen g w hw =>
      rw [mul_assoc, hw, ← mul_assoc, ← mul_assoc]
      congr 1
      rcases g with _ | (_ | _) | (_ | _)
      · exact zT.eq.symm
      · exact zX.eq.symm
      · exact (Commute.units_inv_right (u := unitX 1 t) zX).eq.symm
      · exact zY.eq.symm
      · exact (Commute.units_inv_right (u := unitY 1 t) zY).eq.symm
  let Z := Subalgebra.center R (Cherednik R 1 t)
  let cx : Z := ⟨x, hcen x hxT hxX hxY⟩
  let cy : Z := ⟨y, hcen y hyT hyX hyY⟩
  let cr : R → Z := algebraMap R Z
  have hTe : T * e = (t : R) • e := T_mul_symmetrizer 1 t h
  have hT'e : T' * e = ((t⁻¹ : Rˣ) : R) • e := by
    rw [hT'def, sub_mul, hTe, smul_mul_assoc, one_mul, ← sub_smul, hc, sub_sub_cancel]
  let N : Submodule Z (Cherednik R 1 t) := Submodule.span Z {e, X * e, Y * e, X * (Y * e)}
  have hN : ∀ (z : Z) v, v ∈ N → (z : Cherednik R 1 t) * v ∈ N := fun z v hv => N.smul_mem z hv
  have hR : ∀ (r : R) v, v ∈ N → r • v ∈ N := fun r v hv => by
    rw [Algebra.smul_def]; exact hN (cr r) v hv
  have m₀ : e ∈ N := Submodule.subset_span (by simp)
  have m₁ : X * e ∈ N := Submodule.subset_span (by simp)
  have m₂ : Y * e ∈ N := Submodule.subset_span (by simp)
  have m₃ : X * (Y * e) ∈ N := Submodule.subset_span (by simp)
  have closed : ∀ g : Cherednik R 1 t, g * e ∈ N → g * (X * e) ∈ N → g * (Y * e) ∈ N →
      g * (X * (Y * e)) ∈ N → ∀ v ∈ N, g * v ∈ N := fun g g₀ g₁ g₂ g₃ v hv => by
    induction hv using Submodule.span_induction with
    | mem v hv => rcases hv with rfl | rfl | rfl | rfl <;> assumption
    | zero => simp
    | add v w _ _ hv hw => rw [mul_add]; exact N.add_mem hv hw
    | smul z v _ hv =>
      show g * ((z : Cherednik R 1 t) * v) ∈ N
      rw [← mul_assoc, (Subalgebra.mem_center_iff.1 z.2 g), mul_assoc]
      exact hN z _ hv
  have hX'v : ∀ v, X' * v = (cx : Cherednik R 1 t) * v - X * v := fun v => by
    show X' * v = (X + X') * v - X * v
    rw [add_mul]; abel
  have hY'v : ∀ v, Y' * v = (cy : Cherednik R 1 t) * v - Y * v := fun v => by
    show Y' * v = (Y + Y') * v - Y * v
    rw [add_mul]; abel
  have hYYe : Y * (Y * e) = (cy : Cherednik R 1 t) * (Y * e) - e := by
    rw [eq_sub_iff_add_eq]
    show _ = (Y + Y') * (Y * e)
    rw [add_mul, ← mul_assoc Y', hY₂, one_mul]
  have hXX : ∀ v, X * (X * v) = (cx : Cherednik R 1 t) * (X * v) - v := fun v => by
    rw [eq_sub_iff_add_eq]
    show _ = (X + X') * (X * v)
    rw [add_mul, ← mul_assoc X', hX₂, one_mul]
  have hXe : ∀ v ∈ N, X * v ∈ N := closed X m₁ (by rw [hXX]; exact N.sub_mem (hN _ _ m₁) m₀) m₃
    (by rw [hXX]; exact N.sub_mem (hN _ _ m₃) m₂)
  have hYX : ∀ v, Y * (X * v) = X * (Y * (T' * (T' * v))) := fun v => by
    rw [← mul_assoc X, ← hcom]
    simp only [mul_assoc]
    rw [← mul_assoc T T', hTi, one_mul, ← mul_assoc T T', hTi, one_mul]
  have hYe : ∀ v ∈ N, Y * v ∈ N := by
    refine closed Y m₂ ?_ ?_ ?_
    · rw [hYX, hT'e, mul_smul_comm, hT'e, smul_smul, mul_smul_comm, mul_smul_comm]
      exact hR _ _ m₃
    · rw [hYYe]; exact N.sub_mem (hN _ _ m₂) m₀
    · have h1 : T' * (T' * (Y * e)) = Y * e - (c * t) • (Y' * e) := by
        rw [show T' * (Y * e) = (t : R) • (Y' * e) by
          rw [← mul_assoc, ← hYT, mul_assoc, hTe, mul_smul_comm]]
        rw [hT'def, sub_mul, smul_mul_assoc, one_mul, smul_smul, mul_smul_comm, ← mul_assoc, hTY,
          mul_assoc, hT'e, mul_smul_comm, smul_smul, Units.mul_inv, one_smul]
      rw [hYX, h1, mul_sub, hYYe, mul_smul_comm, ← mul_assoc Y Y', hY, one_mul, mul_sub, mul_sub,
        mul_smul_comm, ← mul_assoc X, Subalgebra.mem_center_iff.1 cy.2 X, mul_assoc]
      exact N.sub_mem (N.sub_mem (hN _ _ m₃) m₁) (hR _ _ m₁)
  have hX'e : ∀ v ∈ N, X' * v ∈ N := fun v hv => by
    rw [hX'v]; exact N.sub_mem (hN _ _ hv) (hXe v hv)
  have hY'e : ∀ v ∈ N, Y' * v ∈ N := fun v hv => by
    rw [hY'v]; exact N.sub_mem (hN _ _ hv) (hYe v hv)
  have hTe' : ∀ v ∈ N, T * v ∈ N := by
    refine closed T (hTe ▸ hR _ _ m₀) ?_ ?_ ?_
    · rw [← mul_assoc, hTX, mul_assoc, hT'e, mul_smul_comm]
      exact hR _ _ (hX'e e m₀)
    · rw [show T * (Y * e) = (cy : Cherednik R 1 t) * (T * e) - T * (Y' * e) by
        rw [← mul_assoc (cy : Cherednik R 1 t), hyT.eq, mul_assoc, ← mul_sub, add_mul]
        congr 1
        abel]
      refine N.sub_mem (hN _ _ (hTe ▸ hR _ _ m₀)) ?_
      rw [← mul_assoc, hTY, mul_assoc, hT'e, mul_smul_comm]
      exact hR _ _ m₂
    · rw [← mul_assoc, hTX, mul_assoc, ← mul_assoc T', ← hYT, mul_assoc, hTe, mul_smul_comm,
        mul_smul_comm]
      exact hR _ _ (hX'e _ (hY'e _ m₀))
  have hall : ∀ g : Cherednik R 1 t, g * e ∈ N := fun g => by
    induction g using mul_induction with
    | h1 => rw [one_mul]; exact m₀
    | hsmul r w hw => rw [smul_mul_assoc]; exact hR r _ hw
    | hadd v w hv hw => rw [add_mul]; exact N.add_mem hv hw
    | hgen g w hw =>
      rw [mul_assoc]
      rcases g with _ | (_ | _) | (_ | _)
      exacts [hTe' _ hw, hXe _ hw, hX'e _ hw, hYe _ hw, hY'e _ hw]
  have heT : e * T = (t : R) • e := by
    have h1 : Commute e T := (Commute.add_left (Commute.refl T)
      (Algebra.commutes _ T)).smul_left _
    rw [h1.eq, hTe]
  have hee : e * e = e := symmetrizer_mul_self 1 t h
  -- `e X e` and `e Y e` are central multiples of `e`
  let K : Submodule Z (Cherednik R 1 t) := Submodule.span Z {e, e * (X * (Y * e))}
  have kR : ∀ (r : R) v, v ∈ K → r • v ∈ K := fun r v hv => by
    rw [Algebra.smul_def]; exact K.smul_mem (cr r) hv
  have ke : e ∈ K := Submodule.subset_span (by simp)
  have cancel : ∀ v, ((t : R) + ↑t⁻¹) • v ∈ K → v ∈ K := fun v hv => by
    have := kR ((h.unit⁻¹ : Rˣ) : R) _ hv
    rwa [smul_smul, h.val_inv_mul, one_smul] at this
  have kX : e * (X * e) ∈ K := cancel _ <| by
    have h1 : e * (X' * e) = ((t : R) * t) • (e * (X * e)) := by
      rw [← hTXT]
      simp only [mul_assoc]
      rw [hTe, mul_smul_comm, mul_smul_comm, mul_smul_comm, ← mul_assoc, heT, smul_mul_assoc,
        smul_smul]
    have h2 : (1 + (t : R) * t) • (e * (X * e)) = (cx : Cherednik R 1 t) * e := by
      rw [add_smul, one_smul, ← h1, ← mul_add, ← add_mul, ← mul_assoc]
      rw [show X + X' = (cx : Cherednik R 1 t) from rfl, Subalgebra.mem_center_iff.1 cx.2 e,
        mul_assoc, hee]
    rw [show ((t : R) + ↑t⁻¹) = ↑t⁻¹ * (1 + (t : R) * t) by
      rw [mul_add, mul_one, ← mul_assoc, Units.inv_mul, one_mul, add_comm], ← smul_smul, h2]
    exact kR _ _ (K.smul_mem cx ke)
  have kY : e * (Y * e) ∈ K := cancel _ <| by
    have h1 : e * (Y * e) = ((t : R) * t) • (e * (Y' * e)) := by
      rw [← hTYT]
      simp only [mul_assoc]
      rw [hTe, mul_smul_comm, mul_smul_comm, mul_smul_comm, ← mul_assoc, heT, smul_mul_assoc,
        smul_smul]
    have h2 : (cy : Cherednik R 1 t) * e = (1 + (t : R) * t) • (e * (Y' * e)) := by
      rw [add_smul, one_smul, ← h1, ← mul_add, ← add_mul, ← mul_assoc, add_comm]
      rw [show Y + Y' = (cy : Cherednik R 1 t) from rfl, Subalgebra.mem_center_iff.1 cy.2 e,
        mul_assoc, hee]
    rw [h1, smul_smul, show ((t : R) + ↑t⁻¹) * ((t : R) * t) = (t : R) * (1 + (t : R) * t) by
      linear_combination (t : R) * t.inv_mul, ← smul_smul, ← h2]
    exact kR _ _ (K.smul_mem cy ke)
  have hK : ∀ v ∈ N, e * v ∈ K := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      rcases hv with rfl | rfl | rfl | rfl
      exacts [hee.symm ▸ ke, kX, kY, Submodule.subset_span (by simp)]
    | zero => simp
    | add v w _ _ hv hw => rw [mul_add]; exact K.add_mem hv hw
    | smul z v _ hv =>
      show e * ((z : Cherednik R 1 t) * v) ∈ K
      rw [← mul_assoc, Subalgebra.mem_center_iff.1 z.2 e, mul_assoc]
      exact K.smul_mem z hv
  have comm : ∀ v ∈ K, ∀ w ∈ K, v * w = w * v := by
    have base : ∀ v ∈ ({e, e * (X * (Y * e))} : Set (Cherednik R 1 t)), ∀ w ∈ K,
        v * w = w * v := fun v hv w hw => by
      induction hw using Submodule.span_induction with
      | mem w hw =>
        rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
          simp only [mul_assoc, hee] <;> simp only [← mul_assoc, hee]
      | zero => simp
      | add w w' _ _ hw hw' => rw [mul_add, add_mul, hw, hw']
      | smul z w _ hw =>
        show v * ((z : Cherednik R 1 t) * w) = (z : Cherednik R 1 t) * w * v
        rw [← mul_assoc, Subalgebra.mem_center_iff.1 z.2 v, mul_assoc, hw, ← mul_assoc]
    intro v hv w hw
    induction hv using Submodule.span_induction with
    | mem v hv => exact base v hv w hw
    | zero => simp
    | add v v' _ _ hv hv' => rw [mul_add, add_mul, hv, hv']
    | smul z v _ hv =>
      show (z : Cherednik R 1 t) * v * w = w * ((z : Cherednik R 1 t) * v)
      rw [mul_assoc, hv, ← mul_assoc, ← Subalgebra.mem_center_iff.1 z.2 w, mul_assoc]
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  refine comm _ ?_ _ ?_ <;> rw [mul_assoc] <;> exact hK _ (hall _)

open LaurentPolynomial in
/-- The polynomial representation at `t = 1`: `X` multiplies, `T` inverts the variable and `Y`
scales it by `q = A²`. The spherical subalgebra takes every polynomial to a symmetric one, the
idempotent fixes these, and `Y + Y⁻¹` between idempotents has `X + X⁻¹` as an eigenvector. -/
theorem exists_polynomialRepresentation (A : ℂˣ) :
    ∃ φ : Cherednik ℂ (A ^ 2) 1 →ₐ[ℂ] Module.End ℂ ℂ[T;T⁻¹],
      (∀ f, φ (gen _ _ (.X false)) f = T 1 * f) ∧
      (∀ f, φ (gen _ _ .T) f = invert f) ∧
      (∀ a ∈ spherical (A ^ 2) (1 : ℂˣ) isUnit_one_add_one, ∀ f, invert (φ a f) = φ a f) ∧
      (∀ f, invert f = f → φ (symmetrizer (A ^ 2) 1 isUnit_one_add_one) f = f) ∧
      φ (symmetrizer (A ^ 2) 1 isUnit_one_add_one *
          Cherednik.ofTorus A (QuantumTorus.threaded A detForm (1, 0)) *
          symmetrizer (A ^ 2) 1 isUnit_one_add_one) (T 1 + T (-1)) =
        ((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2) • (T 1 + T (-1)) := by
  let Tu : (Module.End ℂ ℂ[T;T⁻¹])ˣ := ⟨(invert (R := ℂ)).toLinearMap,
    (invert (R := ℂ)).toLinearMap, LinearMap.ext fun f => involutive_invert f,
    LinearMap.ext fun f => involutive_invert f⟩
  let Xu : (Module.End ℂ ℂ[T;T⁻¹])ˣ := ⟨LinearMap.mulLeft ℂ (T 1), LinearMap.mulLeft ℂ (T (-1)),
    LinearMap.ext fun f => by simp [← mul_assoc],
    LinearMap.ext fun f => by simp [← mul_assoc]⟩
  let Yu : (Module.End ℂ ℂ[T;T⁻¹])ˣ := ⟨(DAHA.RankOne.scaleVar (A ^ 2)).toLinearMap,
    (DAHA.RankOne.scaleVar (A ^ 2)⁻¹).toLinearMap,
    LinearMap.ext fun f => by
      simpa using DAHA.RankOne.scaleVar_scaleVar_inv ((A ^ 2)⁻¹) f,
    LinearMap.ext fun f => DAHA.RankOne.scaleVar_scaleVar_inv (A ^ 2) f⟩
  have hYT : ∀ (c : ℂˣ) (f : ℂ[T;T⁻¹]),
      invert (DAHA.RankOne.scaleVar c (invert f)) = DAHA.RankOne.scaleVar c⁻¹ f := by
    intro c f
    induction f using LaurentPolynomial.induction_on' with
    | add f g hf hg => simp [hf, hg]
    | C_mul_T n a =>
      rw [← smul_eq_C_mul]
      simp [DAHA.RankOne.scaleVar_T, inv_zpow']
  obtain ⟨φ, hT, hX, hY⟩ := exists_algHom (q := A ^ 2) (t := (1 : ℂˣ)) Tu Xu Yu
    (LinearMap.ext fun f => by simp [Tu, involutive_invert f]; abel)
    (Units.ext (LinearMap.ext fun f => by simp [Tu, Xu, involutive_invert f]))
    (Units.ext (LinearMap.ext fun f => by simpa [Tu, Yu] using hYT ((A ^ 2)⁻¹) f))
    (by
      rw [show Tu ^ 2 = 1 from (sq Tu).trans
        (Units.ext (LinearMap.ext fun f => involutive_invert f)), mul_one]
      refine LinearMap.ext fun f => ?_
      simp only [Xu, Yu, Units.val_mul, Units.inv_mk, Module.End.mul_apply,
        Module.End.one_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply,
        AlgHom.toLinearMap_apply]
      rw [map_mul, DAHA.RankOne.scaleVar_scaleVar_inv, DAHA.RankOne.scaleVar_T, inv_zpow', neg_neg,
        zpow_one, smul_mul_assoc, ← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul])
  have hTf : ∀ f, φ (gen _ _ .T) f = invert f := fun f => LinearMap.congr_fun hT f
  have he : ∀ f, φ (symmetrizer (A ^ 2) 1 isUnit_one_add_one) f =
      (1 / 2 : ℂ) • (f + invert f) := fun f => by
    rw [symmetrizer_one, map_smul, map_add, map_one, LinearMap.smul_apply, LinearMap.add_apply,
      Module.End.one_apply, hTf]
  have hfix : ∀ f, invert f = f → φ (symmetrizer (A ^ 2) 1 isUnit_one_add_one) f = f :=
    fun f hf => by rw [he, hf, ← two_smul ℂ f, smul_smul]; norm_num
  refine ⟨φ, fun f => LinearMap.congr_fun hX f, hTf, fun a ha f => ?_, hfix, ?_⟩
  · rw [← (symmetrizer_mul_of_mem _ _ _ ha).1, map_mul, Module.End.mul_apply, he,
      map_smul, map_add, involutive_invert, add_comm]
  · have hsym : invert (T 1 + T (-1) : ℂ[T;T⁻¹]) = T 1 + T (-1) := by simp [add_comm]
    have hYi : ∀ f, φ (gen _ _ (.Y true)) f = DAHA.RankOne.scaleVar (A ^ 2)⁻¹ f := fun f => by
      have := congrArg Units.val (show Units.map φ.toMonoidHom (unitY (A ^ 2) 1) = Yu from
        Units.ext hY)
      have hi : φ (gen _ _ (.Y true)) = ((Yu⁻¹ : _ˣ) : Module.End ℂ ℂ[T;T⁻¹]) := by
        rw [show Yu = Units.map φ.toMonoidHom (unitY (A ^ 2) 1) from (Units.ext hY).symm,
          ← map_inv]
        rfl
      rw [hi]
      rfl
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hfix _ hsym,
      (ofTorus_threaded A).1, map_add φ, LinearMap.add_apply, hYi,
      show φ (gen _ _ (.Y false)) = (Yu : Module.End ℂ ℂ[T;T⁻¹]) from hY]
    have e : (DAHA.RankOne.scaleVar (A ^ 2) (T 1 + T (-1)) +
        DAHA.RankOne.scaleVar (A ^ 2)⁻¹ (T 1 + T (-1)) : ℂ[T;T⁻¹]) =
        ((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2) • (T 1 + T (-1)) := by
      simp only [map_add, DAHA.RankOne.scaleVar_T, zpow_neg, zpow_one, inv_inv,
        ← inv_pow, Units.val_pow_eq_pow_val]
      module
    show φ _ (DAHA.RankOne.scaleVar (A ^ 2) _ + _) = _
    rw [e, map_smul, hfix _ hsym]

end PresentedSanity

end
