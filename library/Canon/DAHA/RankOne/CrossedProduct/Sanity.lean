import Canon.DAHA.RankOne.CrossedProduct
import Mathlib.Algebra.SkewMonoidAlgebra.Lift
import Mathlib.Algebra.Order.Field.Rat

/-!
# Tests for the crossed product of the quantum torus with its inversion

* The generators satisfy `X Y = q² Y X`, `s² = 1`, `s X = X⁻¹ s`, `s Y = Y⁻¹ s`.
* Every element is `a + b s` for unique `a`, `b` in the quantum torus.
* The symmetrizer is an idempotent fixed by `s`, neither `0` nor `1`.
* At `q = 2` neither `X` and `Y` nor `X` and `s` commute.
-/

noncomputable section

namespace CrossedProductSanity

open Skein DAHA.RankOne LaurentPolynomial

variable {R : Type*} [CommRing R] (q : Rˣ)

theorem ofTorus_eq_single (a : QuantumTorus R q detForm) :
    ofTorus q a = SkewMonoidAlgebra.single 1 a := rfl

theorem smul_s_eq (a : QuantumTorus R q detForm) :
    Multiplicative.ofAdd (1 : ZMod 2) • a = QuantumTorus.sigma q detForm a := rfl

/-- `s` moves the quantum torus across by the inversion of both variables. -/
theorem s_mul_ofTorus (a : QuantumTorus R q detForm) :
    s q * ofTorus q a = ofTorus q (QuantumTorus.sigma q detForm a) * s q := by
  simp [s, ofTorus_eq_single, SkewMonoidAlgebra.single_mul_single, smul_s_eq]

theorem s_mul_s : s q * s q = 1 := by
  simp only [s, SkewMonoidAlgebra.single_mul_single, smul_one, mul_one, SkewMonoidAlgebra.one_def]
  congr 1

theorem s_mul_X : s q * X q = Xinv q * s q := by
  rw [X, s_mul_ofTorus, QuantumTorus.sigma_e, Xinv]
  rfl

theorem s_mul_Y :
    s q * Y q = ofTorus q (QuantumTorus.e q detForm (0, -1)) * s q := by
  rw [Y, s_mul_ofTorus, QuantumTorus.sigma_e]
  rfl

theorem X_mul_Y : X q * Y q = ((q ^ 2 : Rˣ) : R) • (Y q * X q) := by
  rw [X, Y, ← map_mul, ← map_mul, ← map_smul, QuantumTorus.e_mul_e_comm]
  rw [show detForm ((1, 0) : ℤ × ℤ) ((0, 1) : ℤ × ℤ) - detForm ((0, 1) : ℤ × ℤ) ((1, 0) : ℤ × ℤ)
    = (2 : ℕ) from rfl, zpow_natCast]

theorem X_mul_Xinv : X q * Xinv q = 1 := by
  rw [X, Xinv, ← map_mul, QuantumTorus.e_mul_e]
  simp [show detForm ((1, 0) : ℤ × ℤ) ((-1, 0) : ℤ × ℤ) = 0 from rfl, ← Prod.zero_eq_mk,
    QuantumTorus.e_zero]

/-- `e (1, 1)` is `q⁻¹ X Y`. -/
theorem ofTorus_e_one_one :
    ofTorus q (QuantumTorus.e q detForm (1, 1)) = ((q⁻¹ : Rˣ) : R) • (X q * Y q) := by
  rw [X, Y, ← map_mul, ← map_smul, QuantumTorus.e_mul_e, smul_smul]
  simp [show detForm ((1, 0) : ℤ × ℤ) ((0, 1) : ℤ × ℤ) = 1 from rfl]

theorem evalX_T_one : evalX q (T 1) = X q := by
  simp only [evalX, AlgHom.comp_apply, X]
  congr 1
  exact (AddMonoidAlgebra.lift_single _ _ _).trans (one_smul R _)

theorem evalX_T_neg_one : evalX q (T (-1)) = Xinv q := by
  simp only [evalX, AlgHom.comp_apply, Xinv]
  congr 1
  exact (AddMonoidAlgebra.lift_single _ _ _).trans (one_smul R _)

/-- The crossed product is the free sum of two copies of the quantum torus. -/
theorem existsUnique_eq_add (x : CrossedProduct R q) :
    ∃! p : QuantumTorus R q detForm × QuantumTorus R q detForm,
      x = ofTorus q p.1 + ofTorus q p.2 * s q := by
  have hc : ∀ a b : QuantumTorus R q detForm, ofTorus q a + ofTorus q b * s q =
      SkewMonoidAlgebra.single 1 a +
        SkewMonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) b := by
    intro a b
    simp [s, ofTorus_eq_single, SkewMonoidAlgebra.single_mul_single]
  refine ⟨(x.coeff 1, x.coeff (Multiplicative.ofAdd 1)), ?_, fun p hp => ?_⟩
  · simp only [hc]
    ext g
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) g.toAdd with h | h
    · obtain rfl : g = 1 := h
      simp
    · obtain rfl : g = Multiplicative.ofAdd 1 := h
      simp
  · simp only [hc] at hp
    simp [hp]

theorem s_ne_ofTorus [Nontrivial R] (a : QuantumTorus R q detForm) : s q ≠ ofTorus q a := by
  intro h
  have : Nontrivial (QuantumTorus R q detForm) := ⟨⟨_, _, QuantumTorus.e_ne_zero (0 : ℤ × ℤ)⟩⟩
  have := congrArg (fun x : CrossedProduct R q => x.coeff (Multiplicative.ofAdd 1)) h
  simp [s, ofTorus_eq_single] at this

/-- The monomial `e (a, b)` on Laurent polynomials: `T n ↦ q ^ (-a b - 2 b n) T (n + a)`. -/
def monomialOp (v : ℤ × ℤ) : Module.End R R[T;T⁻¹] :=
  Finsupp.linearCombination R
      (fun n : ℤ => ((q ^ (-(v.1 * v.2) - 2 * v.2 * n) : Rˣ) : R) • T (n + v.1)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

theorem monomialOp_T (v : ℤ × ℤ) (n : ℤ) : monomialOp q v (T n) =
    ((q ^ (-(v.1 * v.2) - 2 * v.2 * n) : Rˣ) : R) • T (n + v.1) := by
  show Finsupp.linearCombination R _ (Finsupp.single n 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

theorem endomorphism_ext {f g : Module.End R R[T;T⁻¹]} (h : ∀ n, f (T n) = g (T n)) : f = g := by
  refine LinearMap.ext fun p => ?_
  induction p using LaurentPolynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | C_mul_T n a => rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, map_smul, h]

/-- The quantum torus by multiplication and shifts of Laurent polynomials. -/
def torusRep : QuantumTorus R q detForm →ₐ[R] Module.End R R[T;T⁻¹] :=
  QuantumTorus.lift (monomialOp q)
    (fun a b => endomorphism_ext fun n => by
      rw [Module.End.mul_apply, LinearMap.smul_apply, monomialOp_T, map_smul, monomialOp_T,
        monomialOp_T, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, ← zpow_add,
        ← zpow_add, Prod.fst_add, Prod.snd_add, show detForm a b = a.1 * b.2 - a.2 * b.1 from rfl]
      congr 1
      · congr 2; ring
      · congr 1; ring)
    (endomorphism_ext fun n => by simp [monomialOp_T])

/-- The involution by `T n ↦ T (-n)`, as an action of the group of order two. -/
def inversionRep : Multiplicative (ZMod 2) →* Module.End R R[T;T⁻¹] where
  toFun g := if g = 1 then 1 else (invert (R := R)).toAlgHom.toLinearMap
  map_one' := if_pos rfl
  map_mul' g h := by
    have key : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = Multiplicative.ofAdd 1 := fun g =>
      (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) g.toAdd
    have h1 : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide
    have h2 : (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) = 1 := by
      decide
    rcases key g with rfl | rfl <;> rcases key h with rfl | rfl <;>
      simp [h1, h2, Module.End.one_eq_id] <;> exact endomorphism_ext fun n => by simp

/-- The polynomial representation of the crossed product. -/
def polynomialRep : CrossedProduct R q →ₐ[R] Module.End R R[T;T⁻¹] :=
  SkewMonoidAlgebra.liftNCAlgHom (torusRep q) inversionRep fun {x y} => by
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) y.toAdd with h | h
    · obtain rfl : y = 1 := h
      simp
    · obtain rfl : y = Multiplicative.ofAdd 1 := h
      refine Submodule.span_induction (p := fun x _ => torusRep q (Multiplicative.ofAdd (1 : ZMod 2) • x) *
        inversionRep (Multiplicative.ofAdd 1) = inversionRep (Multiplicative.ofAdd 1) * torusRep q x)
        ?_ ?_ ?_ ?_ (QuantumTorus.span_e (q := q) (ω := detForm) ▸ Submodule.mem_top : x ∈ _)
      · rintro _ ⟨v, rfl⟩
        rw [show Multiplicative.ofAdd (1 : ZMod 2) • QuantumTorus.e q detForm v =
          QuantumTorus.e q detForm (-v) from QuantumTorus.sigma_e v]
        refine endomorphism_ext fun n => ?_
        simp [torusRep, inversionRep, QuantumTorus.lift_e, monomialOp_T]
        ring_nf
      · simp
      · intro a b _ _ ha hb
        simp [smul_add, add_mul, mul_add, ha, hb]
      · intro r a _ ha
        rw [smul_comm (Multiplicative.ofAdd (1 : ZMod 2)) r a, map_smul (torusRep q) r,
          map_smul (torusRep q) r, smul_mul_assoc,
          mul_smul_comm, ha]

/-- The inclusion has the value of the polynomial representation: the meridian multiplies by
`T` and the longitude shifts by `q⁻²`. -/
theorem polynomialRep_ofTorus (n : ℤ) :
    polynomialRep q (ofTorus q (QuantumTorus.e q detForm (1, 0))) (T n) = T (n + 1) ∧
      polynomialRep q (ofTorus q (QuantumTorus.e q detForm (0, 1))) (T n) =
        ((q ^ (-2 * n) : Rˣ) : R) • T n := by
  constructor <;>
    simp [polynomialRep, ofTorus, SkewMonoidAlgebra.singleOneRingHom, SkewMonoidAlgebra.liftNCAlgHom,
      SkewMonoidAlgebra.liftNCRingHom, torusRep, inversionRep, QuantumTorus.lift_e, monomialOp_T]

variable [Algebra ℚ R]

theorem s_mul_symmetrizer : s q * symmetrizer q = symmetrizer q := by
  rw [symmetrizer, mul_smul_comm, mul_add, s_mul_s, mul_one, add_comm]

theorem symmetrizer_mul_self : symmetrizer q * symmetrizer q = symmetrizer q := by
  conv_lhs => arg 1; rw [symmetrizer]
  rw [smul_mul_assoc, add_mul, one_mul, s_mul_symmetrizer, ← two_smul R, smul_smul,
    show algebraMap ℚ R (1 / 2) * 2 = 1 by
      rw [show (2 : R) = algebraMap ℚ R 2 from (map_ofNat _ 2).symm, ← map_mul]; norm_num,
    one_smul]

theorem symmetrizer_ne [Nontrivial R] : symmetrizer q ≠ 0 ∧ symmetrizer q ≠ 1 := by
  have : Nontrivial (QuantumTorus R q detForm) := ⟨⟨_, _, QuantumTorus.e_ne_zero (0 : ℤ × ℤ)⟩⟩
  constructor <;> intro h <;>
    have := congrArg (fun x : CrossedProduct R q => x.coeff (Multiplicative.ofAdd 1)) h <;>
    simp [symmetrizer, s, SkewMonoidAlgebra.one_def, -SkewMonoidAlgebra.single_one_one] at this

/-- The scalar `2`. -/
abbrev two : ℚˣ := Units.mk0 2 two_ne_zero

theorem X_mul_Y_ne_Y_mul_X : X two * Y two ≠ Y two * X two := by
  intro h
  rw [X, Y, ← map_mul, ← map_mul, QuantumTorus.e_mul_e, QuantumTorus.e_mul_e] at h
  have h' := congrArg (fun x : CrossedProduct ℚ two =>
    QuantumTorus.coeff two detForm (x.coeff 1) (1, 1)) h
  simp [ofTorus_eq_single, QuantumTorus.coeff_e,
    show detForm ((1, 0) : ℤ × ℤ) ((0, 1) : ℤ × ℤ) = 1 from rfl,
    show detForm ((0, 1) : ℤ × ℤ) ((1, 0) : ℤ × ℤ) = -1 from rfl] at h'
  norm_num at h'

theorem s_mul_X_ne_X_mul_s : s two * X two ≠ X two * s two := by
  intro h
  rw [s_mul_X, X, Xinv] at h
  have h' := congrArg (fun x : CrossedProduct ℚ two =>
    QuantumTorus.coeff two detForm (x.coeff (Multiplicative.ofAdd 1)) (1, 0)) h
  simp [s, ofTorus_eq_single, SkewMonoidAlgebra.single_mul_single, QuantumTorus.coeff_e] at h'

end CrossedProductSanity

end
