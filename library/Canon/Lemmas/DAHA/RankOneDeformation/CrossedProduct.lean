/-
The spherical subalgebra of the crossed product and the symmetric quantum torus.
-/
import Canon.DAHA.RankOne.CrossedProduct
import Canon.Lemmas.DAHA.RankOne.Denominator
import Canon.Lemmas.Skein.QuantumTorus
import Mathlib.Analysis.Complex.Basic

/-!
# The spherical part of the crossed product

Over `ℂ` the algebra `e H e`, for `H` the crossed product of the quantum torus with its inversion
and `e = (1 + s) / 2`, consists of the elements `w e` with `w` symmetric.

## Main results

* `DAHA.RankOne.half_mul_mul_half`: `e a e` is `w e` for the symmetric element `spherePart a`.
-/

open Skein

noncomputable section

namespace DAHA.RankOne

variable (A : ℂˣ)

/-- Every element is `u + v s`. -/
theorem eq_add_mul_s (a : CrossedProduct ℂ A) : a = ofTorus A (a.coeff 1) +
    ofTorus A (a.coeff (Multiplicative.ofAdd (1 : ZMod 2))) * s A := by
  show a = SkewMonoidAlgebra.single 1 _ + SkewMonoidAlgebra.single 1 _ * s A
  rw [s, SkewMonoidAlgebra.single_mul_single, one_smul, one_mul, mul_one]
  ext g
  have : g = 1 ∨ g = Multiplicative.ofAdd 1 :=
    (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) g.toAdd
  rcases this with rfl | rfl <;> simp [SkewMonoidAlgebra.coeff_single]

/-- The idempotent over the complex numbers. -/
theorem symmetrizer_eq : symmetrizer A = (1 / 2 : ℂ) • (1 + s A) := by
  rw [symmetrizer, map_div₀, map_one, map_ofNat]

/-- `e` is idempotent. -/
theorem half_mul_half : symmetrizer A * symmetrizer A = symmetrizer A := by
  rw [symmetrizer_eq, smul_mul_smul_comm, add_mul, one_mul, mul_add, mul_one, s_mul_s,
    show (1 + s A + (s A + 1) : CrossedProduct ℂ A) =
      (2 : ℂ) • (1 + s A) by rw [two_smul]; abel, smul_smul]
  norm_num

/-- The idempotent absorbs `s` on the left. -/
theorem s_mul_half : s A * symmetrizer A = symmetrizer A := by
  rw [symmetrizer_eq, mul_smul_comm, mul_add, mul_one, s_mul_s, add_comm]

/-- The symmetric part of a spherical element. -/
def spherePart : CrossedProduct ℂ A →ₗ[ℂ] QuantumTorus.symmetricSubalgebra A detForm where
  toFun a := (1 / 2 : ℂ) • QuantumTorus.symmetrization A detForm
    (a.coeff 1 + a.coeff (Multiplicative.ofAdd (1 : ZMod 2)))
  map_add' a b := by
    rw [← smul_add, ← map_add (QuantumTorus.symmetrization A detForm), SkewMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply,
      add_add_add_comm]
  map_smul' c a := by
    rw [RingHom.id_apply, smul_comm, ← map_smul]
    simp [SkewMonoidAlgebra.coeff_smul, smul_add]

/-- An element of `e H e` is its symmetric part times `e`. -/
theorem half_mul_mul_half (a : CrossedProduct ℂ A) :
    symmetrizer A * a * symmetrizer A = ofTorus A (spherePart A a) * symmetrizer A := by
  have key : ∀ u, symmetrizer A * ofTorus A u * symmetrizer A =
      ofTorus A ((1 / 2 : ℂ) • (u + QuantumTorus.sigma A detForm u)) * symmetrizer A := fun u => by
    conv_lhs => rw [symmetrizer_eq, smul_mul_assoc, smul_mul_assoc, ← symmetrizer_eq]
    rw [map_smul, map_add, smul_mul_assoc, add_mul, add_mul, one_mul, s_mul_ofTorus,
      mul_assoc _ (s A), s_mul_half, ← add_mul]
  nth_rw 1 [eq_add_mul_s A a]
  rw [mul_add, add_mul, ← mul_assoc, mul_assoc _ (s A), s_mul_half, key, key, ← add_mul, ← map_add]
  congr 2
  simp only [spherePart, LinearMap.coe_mk, AddHom.coe_mk, Subalgebra.coe_smul, map_add,
    Subalgebra.coe_add, QuantumTorus.coe_symmetrization, ← smul_add]

/-- Symmetric elements of the quantum torus commute with the idempotent. -/
theorem half_comm (w : QuantumTorus.symmetricSubalgebra A detForm) :
    symmetrizer A * ofTorus A w = ofTorus A w * symmetrizer A := by
  rw [symmetrizer_eq, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one,
    s_mul_ofTorus,
    (QuantumTorus.mem_symmetricSubalgebra).1 w.2]

/-- The symmetric part of `w e` is `w` for a symmetric `w`. -/
theorem spherePart_ofTorus_mul_half (w : QuantumTorus.symmetricSubalgebra A detForm) :
    spherePart A (ofTorus A w * symmetrizer A) = w := by
  have h : ofTorus A (w : QuantumTorus ℂ A detForm) * symmetrizer A =
      SkewMonoidAlgebra.single 1 ((1 / 2 : ℂ) • (w : QuantumTorus ℂ A detForm)) +
        SkewMonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2))
          ((1 / 2 : ℂ) • (w : QuantumTorus ℂ A detForm)) := by
    show SkewMonoidAlgebra.single 1 _ * _ = _
    rw [symmetrizer_eq, mul_smul_comm, mul_add, mul_one, s, SkewMonoidAlgebra.single_mul_single,
      one_smul,
      one_mul, mul_one, smul_add, SkewMonoidAlgebra.smul_single, SkewMonoidAlgebra.smul_single]
  refine Subtype.ext ?_
  have hw := (QuantumTorus.mem_symmetricSubalgebra).1 w.2
  show (((1 / 2 : ℂ) • QuantumTorus.symmetrization A detForm _ :
    QuantumTorus.symmetricSubalgebra A detForm) : QuantumTorus ℂ A detForm) = _
  rw [Subalgebra.coe_smul, QuantumTorus.coe_symmetrization, h]
  simp only [SkewMonoidAlgebra.coeff_add, SkewMonoidAlgebra.coeff_single, Finsupp.add_apply,
    Finsupp.single_apply, map_add]
  simp only [if_true, if_neg (show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide),
    if_neg (show (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1 by decide), add_zero,
    zero_add, map_zero, map_smul, hw]
  module

end DAHA.RankOne
