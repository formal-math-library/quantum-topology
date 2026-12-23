import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.CharAndCard

/-!
# The matrix of a bicharacter on a finite abelian group

For a finite group `G` and a function `b : G → G → kˣ` with values in the units of a field,
multiplicative in each variable, the matrix `(b g h)` indexed by `G` is invertible as soon as
no element other than `1` pairs trivially with the whole group and the order of `G` is not
zero in `k`; conversely an invertible matrix forces the first condition.
-/

namespace PairingMatrix

open Finset

variable {G k : Type*} [Group G] [Fintype G] [Field k]

/-- The sum of the values of a multiplicative function to a field that is not constantly `1`
vanishes. -/
theorem sum_eq_zero_of_ne_one (χ : G → k) (hmul : ∀ x y, χ (x * y) = χ x * χ y) {g : G}
    (hg : χ g ≠ 1) : ∑ x, χ x = 0 := by
  have h : ∑ x, χ x = χ g * ∑ x, χ x := by
    rw [Finset.mul_sum, ← Fintype.sum_equiv (Equiv.mulLeft g) (fun x => χ (g * x)) (fun x => χ x)
      (fun x => rfl)]
    exact Finset.sum_congr rfl fun x _ => hmul g x
  have h' : (χ g - 1) * ∑ x, χ x = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
  rcases mul_eq_zero.mp h' with h0 | h0
  · exact absurd (sub_eq_zero.mp h0) hg
  · exact h0

variable [DecidableEq G] (b : G → G → kˣ)

/-- The matrix of a pairing with values in the units of a field. -/
def matrix : Matrix G G k := Matrix.of fun g h => (b g h : k)

/-- The matrix of inverses of a pairing, transposed. -/
def invMatrix : Matrix G G k := Matrix.of fun g h => ((b h g)⁻¹ : kˣ)

omit [Group G] [Fintype G] [DecidableEq G] in
theorem matrix_apply (g h : G) : matrix b g h = (b g h : k) := rfl

/-- If no element other than `1` pairs trivially with every element, the matrix of a pairing
that is multiplicative in each variable times the transposed matrix of inverses is the order
of the group times the identity. -/
theorem matrix_mul_invMatrix (hl : ∀ x y z, b (x * y) z = b x z * b y z)
    (hr : ∀ x y z, b x (y * z) = b x y * b x z)
    (hnd : ∀ g, (∀ h, b g h = 1) → g = 1) :
    matrix b * invMatrix b = (Fintype.card G : k) • (1 : Matrix G G k) := by
  have hone : ∀ z, b 1 z = 1 := fun z => by
    have h := hl 1 1 z
    rw [mul_one] at h
    exact mul_eq_left.mp h.symm
  have hinv : ∀ x z, b x⁻¹ z = (b x z)⁻¹ := fun x z => by
    have h := hl x x⁻¹ z
    rw [mul_inv_cancel, hone] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  ext g g'
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hterm : ∀ x, matrix b g x * invMatrix b x g' = ((b (g * g'⁻¹) x : kˣ) : k) := fun x => by
    show (b g x : k) * ((b g' x)⁻¹ : kˣ) = _
    rw [hl, hinv, Units.val_mul]
  rw [Finset.sum_congr rfl fun x _ => hterm x]
  by_cases hgg : g = g'
  · subst hgg
    rw [if_pos rfl, mul_one, mul_inv_cancel]
    simp [hone]
  · rw [if_neg hgg, mul_zero]
    have hne : g * g'⁻¹ ≠ 1 := fun h => hgg (mul_inv_eq_one.mp h)
    obtain ⟨h₀, hh₀⟩ : ∃ h, b (g * g'⁻¹) h ≠ 1 := by
      by_contra hcon
      exact hne (hnd _ fun h => by_contra fun hh => hcon ⟨h, hh⟩)
    refine sum_eq_zero_of_ne_one (fun x => ((b (g * g'⁻¹) x : kˣ) : k)) (fun x y => ?_)
      (g := h₀) (fun h => hh₀ (Units.ext h))
    rw [hr, Units.val_mul]

/-- The matrix of a bicharacter is invertible when no element other than `1` pairs trivially
with every element and the order of the group is not zero in the field. -/
theorem det_matrix_ne_zero (hl : ∀ x y z, b (x * y) z = b x z * b y z)
    (hr : ∀ x y z, b x (y * z) = b x y * b x z)
    (hnd : ∀ g, (∀ h, b g h = 1) → g = 1) (hcard : (Fintype.card G : k) ≠ 0) :
    (matrix b).det ≠ 0 := by
  intro h0
  have h := congrArg Matrix.det (matrix_mul_invMatrix b hl hr hnd)
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at h
  exact pow_ne_zero _ hcard h.symm

/-- If the matrix of a pairing that is multiplicative in the first variable is invertible,
then no element other than `1` pairs trivially with every element. -/
theorem eq_one_of_det_matrix_ne_zero (hl : ∀ x y z, b (x * y) z = b x z * b y z)
    (hdet : (matrix b).det ≠ 0) (g : G) (hg : ∀ h, b g h = 1) : g = 1 := by
  have hone : ∀ z, b 1 z = 1 := fun z => by
    have h := hl 1 1 z
    rw [mul_one] at h
    exact mul_eq_left.mp h.symm
  by_contra hne
  refine hdet (Matrix.det_zero_of_row_eq hne ?_)
  funext h
  show (b g h : k) = (b 1 h : k)
  rw [hg, hone]

omit [DecidableEq G] in
/-- If no element other than `1` pairs trivially with every element under a pairing that is
multiplicative in the first variable, then the order of the group is not zero in the field. -/
theorem card_ne_zero_of_nondegenerate (hl : ∀ x y z, b (x * y) z = b x z * b y z)
    (hnd : ∀ g, (∀ h, b g h = 1) → g = 1) : (Fintype.card G : k) ≠ 0 := by
  intro h0
  have hone : ∀ z, b 1 z = 1 := fun z => by
    have h := hl 1 1 z
    rw [mul_one] at h
    exact mul_eq_left.mp h.symm
  have hpow : ∀ (n : ℕ) (x z : G), b (x ^ n) z = b x z ^ n := by
    intro n x z
    induction n with
    | zero => rw [pow_zero, pow_zero, hone]
    | succ n ih => rw [pow_succ, pow_succ, hl, ih]
  obtain ⟨p, hp⟩ := CharP.exists k
  have hdvd : p ∣ Fintype.card G := (CharP.cast_eq_zero_iff k p _).mp h0
  rcases CharP.char_is_prime_or_zero k p with hprime | hzero
  · have : Fact p.Prime := ⟨hprime⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card p hdvd
    have hx1 : x ≠ 1 := by
      intro h1
      rw [h1, orderOf_one] at hx
      exact hprime.one_lt.ne hx
    refine hx1 (hnd x fun h => ?_)
    have h1 : b x h ^ p = 1 := by rw [← hpow, ← hx, pow_orderOf_eq_one, hone]
    have h2 : ((b x h : k) - 1) ^ p = 0 := by
      rw [sub_pow_char, one_pow, ← Units.val_pow_eq_pow_val, h1, Units.val_one, sub_self]
    exact Units.ext (sub_eq_zero.mp (pow_eq_zero_iff hprime.ne_zero |>.mp h2))
  · rw [hzero, zero_dvd_iff] at hdvd
    exact Fintype.card_ne_zero hdvd

/-- The matrix of a bicharacter on a finite group with values in the units of a field is
invertible exactly when no element other than `1` pairs trivially with every element. -/
theorem det_matrix_ne_zero_iff (hl : ∀ x y z, b (x * y) z = b x z * b y z)
    (hr : ∀ x y z, b x (y * z) = b x y * b x z) :
    (matrix b).det ≠ 0 ↔ ∀ g, (∀ h, b g h = 1) → g = 1 :=
  ⟨fun h => eq_one_of_det_matrix_ne_zero b hl h, fun h =>
    det_matrix_ne_zero b hl hr h (card_ne_zero_of_nondegenerate b hl h)⟩

end PairingMatrix
