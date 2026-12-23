/-
The Jacobian of a triangular change of variables in fermionic sums.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# The logarithmic Jacobian

Let `x` be nilpotent, `u b = 1 - x b`, `y a = x a ∏ b, u b ^ g a b` with `D j (y a) = c a j • y a`
for derivations `D j`, and let `Q i` be the product of the inverses of the `u b` at the node `i`.
If `g a b - c a (node b)` vanishes unless `h b < h a`, then
`det (δ i j Q i + D j (Q i)) * det (1 - g Z) = ∏ i, Q i` with `Z b = x b / u b`.

## Main statement

* `Fermionic.det_derivation_mul_det`.
-/

open Finset Matrix

namespace Fermionic

variable {R : Type*} [CommRing R] [Algebra ℚ R] {S : Type*} [Fintype S] [DecidableEq S]

omit [Algebra ℚ R] in
/-- A matrix that is the identity up to nilpotent entries has an invertible determinant. -/
theorem isUnit_det_one_sub (B : Matrix S S R) (hB : ∀ i j, IsNilpotent (B i j)) :
    IsUnit (det (1 - B)) := by
  have h : IsNilpotent (1 - det (1 - B)) := by
    rw [← mem_nilradical, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, RingHom.map_det]
    have h0 : (Ideal.Quotient.mk (nilradical R)).mapMatrix B = 0 := by
      ext i j
      simpa [Ideal.Quotient.eq_zero_iff_mem, mem_nilradical] using hB i j
    rw [map_sub, map_one, h0, sub_zero, det_one, sub_self]
  simpa using IsNilpotent.isUnit_one_sub h

/-- The logarithmic derivative of a product of units. -/
theorem inv_mul_derivation_prod_zpow (D : Derivation ℚ R R) {ι : Type*} (s : Finset ι)
    (w : ι → Rˣ) (e : ι → ℤ) :
    ((∏ b ∈ s, w b ^ e b)⁻¹ : Rˣ) * D (∏ b ∈ s, w b ^ e b : Rˣ) =
      ∑ b ∈ s, e b • ((((w b)⁻¹ : Rˣ) : R) * D (w b)) := by
  let L : Additive Rˣ →+ R := AddMonoidHom.mk' (fun a => ((a.toMul⁻¹ : Rˣ) : R) * D a.toMul) fun a b => by
    simp only [toMul_add, Units.val_mul, _root_.mul_inv_rev, D.leibniz, smul_eq_mul]
    linear_combination ((a.toMul⁻¹ : Rˣ) : R) * D a.toMul * b.toMul.inv_mul +
      ((b.toMul⁻¹ : Rˣ) : R) * D b.toMul * a.toMul.inv_mul
  change L (Additive.ofMul (∏ b ∈ s, w b ^ e b)) = ∑ b ∈ s, e b • L (Additive.ofMul (w b))
  rw [ofMul_prod, map_sum]
  simp [ofMul_zpow]

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **The Jacobian of a triangular change of variables.** -/
theorem det_derivation_mul_det (x : S → R) (hx : ∀ b, IsNilpotent (x b)) (u : S → Rˣ)
    (hu : ∀ b, (u b : R) = 1 - x b) (g : Matrix S S ℤ) (c : Matrix S I ℤ)
    (D : I → Derivation ℚ R R)
    (hy : ∀ a j, D j (x a * ((∏ b, u b ^ g a b : Rˣ) : R)) =
      c a j • (x a * ((∏ b, u b ^ g a b : Rˣ) : R)))
    (node : S → I) (h : S → ℕ) (htri : ∀ a b, h a ≤ h b → g a b = c a (node b))
    (Q : I → R) (hQ : ∀ i, Q i = ((∏ b ∈ univ.filter (node · = i), (u b)⁻¹ : Rˣ) : R)) :
    det (of fun i j => (if i = j then Q i else 0) + D j (Q i)) *
        det (1 - g.map (fun z => (z : R)) * diagonal fun b => x b * ((u b)⁻¹ : Rˣ)) =
      ∏ i, Q i := by
  set v : S → R := fun b => ((u b)⁻¹ : Rˣ) with hv
  set gR : Matrix S S R := g.map fun z => (z : R) with hgR
  set cR : Matrix S I R := c.map fun z => (z : R) with hcR
  set A : Matrix S S R := 1 - gR * diagonal fun b => x b * v b with hA
  set M : Matrix S S R := 1 - diagonal x * gR * diagonal v with hM
  set X : Matrix S I R := of fun a j => D j (x a) with hX
  set T : Matrix I S R := of fun i b => if node b = i then 1 else 0 with hT
  have hAu : IsUnit A.det := isUnit_det_one_sub _ fun i j => by
    rw [mul_diagonal]
    exact (Commute.all _ _).isNilpotent_mul_left
      ((Commute.all _ _).isNilpotent_mul_right (hx j))
  have hMu : IsUnit M.det := isUnit_det_one_sub _ fun i j => by
    rw [mul_diagonal, diagonal_mul]
    exact (Commute.all _ _).isNilpotent_mul_right ((Commute.all _ _).isNilpotent_mul_right (hx i))
  -- the equations for the derivatives of `x`
  have hMX : M * X = diagonal x * cR := by
    ext a j
    have hd := hy a j
    have hlog := inv_mul_derivation_prod_zpow (D j) univ u fun b => g a b
    set U : Rˣ := ∏ b, u b ^ g a b
    have hDu : ∀ b, (((u b)⁻¹ : Rˣ) : R) * D j (u b) = -(v b * D j (x b)) := fun b => by
      rw [hu, map_sub, Derivation.map_one_eq_zero, zero_sub, mul_neg]
    simp only [hDu, zsmul_eq_mul] at hlog
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, zsmul_eq_mul] at hd
    have hd' : D j (x a) + x a * ∑ b, (g a b : R) * -(v b * D j (x b)) = (c a j : R) * x a := by
      linear_combination ((U⁻¹ : Rˣ) : R) * hd - (x a) * hlog +
        ((c a j : R) * x a - D j (x a)) * U.inv_mul
    rw [hM, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.sub_apply,
      diagonal_mul, mul_apply, diagonal_mul]
    simp only [hX, hgR, hcR, hv, diagonal_mul, of_apply, map_apply]
    simp only [mul_neg, sum_neg_distrib, hv] at hd'
    linear_combination hd'
  -- so they are `x` times the solution of a linear system
  set W : Matrix S I R := A⁻¹ * cR with hW
  have hMA : M * diagonal x = diagonal x * A := by
    rw [hM, hA, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc,
      Matrix.mul_assoc, diagonal_mul_diagonal]
    simp only [mul_comm (v _)]
  have hXW : X = diagonal x * W := by
    have hcancel : M⁻¹ * (M * X) = M⁻¹ * (M * (diagonal x * W)) := by
      congr 1
      rw [hMX, ← Matrix.mul_assoc, hMA, hW, Matrix.mul_assoc, ← Matrix.mul_assoc A,
        mul_nonsing_inv _ hAu, Matrix.one_mul]
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hMu, Matrix.one_mul,
      Matrix.one_mul] at hcancel
  -- the matrix of the derivatives of `Q`
  have hmat : (of fun i j => (if i = j then Q i else 0) + D j (Q i)) =
      diagonal Q * (1 + T * diagonal (fun b => x b * v b) * W) := by
    ext i j
    have hlog := inv_mul_derivation_prod_zpow (D j) (univ.filter (node · = i))
      (fun b => (u b)⁻¹) fun _ => 1
    simp only [zpow_one, one_smul] at hlog
    set U : Rˣ := ∏ b ∈ univ.filter (node · = i), (u b)⁻¹
    have hinv : ∀ b, (((u b)⁻¹⁻¹ : Rˣ) : R) * D j (((u b)⁻¹ : Rˣ) : R) = v b * D j (x b) :=
      fun b => by
      have h1 := congrArg (D j) (u b).inv_mul
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero] at h1
      rw [inv_inv, show D j (x b) = -D j (u b) by
        rw [hu, map_sub, Derivation.map_one_eq_zero, zero_sub, neg_neg]]
      linear_combination h1
    simp only [hinv] at hlog
    have hDQ : D j (Q i) = Q i * ∑ b ∈ univ.filter (node · = i), v b * D j (x b) := by
      rw [← hlog, hQ, ← mul_assoc, Units.mul_inv, one_mul]
    have hXb : ∀ b, D j (x b) = x b * W b j := fun b => by
      simpa [hX] using congrFun (congrFun hXW b) j
    rw [of_apply, hDQ, diagonal_mul, Matrix.add_apply, one_apply, mul_apply, mul_add, sum_filter]
    congr 1
    · split_ifs <;> simp
    · congr 1
      refine sum_congr rfl fun b _ => ?_
      rw [mul_diagonal, hXb]
      simp only [hT, of_apply, ite_mul, one_mul, zero_mul]
      split_ifs <;> ring
  have hdet1 : det (1 + T * diagonal (fun b => x b * v b) * W) * A.det = 1 := by
    rw [det_one_add_mul_comm, mul_comm, ← det_mul, Matrix.mul_add, Matrix.mul_one, hW,
      Matrix.mul_assoc A⁻¹, ← Matrix.mul_assoc A, mul_nonsing_inv _ hAu, Matrix.one_mul, hA,
      ← Matrix.mul_assoc, sub_add, ← Matrix.sub_mul]
    set G : Matrix S S R := (gR - cR * T) * diagonal fun b => x b * v b with hG
    have hG0 : ∀ a b, h a ≤ h b → G a b = 0 := fun a b hab => by
      rw [hG, mul_diagonal]
      simp [hgR, hcR, hT, mul_apply, Matrix.sub_apply, htri a b hab]
    have hblock : (1 - G).BlockTriangular (OrderDual.toDual ∘ h) := fun a b hab => by
      have hab' : h a < h b := hab
      rw [Matrix.sub_apply, one_apply_ne (fun e => by subst e; exact lt_irrefl _ hab'), hG0 a b hab'.le,
        sub_zero]
    rw [hblock.det]
    refine prod_eq_one fun k _ => ?_
    have : (1 - G).toSquareBlock (OrderDual.toDual ∘ h) k = 1 := by
      ext a b
      have hab : h a.1 ≤ h b.1 := (congrArg OrderDual.ofDual (a.2.trans b.2.symm)).le
      rw [toSquareBlock_def, of_apply, Matrix.sub_apply, hG0 a.1 b.1 hab, sub_zero, one_apply, one_apply]
      simp [Subtype.ext_iff]
    rw [this, det_one]
  rw [hmat, det_mul, det_diagonal, mul_assoc, hdet1, mul_one]

end Fermionic
