/-
Tests for the Alexander polynomial of a Seifert matrix.
-/
import Canon.Knot.SeifertAlexander
import Canon.Algebra.LaurentBreadth.Sanity
import Canon.Knot.SeifertMatrix.Sanity
import Canon.Lemmas.LaurentPolynomial.SeifertDeterminant
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for `det (V - t Vᵀ)`

* Values: `1` for the empty matrix, `a (1 - t)` for the matrix `(a)`, so `0` for the matrix of a
  flat annulus and `t - 1` for that of the Hopf band; `t² - t + 1` for the trefoil and
  `2 t² - 3 t + 2` for the knot `5₂`, the first monic, the second not, both of breadth two.
* Properties: the value at `t = 1` is `det (V - Vᵀ)`; congruences by unimodular matrices do not
  change the polynomial; substituting `t⁻¹` changes it by a unit; after doubling the exponents it
  is, up to a unit, `det (t^{1/2} V - t^{-1/2} Vᵀ)`, and so for every Seifert matrix of the left
  trefoil it is `t - 1 + t⁻¹` up to a unit.
-/

namespace Matrix

open LaurentPolynomial

namespace SeifertAlexanderSanity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The empty matrix, the Seifert matrix of a disc, has polynomial `1`. -/
theorem seifertAlexander_empty (V : Matrix (Fin 0) (Fin 0) ℤ) : V.seifertAlexander = 1 :=
  det_isEmpty

/-- The matrix `(a)` of an annulus has polynomial `a (1 - t)`. -/
theorem seifertAlexander_one (a : ℤ) :
    (!![a] : Matrix (Fin 1) (Fin 1) ℤ).seifertAlexander = C a * (1 - T 1) := by
  rw [seifertAlexander, det_fin_one]
  simp only [sub_apply, smul_apply, map_apply, transpose_apply, of_apply, cons_val',
    cons_val_fin_one, smul_eq_mul]
  ring

/-- A flat annulus has polynomial `0` and the Hopf band `t - 1`. -/
theorem seifertAlexander_annuli :
    (!![0] : Matrix (Fin 1) (Fin 1) ℤ).seifertAlexander = 0 ∧
      (!![-1] : Matrix (Fin 1) (Fin 1) ℤ).seifertAlexander = T 1 - 1 := by
  rw [seifertAlexander_one, seifertAlexander_one]
  simp

/-- The trefoil: `t² - t + 1`. -/
theorem seifertAlexander_trefoil :
    (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ).seifertAlexander = T 2 - T 1 + 1 := by
  have h : (T 1 * T 1 : ℤ[T;T⁻¹]) = T 2 := by rw [← T_add]; rfl
  rw [seifertAlexander, det_fin_two]
  simp only [sub_apply, smul_apply, map_apply, transpose_apply, of_apply,
    cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, smul_eq_mul, map_neg, map_one,
    map_zero]
  linear_combination h

/-- The knot `5₂`: `2 t² - 3 t + 2`. -/
theorem seifertAlexander_fiveTwo :
    (!![1, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ).seifertAlexander =
      C 2 * T 2 - C 3 * T 1 + C 2 := by
  have h : (T 1 * T 1 : ℤ[T;T⁻¹]) = T 2 := by rw [← T_add]; rfl
  rw [seifertAlexander, det_fin_two]
  simp only [sub_apply, smul_apply, map_apply, transpose_apply, of_apply,
    cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, smul_eq_mul, map_one, map_zero,
    map_ofNat]
  linear_combination 2 * h

/-- The trefoil polynomial is monic of breadth two; that of `5₂` is not monic. -/
theorem isMonic_trefoil_and_not_fiveTwo :
    IsMonic (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ).seifertAlexander ∧
      breadth (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ).seifertAlexander = 2 ∧
      ¬ IsMonic (!![1, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ).seifertAlexander := by
  rw [seifertAlexander_trefoil, seifertAlexander_fiveTwo]
  have hc : ∀ (a : ℤ) (k m : ℤ), (C a * T k : ℤ[T;T⁻¹]).coeff m = if k = m then a else 0 := by
    intro a k m
    rw [← single_eq_C_mul_T]
    exact Finsupp.single_apply
  have e1 : (T 2 - T 1 + 1 : ℤ[T;T⁻¹]) = C 1 * T 2 - C 1 * T 1 + C 1 * T 0 := by simp
  have e2 : (C 2 * T 2 - C 3 * T 1 + C 2 : ℤ[T;T⁻¹]) = C 2 * T 2 - C 3 * T 1 + C 2 * T 0 := by
    simp
  rw [e1, e2]
  have hb : ∀ a b c m : ℤ, (C a * T 2 - C b * T 1 + C c * T 0 : ℤ[T;T⁻¹]).coeff m =
      (if 2 = m then a else 0) - (if 1 = m then b else 0) + if 0 = m then c else 0 := by
    intro a b c m
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
      Finsupp.sub_apply, hc, hc, hc]
  have key : ∀ a b c : ℤ, a ≠ 0 → ∀ m,
      (C a * T 2 - C b * T 1 + C c * T 0 : ℤ[T;T⁻¹]).coeff m ≠ 0 → 0 ≤ m ∧ m ≤ 2 := by
    intro a b c _ m hm
    rw [hb] at hm
    by_contra hcon
    exact hm (by split_ifs <;> omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [isMonic_iff_of_coeff (s := 2) (by rw [hb]; norm_num)
      fun m hm => (key 1 1 1 one_ne_zero m hm).2, hb]
    norm_num
  · rw [breadth_eq_of_coeff (r := 0) (s := 2) (by rw [hb]; norm_num) (by rw [hb]; norm_num)
      (key 1 1 1 one_ne_zero)]
    rfl
  · rw [isMonic_iff_of_coeff (s := 2) (by rw [hb]; norm_num)
      fun m hm => (key 2 3 2 two_ne_zero m hm).2, hb]
    norm_num [Int.isUnit_iff]

/-- The value at `t = 1` is `det (V - Vᵀ)`. -/
theorem eval₂_one_seifertAlexander (V : Matrix ι ι ℤ) :
    eval₂ (RingHom.id ℤ) 1 V.seifertAlexander = (V - V.transpose).det := by
  rw [seifertAlexander, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp

/-- A congruence by an integer matrix of determinant `1` or `-1` does not change the
polynomial. -/
theorem seifertAlexander_congr (V P : Matrix ι ι ℤ) (hP : IsUnit P.det) :
    (P.transpose * V * P).seifertAlexander = V.seifertAlexander := by
  have h : (P.transpose * V * P).map C -
        (T 1 : ℤ[T;T⁻¹]) • (P.transpose * V * P).transpose.map C =
      (P.map C).transpose * (V.map C - (T 1 : ℤ[T;T⁻¹]) • V.transpose.map C) * P.map C := by
    simp only [transpose_mul, transpose_transpose, Matrix.map_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, transpose_map, Matrix.mul_assoc]
  rw [seifertAlexander, seifertAlexander, h, det_mul, det_mul, det_transpose,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rcases Int.isUnit_iff.1 hP with h1 | h1 <;> rw [h1] <;> simp

/-- Substituting `t⁻¹` gives the same polynomial times a unit. -/
theorem invert_seifertAlexander (V : Matrix ι ι ℤ) :
    invert V.seifertAlexander =
      (-T (-1)) ^ Fintype.card ι * V.seifertAlexander := by
  rw [seifertAlexander, ← det_smul, ← det_transpose ((-T (-1)) • _), ← AlgEquiv.coe_ringEquiv,
    ← RingEquiv.coe_toRingHom, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp [← mul_assoc, sub_eq_add_neg, add_comm]

/-- After doubling the exponents, `det (V - t Vᵀ)` is `det (t^{1/2} V - t^{-1/2} Vᵀ)` times a
unit. -/
theorem mapDomain_seifertAlexander (V : Matrix ι ι ℤ) :
    AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) V.seifertAlexander =
      (-1) ^ Fintype.card ι * (T (Fintype.card ι) *
        ((T 1 : ℤ[T;T⁻¹]) • V.map C - (T (-1) : ℤ[T;T⁻¹]) • V.transpose.map C).det) := by
  have h : V.seifertAlexander = (-1) ^ Fintype.card ι *
      ((T 1 : ℤ[T;T⁻¹]) • V.transpose.map C - V.transpose.transpose.map C).det := by
    rw [seifertAlexander, ← det_neg, neg_sub, transpose_transpose]
  rw [h, ← mapDomainRingHom_mulLeft_two_apply, map_mul, map_pow, map_neg, map_one,
    mapDomainRingHom_mulLeft_two_apply, ← T_mul_det_seifert, det_seifert_transpose]

/-- For every Seifert matrix of the left trefoil the polynomial is `t - 1 + t⁻¹` times a unit,
read with all exponents doubled. -/
theorem mapDomain_seifertAlexander_leftTrefoil {r : ℕ} {V : Matrix (Fin r) (Fin r) ℤ}
    (hV : Knot.IsSeifertMatrix Knot.leftTrefoil V) :
    AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) V.seifertAlexander =
      (-1) ^ r * (T r * (T 2 - 1 + T (-2))) := by
  rw [mapDomain_seifertAlexander, hV.det_seifert_leftTrefoil, Fintype.card_fin]

end SeifertAlexanderSanity

end Matrix
