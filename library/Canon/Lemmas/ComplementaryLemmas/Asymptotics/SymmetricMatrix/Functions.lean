/-
The functions on the symmetric matrices of size two and determinant minus one.
-/
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The functions on the symmetric matrices of determinant minus one

Let `X` be the variety of the symmetric matrices `(a, b; b, c)` with `a c - b ^ 2 = -1`. Its
functions are the `p(a, c) + q(a, c) b`. The group `SL₂` acts by `S ↦ gᵀ S g`. The order of the pole
of a function at infinity is the larger one of the degrees of `p(a, c)` and `q(a, c) b`; it is a
valuation, which is invariant under the group.

## Main definitions

* `ComplementaryLemmas.SymmetricMatrix.Functions`: the ring of functions.
* `ComplementaryLemmas.SymmetricMatrix.eval`: the value of a function at a matrix.
* `ComplementaryLemmas.SymmetricMatrix.valuation`: the order of the pole at infinity.
* `ComplementaryLemmas.SymmetricMatrix.action`: the action of the group on the functions.

## Main statements

* `ComplementaryLemmas.SymmetricMatrix.totalDegree_norm`: the norm of a function from `X` to the plane of
  the `(a, c)` has twice the order of the function.
* `ComplementaryLemmas.SymmetricMatrix.valuation_act`: the valuation is invariant.
-/

open MvPolynomial QuadraticAlgebra MonomialOrder Finsupp
open scoped MonomialOrder

noncomputable section

namespace ComplementaryLemmas.SymmetricMatrix

variable {k : Type*} [Field k]

variable (k) in
/-- The functions `p(a, c) + q(a, c) b` on the symmetric matrices `(a, b; b, c)` with
`b ^ 2 = a c + 1`. -/
abbrev Functions : Type _ :=
  QuadraticAlgebra (MvPolynomial (Fin 2) k) (X 0 * X 1 + 1) 0

section Order

/-- The order of the pole of `p(a, c) + q(a, c) b` at infinity: the larger one of the degrees of `p`
and `q b`. -/
def order (f : Functions k) : ℕ :=
  max f.re.totalDegree (X 0 * f.im).totalDegree

/-- If `f` is not a polynomial in `a` and `c`, then the degree of the coefficient of `b` is less
than the order of `f`. -/
theorem totalDegree_im_lt {f : Functions k} (hf : f.im ≠ 0) : f.im.totalDegree < order f := by
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  rw [totalDegree_mul_of_isDomain (X_ne_zero 0) hf, totalDegree_X]
  omega

/-- If the leading monomials of two polynomials differ, then nothing cancels in the top degree of
their sum. -/
theorem totalDegree_add_of_degree_ne {p q : MvPolynomial (Fin 2) k}
    (h : degLex.degree p ≠ degLex.degree q) :
    (p + q).totalDegree = max p.totalDegree q.totalDegree := by
  have e := congrArg (fun d : DegLex (Fin 2 →₀ ℕ) => (ofDegLex d).degree) (degree_add_of_ne h)
  rw [← degree_degLexDegree, ← degree_degLexDegree, ← degree_degLexDegree]
  exact e.trans (DegLex.monotone_degree.map_sup _ _)

/-- The leading monomial of `a c + 1` is `a c`. -/
theorem degree_mul_add_one : degLex.degree (X 0 * X 1 + 1 : MvPolynomial (Fin 2) k) =
    single 0 1 + single 1 1 := by
  have h : degLex.degree (X 0 * X 1 : MvPolynomial (Fin 2) k) = single 0 1 + single 1 1 := by
    rw [degree_mul (X_ne_zero 0) (X_ne_zero 1), degree_X, degree_X]
  rw [degree_add_of_lt, h]
  rw [h, degree_one, map_zero, toSyn_lt_iff_ne_zero, Ne, toSyn_eq_zero_iff]
  exact fun h => by simpa using DFunLike.congr_fun h 0

/-- `a c + 1` is not zero. -/
theorem mul_add_one_ne_zero : (X 0 * X 1 + 1 : MvPolynomial (Fin 2) k) ≠ 0 :=
  degLex.ne_zero_of_degree_ne_zero <| by
    rw [degree_mul_add_one]
    exact fun h => by simpa using DFunLike.congr_fun h 0

/-- The leading monomials of `p ^ 2` and `(a c + 1) q ^ 2` differ: the one has an even, the other
an odd degree in `a`. -/
theorem degree_sq_ne (p q : MvPolynomial (Fin 2) k) (hq : q ≠ 0) :
    degLex.degree (p ^ 2) ≠ degLex.degree ((X 0 * X 1 + 1) * q ^ 2) := by
  rw [degree_mul mul_add_one_ne_zero (pow_ne_zero 2 hq), degree_pow, degree_pow,
    degree_mul_add_one]
  intro h
  have h0 := DFunLike.congr_fun h 0
  simp only [Fin.isValue, coe_smul, Pi.smul_apply, smul_eq_mul, coe_add, nsmul_eq_mul,
    Nat.cast_ofNat, Pi.add_apply, single_eq_same, ne_eq, zero_ne_one, not_false_eq_true,
    single_eq_of_ne, add_zero, Pi.mul_apply, Pi.ofNat_apply] at h0
  omega

/-- The norm of `p + q b` is `p ^ 2 - (a c + 1) q ^ 2`. -/
theorem norm_eq (f : Functions k) : norm f = f.re ^ 2 + -((X 0 * X 1 + 1) * f.im ^ 2) := by
  rw [norm_def]; ring

/-- The degree of the norm of a function is twice the order of the function. -/
theorem totalDegree_norm (f : Functions k) : (norm f).totalDegree = 2 * order f := by
  have hsq (r : MvPolynomial (Fin 2) k) : (r ^ 2).totalDegree = 2 * r.totalDegree := by
    rw [← degree_degLexDegree, degree_pow, map_nsmul, degree_degLexDegree, smul_eq_mul]
  rw [norm_eq, order]
  by_cases hq : f.im = 0
  · simp [hq, hsq]
  · have h : (X 0 * X 1 + 1 : MvPolynomial (Fin 2) k).totalDegree = 2 := by
      rw [← degree_degLexDegree, degree_mul_add_one, map_add, degree_single, degree_single]
    rw [totalDegree_add_of_degree_ne (by rw [degree_neg]; exact degree_sq_ne f.re f.im hq),
      totalDegree_neg, totalDegree_mul_of_isDomain mul_add_one_ne_zero (pow_ne_zero 2 hq),
      totalDegree_mul_of_isDomain (X_ne_zero 0) hq, totalDegree_X, hsq, hsq, h]
    omega

/-- The norm of a function that is not zero is not zero. -/
theorem norm_ne_zero {f : Functions k} (hf : f ≠ 0) : norm f ≠ 0 := by
  rw [norm_eq, ← sub_eq_add_neg, sub_ne_zero]
  intro h
  by_cases hq : f.im = 0
  · exact hf (QuadraticAlgebra.ext (by simpa [hq] using h) hq)
  · exact degree_sq_ne f.re f.im hq (by rw [h])

/-- There are no zero divisors among the functions. -/
theorem fun_mul_ne_zero {f g : Functions k} (hf : f ≠ 0) (hg : g ≠ 0) : f * g ≠ 0 := fun h =>
  mul_ne_zero (norm_ne_zero hf) (norm_ne_zero hg) (by rw [← map_mul, h, norm_zero])

/-- The order of a product is the sum of the orders. -/
theorem order_mul {f g : Functions k} (hf : f ≠ 0) (hg : g ≠ 0) :
    order (f * g) = order f + order g := by
  have h := totalDegree_norm (f * g)
  rw [map_mul, totalDegree_mul_of_isDomain (norm_ne_zero hf) (norm_ne_zero hg), totalDegree_norm,
    totalDegree_norm] at h
  omega

/-- The order of a sum is at most the larger one of the orders. -/
theorem order_add_le (f g : Functions k) : order (f + g) ≤ max (order f) (order g) := by
  have h1 := totalDegree_add f.re g.re
  have h2 := totalDegree_add (X 0 * f.im) (X 0 * g.im)
  rw [← mul_add] at h2
  simp only [order, re_add, im_add]
  omega

open Classical in
/-- The **order of the pole at infinity** as a valuation: `exp (max (deg p) (deg q + 1))` for
`f = p(a, c) + q(a, c) b`. -/
def valuation : Valuation (Functions k) (WithZero (Multiplicative ℤ)) where
  toFun f := if f = 0 then 0 else .exp (order f : ℤ)
  map_zero' := if_pos rfl
  map_one' := by
    rw [if_neg one_ne_zero]
    simp [order]
  map_mul' f g := by
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    rw [if_neg hf, if_neg hg, if_neg (fun_mul_ne_zero hf hg), order_mul hf hg, Nat.cast_add,
      WithZero.exp_add]
  map_add_le_max' f g := by
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    rw [if_neg hf, if_neg hg]
    split_ifs with h
    · exact zero_le
    · rw [le_max_iff, WithZero.exp_le_exp, WithZero.exp_le_exp, ← le_max_iff]
      exact_mod_cast order_add_le f g

/-- The valuation of a function that is not zero. -/
theorem valuation_apply {f : Functions k} (hf : f ≠ 0) : valuation f = .exp 1 ^ order f := by
  rw [← WithZero.exp_nsmul, nsmul_one]; exact if_neg hf

/-- The valuation in terms of the order. -/
theorem valuation_le_iff (f : Functions k) (n : ℕ) : valuation f ≤ .exp 1 ^ n ↔ order f ≤ n := by
  by_cases hf : f = 0
  · simp [hf, order]
  · rw [valuation_apply hf, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_le_exp]
    simp

/-- Constants have no pole. -/
theorem valuation_algebraMap_le (c : k) : valuation (algebraMap k (Functions k) c) ≤ 1 := by
  refine ((valuation_le_iff _ 0).mpr ?_).trans_eq (pow_zero _)
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 2) k)]
  simp [order, MvPolynomial.algebraMap_eq]

/-- `exp 1` is larger than one. -/
theorem one_lt_exp_one : (1 : WithZero (Multiplicative ℤ)) < .exp 1 :=
  WithZero.exp_lt_exp.mpr zero_lt_one

/-- The valuation is trivial on the constants. -/
theorem valuation_algebraMap {c : k} (hc : c ≠ 0) :
    valuation (algebraMap k (Functions k) c) = 1 := by
  have h : algebraMap k (Functions k) c ≠ 0 := fun h =>
    hc ((algebraMap k (Functions k)).injective (h.trans (map_zero _).symm))
  refine (valuation_algebraMap_le c).antisymm ?_
  rw [valuation_apply h]
  exact one_le_pow_of_one_le' one_lt_exp_one.le _

end Order

section Hom

open Matrix

variable {C D : Type*} [CommRing C] [Algebra k C] [CommRing D] [Algebra k D]

variable (k) in
/-- The symmetric matrix `(a, b; b, c)` of the coordinate functions. -/
def coord : Matrix (Fin 2) (Fin 2) (Functions k) :=
  !![algebraMap (MvPolynomial (Fin 2) k) _ (X 0), omega; omega,
    algebraMap (MvPolynomial (Fin 2) k) _ (X 1)]

/-- The matrix of the coordinate functions is symmetric. -/
theorem isSymm_coord : (coord k).IsSymm :=
  Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl

/-- The matrix of the coordinate functions has determinant `-1`. -/
theorem det_coord : (coord k).det = -1 := by
  rw [det_fin_two]
  ext1 <;> simp [coord]

/-- The coordinate functions have a simple pole. -/
theorem valuation_coord (i j) : valuation (coord k i j) = .exp 1 := by
  have h : coord k i j ≠ 0 := fun h => by
    have h1 := congrArg QuadraticAlgebra.im h
    have h2 := congrArg QuadraticAlgebra.re h
    fin_cases i <;> fin_cases j <;> simp [coord] at h1 h2
  rw [valuation_apply h, (_ : order (coord k i j) = 1), pow_one]
  fin_cases i <;> fin_cases j <;> simp [order, coord]

/-- A homomorphism of algebras on the functions is given by its values at the coordinates. -/
theorem algHom_apply (φ : Functions k →ₐ[k] C) (f : Functions k) :
    φ f = aeval ![φ (coord k 0 0), φ (coord k 1 1)] f.re +
      aeval ![φ (coord k 0 0), φ (coord k 1 1)] f.im * φ (coord k 0 1) := by
  have h : φ.comp (IsScalarTower.toAlgHom k (MvPolynomial (Fin 2) k) (Functions k)) =
      aeval ![φ (coord k 0 0), φ (coord k 1 1)] := by
    ext i; fin_cases i <;> simp [coord]
  have e : f = algebraMap (MvPolynomial (Fin 2) k) _ f.re +
      algebraMap (MvPolynomial (Fin 2) k) _ f.im * coord k 0 1 := by
    ext1 <;> simp [coord]
  conv_lhs => rw [e, map_add, map_mul]
  rw [← h]
  rfl

/-- Two homomorphisms that agree on the coordinate functions are equal. -/
theorem algHom_ext {φ ψ : Functions k →ₐ[k] C} (h : (coord k).map φ = (coord k).map ψ) :
    φ = ψ := by
  ext f
  have e (i j) : φ (coord k i j) = ψ (coord k i j) := congrFun (congrFun h i) j
  rw [algHom_apply, algHom_apply ψ, e, e, e]

/-- The **value** of the functions at a symmetric matrix of determinant `-1`. -/
def eval (S : Matrix (Fin 2) (Fin 2) C) (hS : S.IsSymm) (hd : S.det = -1) :
    Functions k →ₐ[k] C :=
  AlgHom.ofLinearMap
    { toFun f := aeval ![S 0 0, S 1 1] f.re + aeval ![S 0 0, S 1 1] f.im * S 0 1
      map_add' f g := by simp only [re_add, im_add, map_add]; ring
      map_smul' c f := by simp }
    (by simp)
    (fun f g => by
      have h1 : S 1 0 = S 0 1 := hS.apply 0 1
      rw [det_fin_two, h1] at hd
      simp only [re_mul, im_mul, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_mul, aeval_X,
        cons_val_zero, cons_val_one, map_one, zero_mul, add_zero]
      linear_combination aeval ![S 0 0, S 1 1] f.im * aeval ![S 0 0, S 1 1] g.im * hd)

/-- The coordinates of a matrix are its entries. -/
theorem coord_map_eval (S : Matrix (Fin 2) (Fin 2) C) (hS : S.IsSymm) (hd : S.det = -1) :
    (coord k).map (eval S hS hd) = S := by
  have h1 : S 1 0 = S 0 1 := hS.apply 0 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [coord, eval, h1]

/-- The coordinates of a point form a symmetric matrix. -/
theorem isSymm_map (φ : Functions k →ₐ[k] C) : ((coord k).map φ).IsSymm := isSymm_coord.map _

/-- The coordinates of a point form a matrix of determinant `-1`. -/
theorem det_map (φ : Functions k →ₐ[k] C) : ((coord k).map φ).det = -1 := by
  rw [← AlgHom.mapMatrix_apply, ← AlgHom.map_det, det_coord, map_neg, map_one]

end Hom

section Action

open Matrix

variable {C D : Type*} [CommRing C] [Algebra k C] [CommRing D] [Algebra k D]

/-- The matrix `gᵀ S g`. -/
def conj (g : SpecialLinearGroup (Fin 2) k) (S : Matrix (Fin 2) (Fin 2) C) :
    Matrix (Fin 2) (Fin 2) C :=
  ((g : Matrix (Fin 2) (Fin 2) k).map (algebraMap k C))ᵀ * S *
    (g : Matrix (Fin 2) (Fin 2) k).map (algebraMap k C)

/-- `gᵀ S g` for matrices over the field. -/
theorem conj_self (g : SpecialLinearGroup (Fin 2) k) (S : Matrix (Fin 2) (Fin 2) k) :
    conj g S = (g : Matrix (Fin 2) (Fin 2) k)ᵀ * S * (g : Matrix (Fin 2) (Fin 2) k) := by
  rw [conj, Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id]

/-- The entries of `gᵀ S g`. -/
theorem conj_apply (g : SpecialLinearGroup (Fin 2) k) (S : Matrix (Fin 2) (Fin 2) C) (i j) :
    conj g S i j = ∑ m, ∑ l, algebraMap k C (g l i * g m j) * S l m := by
  simp only [conj, mul_apply, transpose_apply, map_apply, Finset.sum_mul, map_mul]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring

/-- `gᵀ S g` is symmetric if `S` is. -/
theorem isSymm_conj (g : SpecialLinearGroup (Fin 2) k) {S : Matrix (Fin 2) (Fin 2) C}
    (hS : S.IsSymm) : (conj g S).IsSymm := by
  simp only [IsSymm, conj, transpose_mul, transpose_transpose, hS.eq, mul_assoc]

/-- `gᵀ S g` has the determinant of `S`. -/
theorem det_conj (g : SpecialLinearGroup (Fin 2) k) (S : Matrix (Fin 2) (Fin 2) C) :
    (conj g S).det = S.det := by
  have h : ((g : Matrix (Fin 2) (Fin 2) k).map (algebraMap k C)).det = 1 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, g.2, map_one]
  rw [conj, det_mul, det_mul, det_transpose, h, one_mul, mul_one]

/-- `S ↦ gᵀ S g` is a right action. -/
theorem conj_mul (g h : SpecialLinearGroup (Fin 2) k) (S : Matrix (Fin 2) (Fin 2) C) :
    conj (g * h) S = conj h (conj g S) := by
  simp only [conj, SpecialLinearGroup.coe_mul, Matrix.map_mul, transpose_mul, mul_assoc]

/-- The unit acts trivially. -/
theorem conj_one (S : Matrix (Fin 2) (Fin 2) C) :
    conj (1 : SpecialLinearGroup (Fin 2) k) S = S := by
  simp [conj]

/-- `S ↦ gᵀ S g` commutes with homomorphisms of algebras. -/
theorem conj_map (φ : C →ₐ[k] D) (g : SpecialLinearGroup (Fin 2) k)
    (S : Matrix (Fin 2) (Fin 2) C) : (conj g S).map φ = conj g (S.map φ) := by
  have h : ((g : Matrix (Fin 2) (Fin 2) k).map (algebraMap k C)).map φ =
      (g : Matrix (Fin 2) (Fin 2) k).map (algebraMap k D) := by
    ext i j; simp
  rw [conj, Matrix.map_mul, Matrix.map_mul, transpose_map, h, conj]

/-- The function `S ↦ f(gᵀ S g)`. -/
def act (g : SpecialLinearGroup (Fin 2) k) : Functions k →ₐ[k] Functions k :=
  eval (conj g (coord k)) (isSymm_conj g isSymm_coord) ((det_conj g _).trans det_coord)

/-- The coordinates of `gᵀ S g`. -/
theorem coord_map_act (g : SpecialLinearGroup (Fin 2) k) :
    (coord k).map (act g) = conj g (coord k) := coord_map_eval _ _ _

/-- The unit acts trivially on the functions. -/
theorem act_one : act (1 : SpecialLinearGroup (Fin 2) k) = AlgHom.id k _ :=
  algHom_ext <| by rw [coord_map_act, conj_one, AlgHom.coe_id, Matrix.map_id]

/-- Products act on the functions by one factor after the other. -/
theorem act_mul (g h : SpecialLinearGroup (Fin 2) k) : act (g * h) = (act g).comp (act h) :=
  algHom_ext <| by
    rw [coord_map_act, conj_mul, ← coord_map_act g, ← conj_map, ← coord_map_act h, AlgHom.coe_comp,
      Matrix.map_map]

variable (k) in
/-- The **action** of `SL₂` on the functions: `(g f)(S) = f(gᵀ S g)`. -/
abbrev action : MulSemiringAction (SpecialLinearGroup (Fin 2) k) (Functions k) where
  smul g f := act g f
  one_smul f := by
    change act 1 f = f
    rw [act_one, AlgHom.id_apply]
  mul_smul g h f := by
    change act (g * h) f = act g (act h f)
    rw [act_mul, AlgHom.comp_apply]
  smul_zero g := map_zero (act g)
  smul_add g := map_add (act g)
  smul_one g := map_one (act g)
  smul_mul g := map_mul (act g)

/-- If a valuation is at most one on constants and at most `γ` at the points `x i`, then it is at
most `γ ^ n` on the value of a polynomial of degree `n`. -/
theorem valuation_aeval_le {Γ σ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation C Γ)
    (hv : ∀ c : k, v (algebraMap k C c) ≤ 1) {x : σ → C} {γ : Γ} (h1 : 1 ≤ γ)
    (hx : ∀ i, v (x i) ≤ γ) (p : MvPolynomial σ k) : v (aeval x p) ≤ γ ^ p.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine v.map_sum_le fun m hm => ?_
  rw [map_mul, map_prod]
  refine (mul_le_of_le_one_left' (hv _)).trans ?_
  calc ∏ i ∈ m.support, v (x i ^ m i) ≤ ∏ i ∈ m.support, γ ^ m i :=
        Finset.prod_le_prod' fun i _ => by rw [map_pow]; exact pow_le_pow_left' (hx i) _
    _ = γ ^ m.degree := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
    _ ≤ γ ^ p.totalDegree := pow_le_pow_right₀ h1 (le_totalDegree hm)

/-- The entries of `gᵀ S g` have a simple pole at most. -/
theorem valuation_act_coord_le (g : SpecialLinearGroup (Fin 2) k) (i j) :
    valuation (act g (coord k i j)) ≤ .exp 1 := by
  change valuation ((coord k).map (act g) i j) ≤ _
  rw [coord_map_act, conj_apply]
  refine valuation.map_sum_le fun m _ => valuation.map_sum_le fun l _ => ?_
  rw [map_mul, valuation_coord]
  exact mul_le_of_le_one_left' (valuation_algebraMap_le _)

/-- The group does not raise the order of a pole. -/
theorem valuation_act_le (g : SpecialLinearGroup (Fin 2) k) (f : Functions k) :
    valuation (act g f) ≤ valuation f := by
  by_cases hf : f = 0
  · simp [hf]
  have h1 := one_lt_exp_one.le
  have h (p : MvPolynomial (Fin 2) k) := valuation_aeval_le valuation valuation_algebraMap_le h1
    (x := ![act g (coord k 0 0), act g (coord k 1 1)])
    (fun i => by fin_cases i; exacts [valuation_act_coord_le g 0 0, valuation_act_coord_le g 1 1]) p
  rw [valuation_apply hf, algHom_apply]
  refine (valuation.map_add _ _).trans (max_le ((h _).trans ?_) ?_)
  · exact pow_le_pow_right₀ h1 (le_max_left _ _)
  · by_cases hq : f.im = 0
    · simp [hq]
    · rw [map_mul]
      refine (mul_le_mul' (h _) (valuation_act_coord_le g 0 1)).trans ?_
      rw [← pow_succ]
      exact pow_le_pow_right₀ h1 (totalDegree_im_lt hq)

/-- The order of the pole at infinity is **invariant** under the group. -/
theorem valuation_act (g : SpecialLinearGroup (Fin 2) k) (f : Functions k) :
    valuation (act g f) = valuation f := by
  refine (valuation_act_le g f).antisymm ?_
  have h := valuation_act_le g⁻¹ (act g f)
  rwa [← AlgHom.comp_apply, ← act_mul, inv_mul_cancel, act_one] at h

end Action

end ComplementaryLemmas.SymmetricMatrix
