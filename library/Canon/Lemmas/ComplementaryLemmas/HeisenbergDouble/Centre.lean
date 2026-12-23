/-
The centre of the twisted bracket on pairs of 2 × 2 matrices of determinant one.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The centre of the twisted bracket on pairs of matrices of determinant one

Let `N(0)`, `N(1)` be the two matrices of coordinates on `SL₂ × SL₂` over a field of characteristic
zero, and take a bracket with the closed forms of `ComplementaryLemmas.HeisenbergDouble.cyclic_sum`:
`{N(a) ⊗ N(a)} = r₊ (N(a) ⊗ N(a)) - (N(a) ⊗ N(a)) r₊` for each matrix and
`{N(0) ⊗ N(1)} = r₊ (N(0) ⊗ N(1)) + (N(0) ⊗ N(1)) r₋` between the two. A function that commutes
with all entries is then a constant.

The proof evaluates functions at the generic product of four elementary matrices. There the bracket
is non-degenerate, because it is so at the identity, and so all partial derivatives of the value
vanish. Over a local ring every matrix of determinant one is such a product, so the function is
constant locally, and hence constant.

## Main results

* `ComplementaryLemmas.HeisenbergDouble.exists_elementary_eq`: over a local ring a matrix of determinant
  one is a product of four elementary matrices.
* `ComplementaryLemmas.HeisenbergDouble.exists_eq_algebraMap_of_bracket_eq_zero`: the centre of the
  bracket consists of the constants.
-/

open MvPolynomial

namespace ComplementaryLemmas.HeisenbergDouble

variable {k : Type*} [Field k]

/-- In characteristic zero a polynomial whose partial derivatives all vanish is constant. -/
theorem eq_C_of_pderiv_eq_zero [CharZero k] {σ : Type*} {p : MvPolynomial σ k}
    (h : ∀ i, pderiv i p = 0) : p = C (coeff 0 p) := by
  classical
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (Ne.symm hm)
    have hm' : m = (m - Finsupp.single i 1) + Finsupp.single i 1 := by
      refine (tsub_add_cancel_of_le ?_).symm
      rw [Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.2 hi
    have hc := congrArg (coeff (m - Finsupp.single i 1)) (h i)
    rw [coeff_pderiv, ← hm', coeff_zero] at hc
    exact (mul_eq_zero.1 hc).resolve_right (Nat.cast_add_one_ne_zero _)

/-- The chain rule for a polynomial in finitely many variables. -/
theorem eq_sum_pderiv {σ T : Type*} [Fintype σ] [CommRing T] [Algebra k T]
    (e : MvPolynomial σ k →ₐ[k] T) (δ : MvPolynomial σ k →ₗ[k] T)
    (hδ : ∀ p q, δ (p * q) = e p * δ q + e q * δ p) (p : MvPolynomial σ k) :
    δ p = ∑ i, e (pderiv i p) * δ (X i) := by
  classical
  have h1 : δ 1 = 0 := by
    have := hδ 1 1
    rw [mul_one, map_one e, one_mul] at this
    exact left_eq_add.1 this
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← mul_one (C a), ← smul_eq_C_mul, map_smul, h1, smul_zero]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [hδ, hp, Finset.mul_sum]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib,
      pderiv_X, Pi.single_apply]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun j _ => by ring

/-- The entries of the product of four elementary matrices, upper and lower in turn. -/
def elementary {R : Type*} [CommRing R] (s : Fin 4 → R) : Fin 2 → Fin 2 → R :=
  ![![1 + s 0 * s 1 + ((1 + s 0 * s 1) * s 2 + s 0) * s 3, (1 + s 0 * s 1) * s 2 + s 0],
    ![s 1 + (s 1 * s 2 + 1) * s 3, s 1 * s 2 + 1]]

/-- A product of elementary matrices has determinant one. -/
theorem elementary_det {R : Type*} [CommRing R] (s : Fin 4 → R) :
    elementary s 0 0 * elementary s 1 1 - elementary s 0 1 * elementary s 1 0 = 1 := by
  simp only [elementary, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Ring homomorphisms carry products of elementary matrices to such products. -/
theorem map_elementary {R T F : Type*} [CommRing R] [CommRing T] [FunLike F R T]
    [RingHomClass F R T] (g : F) (s : Fin 4 → R) (i j : Fin 2) :
    g (elementary s i j) = elementary (fun r => g (s r)) i j := by
  fin_cases i <;> fin_cases j <;> simp [elementary]

/-- Over a local ring every matrix of determinant one is a product of four elementary ones. -/
theorem exists_elementary_eq {R : Type*} [CommRing R] [IsLocalRing R] {N : Fin 2 → Fin 2 → R}
    (h : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 1) : ∃ s, elementary s = N := by
  have key : ∀ v : R, IsUnit (N 1 0 - v * N 1 1) → ∃ s, elementary s = N := by
    rintro v ⟨t, ht⟩
    have hinv : (t : R) * (↑t⁻¹ : R) = 1 := t.mul_inv
    refine ⟨![(N 0 0 - v * N 0 1 - 1) * ↑t⁻¹, t, (N 1 1 - 1) * ↑t⁻¹, v], ?_⟩
    have h01 : (1 + (N 0 0 - v * N 0 1 - 1) * ↑t⁻¹ * t) * ((N 1 1 - 1) * ↑t⁻¹) +
        (N 0 0 - v * N 0 1 - 1) * ↑t⁻¹ = N 0 1 := by
      linear_combination ((N 0 0 - v * N 0 1 - 1) * (N 1 1 - 1) * ↑t⁻¹ + N 0 1) * hinv +
        ↑t⁻¹ * h - N 0 1 * ↑t⁻¹ * ht
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp only [elementary, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · rw [h01]
      linear_combination (N 0 0 - v * N 0 1 - 1) * hinv
    · exact h01
    · linear_combination (N 1 1 - 1) * v * hinv + ht
    · linear_combination (N 1 1 - 1) * hinv
  by_cases hc : IsUnit (N 1 0)
  · exact key 0 (by rwa [zero_mul, sub_zero])
  · have hd : IsUnit (N 1 1) := by
      have h1 : IsUnit (N 0 0 * N 1 1) := by
        have hn : -(N 0 1 * N 1 0) ∈ nonunits R := by
          rw [mem_nonunits_iff, IsUnit.neg_iff]
          exact fun hu => hc (isUnit_of_mul_isUnit_right hu)
        by_contra hu
        exact IsLocalRing.nonunits_add hu hn (by rw [← sub_eq_add_neg, h]; exact isUnit_one)
      exact isUnit_of_mul_isUnit_right h1
    refine key (-1) ?_
    by_contra hu
    refine IsLocalRing.nonunits_add hu (b := -N 1 0) ?_ ?_
    · rwa [mem_nonunits_iff, IsUnit.neg_iff]
    · convert hd using 1
      ring

section Bracket

variable {A : Type*} [CommRing A] [Algebra k A] {B : A →ₗ[k] A →ₗ[k] A}
  {x : Fin 2 → Fin 2 → Fin 2 → A}
  (leib : ∀ f g h, B f (g * h) = g * B f h + h * B f g)
  (same : ∀ a i j k l, B (x a i j) (x a k l) =
    (if i = k then (if j = l then 0 else x a i j * x a k l)
      else (if j = l then -(x a i j * x a k l) else 0)) +
      (if i = 1 ∧ k = 0 then 2 * (x a 0 j * x a 1 l) else 0) -
      (if j = 0 ∧ l = 1 then 2 * (x a i 1 * x a k 0) else 0))
  (mixed : ∀ i j k l, B (x 0 i j) (x 1 k l) =
    (if i = k then (if j = l then x 0 i j * x 1 k l else 0)
      else (if j = l then 0 else -(x 0 i j * x 1 k l))) +
      (if i = 1 ∧ k = 0 then 2 * (x 0 0 j * x 1 1 l) else 0) +
      (if j = 1 ∧ l = 0 then 2 * (x 0 i 0 * x 1 k 1) else 0))
  (mixed' : ∀ i j k l, B (x 1 k l) (x 0 i j) = -B (x 0 i j) (x 1 k l))

/-- The positions of three entries of a matrix, which are coordinates near the identity. -/
def corner : Fin 3 → Fin 2 × Fin 2 := ![(0, 0), (0, 1), (1, 0)]

omit [CommRing A] [Algebra k A] in
/-- A sum over the coordinates of two matrices. -/
theorem sum_corner {M : Type*} [AddCommMonoid M] (g : Fin 2 × Fin 3 → M) :
    ∑ p, g p = (g (0, 0) + g (0, 1) + g (0, 2)) + (g (1, 0) + g (1, 1) + g (1, 2)) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]

include same mixed mixed'

/-- At the identity the bracket pairs the coordinates of the two matrices perfectly. -/
theorem det_ne_zero_of_eq_one [CharZero k] {e : A →ₐ[k] k}
    (he : ∀ a i j, e (x a i j) = if i = j then 1 else 0) :
    (Matrix.of fun p y : Fin 2 × Fin 3 => e (B (x y.1 (corner y.2).1 (corner y.2).2)
      (x p.1 (corner p.2).1 (corner p.2).2))).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, h0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  have h' : ∀ y : Fin 2 × Fin 3, ∑ p, v p * e (B (x y.1 (corner y.2).1 (corner y.2).2)
      (x p.1 (corner p.2).1 (corner p.2).2)) = 0 := fun y => congrFun h0 y
  have hs : ∀ a i j l m, e (B (x a i j) (x a l m)) = 0 := by
    intro a i j l m
    rw [same]
    fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;> simp [he]
  have hm : ∀ i j l m, e (B (x 0 i j) (x 1 l m)) =
      if i = j then (if l = m then (if i = l then 1 else -1) else 0) else
        if i = m ∧ j = l then 2 else 0 := by
    intro i j l m
    rw [mixed]
    fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;> simp [he, map_ofNat]
  have h10 : v (1, 0) = 0 := by simpa [sum_corner, corner, hs, hm] using h' (0, 0)
  have h11 : v (1, 1) = 0 := by simpa [sum_corner, corner, hs, hm] using h' (0, 2)
  have h12 : v (1, 2) = 0 := by simpa [sum_corner, corner, hs, hm] using h' (0, 1)
  have h00 : v (0, 0) = 0 := by simpa [sum_corner, corner, hs, hm, mixed'] using h' (1, 0)
  have h01 : v (0, 1) = 0 := by simpa [sum_corner, corner, hs, hm, mixed'] using h' (1, 2)
  have h02 : v (0, 2) = 0 := by simpa [sum_corner, corner, hs, hm, mixed'] using h' (1, 1)
  refine hv (funext fun p => ?_)
  obtain ⟨a, r⟩ := p
  fin_cases a <;> fin_cases r <;> assumption

include leib in
/-- The generic point, a product of elementary matrices, sends every element that commutes with all
entries to a constant. -/
theorem pderiv_eq_zero_of_bracket_eq_zero [CharZero k]
    {π : MvPolynomial (Fin 2 × Fin 2 × Fin 2) k →ₐ[k] A} (hπ : Function.Surjective π)
    (hx : ∀ a i j, π (X (a, i, j)) = x a i j)
    (hdet : ∀ a, x a 0 0 * x a 1 1 - x a 0 1 * x a 1 0 = 1)
    {e : A →ₐ[k] MvPolynomial (Fin 2 × Fin 4) k}
    (he : ∀ a i j, e (x a i j) = elementary (fun r => X (a, r)) i j)
    {f : A} (hf : ∀ a i j, B (x a i j) f = 0) (m : Fin 2 × Fin 4) : pderiv m (e f) = 0 := by
  obtain ⟨F, rfl⟩ := hπ f
  set v : Fin 2 → Fin 2 → Fin 2 → MvPolynomial (Fin 2 × Fin 4) k :=
    fun a i j => e (π (pderiv (a, i, j) F)) with hv
  -- the two chain rules
  have h1 : ∀ b k l, ∑ q : Fin 2 × Fin 2 × Fin 2,
      v q.1 q.2.1 q.2.2 * e (B (x b k l) (x q.1 q.2.1 q.2.2)) = 0 := by
    intro b k' l
    have := eq_sum_pderiv (e.comp π) (e.toLinearMap ∘ₗ B (x b k' l) ∘ₗ π.toLinearMap)
      (fun p q => by simp [leib]) F
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hf, map_zero] at this
    rw [this]
    exact Finset.sum_congr rfl fun q _ => by rw [← hx q.1 q.2.1 q.2.2]; rfl
  have h2 : pderiv m (e (π F)) = ∑ q : Fin 2 × Fin 2 × Fin 2,
      v q.1 q.2.1 q.2.2 * pderiv m (e (x q.1 q.2.1 q.2.2)) := by
    have := eq_sum_pderiv (e.comp π) ((pderiv m).toLinearMap ∘ₗ e.toLinearMap ∘ₗ π.toLinearMap)
      (fun p q => by simp) F
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at this
    refine this.trans (Finset.sum_congr rfl fun q _ => by rw [← hx q.1 q.2.1 q.2.2]; rfl)
  -- the determinants are constant
  have d1 : ∀ a b k l, e (x a 1 1) * e (B (x b k l) (x a 0 0)) +
      e (x a 0 0) * e (B (x b k l) (x a 1 1)) - e (x a 1 0) * e (B (x b k l) (x a 0 1)) -
      e (x a 0 1) * e (B (x b k l) (x a 1 0)) = 0 := by
    intro a b k' l
    have h1 : B (x b k' l) 1 = 0 := by
      have := leib (x b k' l) 1 1
      rw [mul_one, one_mul] at this
      exact left_eq_add.1 this
    rw [← hdet a, map_sub, leib, leib] at h1
    have := congrArg e h1
    simp only [map_add, map_sub, map_mul, map_zero] at this
    linear_combination this
  have d2 : ∀ a, e (x a 1 1) * pderiv m (e (x a 0 0)) + e (x a 0 0) * pderiv m (e (x a 1 1)) -
      e (x a 1 0) * pderiv m (e (x a 0 1)) - e (x a 0 1) * pderiv m (e (x a 1 0)) = 0 := by
    intro a
    have := congrArg (fun y => pderiv m (e y)) (hdet a)
    simp only [map_sub, map_mul, map_one, pderiv_one, Derivation.leibniz, smul_eq_mul] at this
    linear_combination this
  -- eliminate the fourth entry of each matrix
  let w : Fin 2 × Fin 3 → MvPolynomial (Fin 2 × Fin 4) k := fun p =>
    e (x (1 - p.1) 0 0) * (e (x p.1 0 0) * v p.1 (corner p.2).1 (corner p.2).2 -
      v p.1 1 1 * ![e (x p.1 1 1), -e (x p.1 1 0), -e (x p.1 0 1)] p.2)
  have hw : w = 0 := by
    refine Matrix.eq_zero_of_vecMul_eq_zero (M := Matrix.of fun p y : Fin 2 × Fin 3 =>
      e (B (x y.1 (corner y.2).1 (corner y.2).2) (x p.1 (corner p.2).1 (corner p.2).2)))
      (fun h => ?_) (funext fun y => ?_)
    · refine det_ne_zero_of_eq_one same mixed mixed'
        (e := (aeval (fun _ => 0) : MvPolynomial (Fin 2 × Fin 4) k →ₐ[k] k).comp e)
        (fun a i j => ?_) ?_
      · rw [AlgHom.comp_apply, he]
        fin_cases i <;> fin_cases j <;> simp [elementary]
      · have := congrArg (aeval (fun _ => 0) : MvPolynomial (Fin 2 × Fin 4) k →ₐ[k] k) h
        rw [map_zero, AlgHom.map_det] at this
        exact this
    · change ∑ p, w p * e (B (x y.1 (corner y.2).1 (corner y.2).2)
        (x p.1 (corner p.2).1 (corner p.2).2)) = 0
      generalize y.1 = b
      generalize corner y.2 = c
      have h := h1 b c.1 c.2
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at h
      simp only [sum_corner, corner, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        sub_zero, sub_self]
      linear_combination e (x 0 0 0) * e (x 1 0 0) * h -
        e (x 1 0 0) * v 0 1 1 * d1 0 b c.1 c.2 - e (x 0 0 0) * v 1 1 1 * d1 1 b c.1 c.2
  have hw' : e (x 0 0 0) * e (x 1 0 0) * pderiv m (e (π F)) = 0 := by
    have h := fun p => congrFun hw p
    have h00 := h (0, 0)
    have h01 := h (0, 1)
    have h02 := h (0, 2)
    have h10 := h (1, 0)
    have h11 := h (1, 1)
    have h12 := h (1, 2)
    simp only [corner, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        sub_zero, sub_self, Pi.zero_apply] at h00 h01 h02 h10 h11 h12
    rw [h2]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    linear_combination h00 * pderiv m (e (x 0 0 0)) + h01 * pderiv m (e (x 0 0 1)) +
      h02 * pderiv m (e (x 0 1 0)) + h10 * pderiv m (e (x 1 0 0)) +
      h11 * pderiv m (e (x 1 0 1)) + h12 * pderiv m (e (x 1 1 0)) +
      e (x 1 0 0) * v 0 1 1 * d2 0 + e (x 0 0 0) * v 1 1 1 * d2 1
  refine (mul_eq_zero.1 hw').resolve_left fun h => ?_
  have := congrArg (aeval (fun _ => 0) : MvPolynomial (Fin 2 × Fin 4) k →ₐ[k] k) h
  simp [he, elementary] at this

include leib in
/-- **The centre of the bracket.** In characteristic zero an element that commutes with every entry
of both matrices is a constant. -/
theorem exists_eq_algebraMap [CharZero k]
    {π : MvPolynomial (Fin 2 × Fin 2 × Fin 2) k →ₐ[k] A} (hπ : Function.Surjective π)
    (hx : ∀ a i j, π (X (a, i, j)) = x a i j)
    (hdet : ∀ a, x a 0 0 * x a 1 1 - x a 0 1 * x a 1 0 = 1)
    {e : A →ₐ[k] MvPolynomial (Fin 2 × Fin 4) k}
    (he : ∀ a i j, e (x a i j) = elementary (fun r => X (a, r)) i j)
    {f : A} (hf : ∀ a i j, B (x a i j) f = 0) : ∃ c, f = algebraMap k A c := by
  have hc := eq_C_of_pderiv_eq_zero
    (pderiv_eq_zero_of_bracket_eq_zero leib same mixed mixed' hπ hx hdet he hf)
  refine ⟨coeff 0 (e f), sub_eq_zero.1 (eq_zero_of_localization _ fun J hJ => ?_)⟩
  choose s hs using fun a => exists_elementary_eq
    (N := fun i j => algebraMap A (Localization.AtPrime J) (x a i j))
    (by simp only [← map_mul, ← map_sub, hdet, map_one])
  let θ : MvPolynomial (Fin 2 × Fin 4) k →ₐ[k] Localization.AtPrime J := aeval fun q => s q.1 q.2
  have hθ : ∀ g, θ (e g) = algebraMap A (Localization.AtPrime J) g := by
    intro g
    obtain ⟨G, rfl⟩ := hπ g
    have : (θ.comp e).comp π =
        (IsScalarTower.toAlgHom k A (Localization.AtPrime J)).comp π := by
      refine MvPolynomial.algHom_ext fun q => ?_
      obtain ⟨a, i, j⟩ := q
      simp only [AlgHom.comp_apply, hx, he, map_elementary, IsScalarTower.coe_toAlgHom', θ,
        aeval_X, hs]
    exact DFunLike.congr_fun this G
  rw [map_sub, ← hθ f, hc, coeff_C, if_pos rfl, sub_eq_zero, ← IsScalarTower.algebraMap_apply,
    ← algebraMap_eq, AlgHom.commutes]

end Bracket

/-- **The centre of the bracket on pairs of matrices of determinant one.** Let `I` be the ideal of
`det N(0) = det N(1) = 1` in the polynomials in the entries of two matrices over a field of
characteristic zero. For the bracket with the closed forms `same` and `mixed` a function that
commutes with every entry is a constant. -/
theorem exists_eq_algebraMap_of_bracket_eq_zero [CharZero k]
    {I : Ideal (MvPolynomial (Fin 2 × Fin 2 × Fin 2) k)}
    (hI : I = Ideal.span (Set.range fun a : Fin 2 =>
      X (a, 0, 0) * X (a, 1, 1) - X (a, 0, 1) * X (a, 1, 0) - 1))
    {B : (MvPolynomial (Fin 2 × Fin 2 × Fin 2) k ⧸ I) →ₗ[k]
      (MvPolynomial (Fin 2 × Fin 2 × Fin 2) k ⧸ I) →ₗ[k]
        MvPolynomial (Fin 2 × Fin 2 × Fin 2) k ⧸ I}
    {x : Fin 2 → Fin 2 → Fin 2 → MvPolynomial (Fin 2 × Fin 2 × Fin 2) k ⧸ I}
    (hx : ∀ a i j, x a i j = Ideal.Quotient.mk I (X (a, i, j)))
    (leib : ∀ f g h, B f (g * h) = g * B f h + h * B f g)
    (same : ∀ a i j k l, B (x a i j) (x a k l) =
      (if i = k then (if j = l then 0 else x a i j * x a k l)
        else (if j = l then -(x a i j * x a k l) else 0)) +
        (if i = 1 ∧ k = 0 then 2 * (x a 0 j * x a 1 l) else 0) -
        (if j = 0 ∧ l = 1 then 2 * (x a i 1 * x a k 0) else 0))
    (mixed : ∀ i j k l, B (x 0 i j) (x 1 k l) =
      (if i = k then (if j = l then x 0 i j * x 1 k l else 0)
        else (if j = l then 0 else -(x 0 i j * x 1 k l))) +
        (if i = 1 ∧ k = 0 then 2 * (x 0 0 j * x 1 1 l) else 0) +
        (if j = 1 ∧ l = 0 then 2 * (x 0 i 0 * x 1 k 1) else 0))
    (mixed' : ∀ i j k l, B (x 1 k l) (x 0 i j) = -B (x 0 i j) (x 1 k l))
    {f : MvPolynomial (Fin 2 × Fin 2 × Fin 2) k ⧸ I} (hf : ∀ a i j, B (x a i j) f = 0) :
    ∃ c, f = algebraMap k _ c := by
  let φ : MvPolynomial (Fin 2 × Fin 2 × Fin 2) k →ₐ[k] MvPolynomial (Fin 2 × Fin 4) k :=
    aeval fun q => elementary (fun r => X (q.1, r)) q.2.1 q.2.2
  have hφ : ∀ p ∈ I, φ p = 0 := by
    intro p hp
    rw [hI] at hp
    refine (Ideal.span_le (I := RingHom.ker φ.toRingHom)).2 ?_ hp
    rintro _ ⟨a, rfl⟩
    change φ _ = 0
    simp only [map_sub, map_mul, map_one, φ, aeval_X]
    rw [elementary_det, sub_self]
  refine exists_eq_algebraMap leib same mixed mixed' (π := Ideal.Quotient.mkₐ k I)
    (Ideal.Quotient.mkₐ_surjective k I) (fun a i j => (hx a i j).symm) (fun a => ?_)
    (e := Ideal.Quotient.liftₐ I φ hφ) (fun a i j => ?_) hf
  · simp only [hx, ← map_mul, ← map_sub]
    rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq, hI]
    exact Ideal.subset_span ⟨a, rfl⟩
  · rw [hx]
    exact aeval_X _ _

end ComplementaryLemmas.HeisenbergDouble
