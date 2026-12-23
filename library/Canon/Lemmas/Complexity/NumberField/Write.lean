import Canon.Lemmas.Complexity.NumberField.Computable
import Canon.Lemmas.Complexity.PolyTime.CoordinateList
import Canon.Lemmas.Complexity.PolyTime.IntDet
import Canon.Lemmas.Complexity.PolyTime.NatGcd
import Canon.Lemmas.JonesCounting.WriteWord
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Writing the value of a function into a number field, in polynomial time

Let `K` be a field with a finite basis `b` over `ℚ`. A function into `K` that is computed in
polynomial time (`Complexity.FieldPolyTime b f`) is given by fractions `N / D` of two
combinations of the basis with integer coefficients. This file computes, in polynomial time,
the word `Complexity.coordinateCode b (f a)` that writes the value by the numerators and the
denominators, in lowest terms, of its coordinates.

The coordinates `y` of `N / D` solve the linear system `A y = d • N` over the integers, with
`A` the matrix of the multiplication by `D` along a multiplication table with denominator `d`
(`Complexity.IntVec.mulMatrix`). This matrix is invertible (`det_mulMatrix_ne_zero`), so the
coordinates are quotients of two determinants by Cramer's rule (`Frac.repr_val_mul_det`), and
the determinants are computed by `Complexity.intDet`. The quotient of two integers is brought
to lowest terms with `Nat.gcd` (`Complexity.quotPairs`).

* `Complexity.PolyTime.map_coordinateList_fracVal`: the list of the coordinates of the value of
  a fraction computed in polynomial time.
* `Complexity.FieldPolyTime.coordinateCode`: the word of the value.
-/

namespace Complexity

open PCode Computability

attribute [local instance] Complexity.instPCodeMachineLetter

variable {n : ℕ} {K : Type*} [Field K] [Algebra ℚ K]

namespace IntVec

/-- The matrix of integers of the multiplication by the value of `D` along a multiplication
table: the entry in the row `k` and the column `j` is the coordinate `k` of the denominator of
the table times the product of the value of `D` and the basis vector `j`. -/
def mulMatrix (T : MulTable n) (D : IntVec n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun k j => NatDiff.val (mul T D (single j (1, 0)) k)

variable {b : Module.Basis (Fin n) ℚ K} {T : MulTable n}

/-- The matrix of the multiplication by the value of `D`, applied to a vector of rational
numbers: the coordinates of the denominator of the table times the value of `D` times the
combination of the basis with these rational numbers as coefficients. -/
theorem mulMatrix_mulVec (hT : T.IsTableOf b) (D : IntVec n) (y : Fin n → ℚ) (k : Fin n) :
    ((mulMatrix T D).map (Int.cast : ℤ → ℚ)).mulVec y k =
      b.repr ((T.den : K) * (val b D * ∑ j, y j • b j)) k := by
  have h1 : (T.den : K) * (val b D * ∑ j, y j • b j) =
      ∑ j, y j • val b (mul T D (single j (1, 0))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [val_mul b hT, val_single]
    simp only [Nat.cast_one, Nat.cast_zero, sub_zero, one_mul]
    rw [mul_smul_comm, mul_smul_comm]
  rw [h1, map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Finsupp.smul_apply, repr_val, smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct, mulMatrix, Matrix.map_apply, Matrix.of_apply,
    NatDiff.val]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- **The multiplication by a nonzero element is invertible**: the determinant of its matrix
of integers is not zero. -/
theorem det_mulMatrix_ne_zero (hT : T.IsTableOf b) {D : IntVec n} (hD : val b D ≠ 0) :
    (mulMatrix T D).det ≠ 0 := by
  intro h0
  have h1 : ((mulMatrix T D).map (Int.cast : ℤ → ℚ)).det = 0 := by
    have h := Int.cast_det (R := ℚ) (mulMatrix T D)
    rw [h0, Int.cast_zero] at h
    exact h.symm
  obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h1
  have h2 : ∀ k, b.repr ((T.den : K) * (val b D * ∑ j, y j • b j)) k = 0 := fun k => by
    rw [← mulMatrix_mulVec hT, hy]
    rfl
  have h3 : (T.den : K) * (val b D * ∑ j, y j • b j) = 0 :=
    b.repr.injective (by rw [map_zero]; exact Finsupp.ext h2)
  have h4 : ∑ j, y j • b j = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h hT.den_ne_zero
    · exact (mul_eq_zero.1 h).resolve_left hD
  refine hy0 (funext fun j => ?_)
  have h5 : b.repr (∑ j, y j • b j) j = y j := by rw [b.repr_sum_self]
  rw [← h5, h4, map_zero]
  rfl

end IntVec

namespace Frac

variable {b : Module.Basis (Fin n) ℚ K} {T : MulTable n}

/-- **Cramer's rule for the coordinates of the value of a fraction.** The coordinate `i` of the
value of a valid fraction `N / D`, times the determinant of the matrix of the multiplication by
`D`, is the determinant of that matrix with the column `i` replaced by the denominator of the
table times `N`. -/
theorem repr_val_mul_det (hT : T.IsTableOf b) {x : Frac n} (hx : x.Valid b) (i : Fin n) :
    b.repr (x.val b) i * ((IntVec.mulMatrix T x.2).det : ℚ) =
      ((((IntVec.mulMatrix T x.2).updateCol i fun k =>
        NatDiff.val (IntVec.smul T.den x.1 k)).det : ℤ) : ℚ) := by
  set A := IntVec.mulMatrix T x.2 with hA
  set w : Fin n → ℤ := fun k => NatDiff.val (IntVec.smul T.den x.1 k) with hw
  set y : Fin n → ℚ := fun j => b.repr (x.val b) j with hy
  have hsys : (A.map (Int.cast : ℤ → ℚ)).mulVec y = (Int.cast : ℤ → ℚ) ∘ w := by
    funext k
    have hsum : ∑ j, y j • b j = x.val b := b.sum_repr (x.val b)
    have hval : (T.den : K) * (IntVec.val b x.2 * x.val b) =
        IntVec.val b (IntVec.smul T.den x.1) := by
      rw [IntVec.val_smul, val, mul_div_cancel₀ _ hx]
    rw [IntVec.mulMatrix_mulVec hT, hsum, hval, IntVec.repr_val]
    simp only [hw, Function.comp_apply, NatDiff.val]
    push_cast
    rfl
  have hcr : Matrix.cramer (A.map (Int.cast : ℤ → ℚ))
      ((A.map (Int.cast : ℤ → ℚ)).mulVec y) = (A.map (Int.cast : ℤ → ℚ)).det • y := by
    rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have h1 := congrFun hcr i
  rw [Matrix.cramer_apply, hsys, ← Matrix.map_updateCol, ← Int.cast_det, ← Int.cast_det,
    Pi.smul_apply, smul_eq_mul] at h1
  rw [mul_comm]
  exact h1.symm

end Frac

/-- The rows of the matrix of the multiplication by the value of `D`, each integer written with
two natural numbers. -/
def mulRows (T : MulTable n) (D : IntVec n) : List (List NatDiff) :=
  List.ofFn fun k => List.ofFn fun j => IntVec.mul T D (IntVec.single j (1, 0)) k

/-- The rows of the matrix of the multiplication by the denominator of a fraction with the
column `i` replaced by the denominator of the table times the numerator. -/
def cramerRows (T : MulTable n) (x : Frac n) (i : Fin n) : List (List NatDiff) :=
  List.ofFn fun k => List.ofFn fun j =>
    if j = i then IntVec.smul T.den x.1 k else IntVec.mul T x.2 (IntVec.single j (1, 0)) k

/-- The determinant computed on the rows of the matrix of the multiplication by `D`. -/
theorem intDet_mulRows (T : MulTable n) (D : IntVec n) :
    intDet (mulRows T D) = NatDiff.ofInt (IntVec.mulMatrix T D).det :=
  intDet_ofFn _

/-- The determinant computed on the rows with a column replaced. -/
theorem intDet_cramerRows (T : MulTable n) (x : Frac n) (i : Fin n) :
    intDet (cramerRows T x i) = NatDiff.ofInt (((IntVec.mulMatrix T x.2).updateCol i fun k =>
      NatDiff.val (IntVec.smul T.den x.1 k)).det) := by
  rw [cramerRows, intDet_ofFn]
  congr 2
  ext k j
  rw [Matrix.of_apply, Matrix.updateCol_apply]
  by_cases h : j = i
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    rfl

/-- The quotient `P / Q` of two integers, each written with two natural numbers, in lowest
terms: the absolute value and the sign of the numerator, then the denominator. -/
def quotPairs (P Q : NatDiff) : List (ℕ × Bool) :=
  [((P.1 * Q.1 + P.2 * Q.2 - (P.1 * Q.2 + P.2 * Q.1) +
        (P.1 * Q.2 + P.2 * Q.1 - (P.1 * Q.1 + P.2 * Q.2))) /
      Nat.gcd (P.1 * Q.1 + P.2 * Q.2 - (P.1 * Q.2 + P.2 * Q.1) +
        (P.1 * Q.2 + P.2 * Q.1 - (P.1 * Q.1 + P.2 * Q.2))) ((Q.1 - Q.2 + (Q.2 - Q.1)) ^ 2),
      decide (P.1 * Q.1 + P.2 * Q.2 < P.1 * Q.2 + P.2 * Q.1)),
    ((Q.1 - Q.2 + (Q.2 - Q.1)) ^ 2 /
      Nat.gcd (P.1 * Q.1 + P.2 * Q.2 - (P.1 * Q.2 + P.2 * Q.1) +
        (P.1 * Q.2 + P.2 * Q.1 - (P.1 * Q.1 + P.2 * Q.2))) ((Q.1 - Q.2 + (Q.2 - Q.1)) ^ 2),
      false)]

/-- The pairs of the quotient of two integers are the absolute value and the sign of the
numerator and the denominator of the rational number `P / Q`, for `Q ≠ 0`. -/
theorem quotPairs_eq (P Q : NatDiff) (hQ : Q.val ≠ 0) :
    quotPairs P Q =
      [(((P.val : ℚ) / Q.val).num, (((P.val : ℚ) / Q.val).den : ℤ))].flatMap fun p =>
        [(p.1.natAbs, decide (p.1 < 0)), (p.2.natAbs, decide (p.2 < 0))] := by
  have hd : (Q.1 - Q.2 + (Q.2 - Q.1)) ^ 2 ≠ 0 := by
    unfold NatDiff.val at hQ
    refine pow_ne_zero 2 ?_
    omega
  have hdq : (((Q.1 - Q.2 + (Q.2 - Q.1)) ^ 2 : ℕ) : ℚ) = (Q.val : ℚ) ^ 2 := by
    unfold NatDiff.val
    rcases le_total Q.1 Q.2 with h | h
    · rw [Nat.sub_eq_zero_of_le h, zero_add]
      push_cast [Nat.cast_sub h]
      ring
    · rw [Nat.sub_eq_zero_of_le h, add_zero]
      push_cast [Nat.cast_sub h]
      ring
  have hq : (P.val : ℚ) / Q.val =
      (((P.1 * Q.1 + P.2 * Q.2 : ℕ) : ℚ) - ((P.1 * Q.2 + P.2 * Q.1 : ℕ) : ℚ)) /
        ((Q.1 - Q.2 + (Q.2 - Q.1)) ^ 2 : ℕ) := by
    have hQ' : (Q.val : ℚ) ≠ 0 := Int.cast_ne_zero.2 hQ
    rw [hdq, div_eq_div_iff hQ' (pow_ne_zero 2 hQ')]
    unfold NatDiff.val
    push_cast
    ring
  rw [hq, List.flatMap_singleton, natAbs_num_sub_div _ _ hd, den_sub_div _ _ hd,
    Int.natAbs_natCast, decide_eq_false (not_lt.2 (Int.natCast_nonneg _)),
    decide_eq_decide.2 (num_sub_div_neg_iff _ _ hd)]
  rfl

variable {α : Type} [PCode α]

/-- The list of the values at the places of `Fin m` of functions computed in polynomial
time. -/
theorem PolyTime.list_ofFn {β : Type} [PCode β] {m : ℕ} {f : α → Fin m → β}
    (hf : ∀ i, PolyTime fun a => f a i) : PolyTime fun a => List.ofFn (f a) := by
  have key : ∀ L : List (Fin m), PolyTime fun a => L.map (f a) := by
    intro L
    induction L with
    | nil => exact polyTime_const []
    | cons i L ih => exact ((hf i).cons ih).congr fun a => rfl
  exact (key (List.finRange m)).congr fun a => List.ofFn_eq_map.symm

/-- The pairs of the quotient of two integers computed in polynomial time. -/
theorem PolyTime.quotPairs {P Q : α → NatDiff} (hP : PolyTime P) (hQ : PolyTime Q) :
    PolyTime fun a => quotPairs (P a) (Q a) := by
  unfold Complexity.quotPairs
  fun_prop

/-- **The coordinates of the value of a fraction.** The list of the absolute values and the
signs of the numerators and the denominators, in lowest terms, of the coordinates of the value
of a valid fraction computed in polynomial time is computed in polynomial time. -/
theorem PolyTime.map_coordinateList_fracVal (b : Module.Basis (Fin n) ℚ K) {c : α → Frac n}
    (hc : PolyTime c) (hv : ∀ a, (c a).Valid b) :
    PolyTime fun a =>
      (coordinateList b ((c a).val b)).map fun z : ℤ => (z.natAbs, decide (z < 0)) := by
  obtain ⟨T, hT⟩ := MulTable.exists_isTableOf b
  have hQ : PolyTime fun a => intDet (mulRows T (c a).2) := by
    refine polyTime_intDet.comp (PolyTime.list_ofFn fun k => PolyTime.list_ofFn fun j => ?_)
    exact PolyTime.apply (PolyTime.intVecMul T hc.snd (polyTime_const _)) k
  have hP : ∀ i, PolyTime fun a => intDet (cramerRows T (c a) i) := by
    intro i
    refine polyTime_intDet.comp (PolyTime.list_ofFn fun k => PolyTime.list_ofFn fun j => ?_)
    by_cases h : j = i
    · simp only [if_pos h]
      have h1 : PolyTime fun a => IntVec.smul T.den (c a).1 := by
        unfold IntVec.smul
        fun_prop
      exact PolyTime.apply h1 k
    · simp only [if_neg h]
      exact PolyTime.apply (PolyTime.intVecMul T hc.snd (polyTime_const _)) k
  have hlist : ∀ L : List (Fin n), PolyTime fun a => L.flatMap fun i =>
      Complexity.quotPairs (intDet (cramerRows T (c a) i)) (intDet (mulRows T (c a).2)) := by
    intro L
    induction L with
    | nil => exact polyTime_const []
    | cons i L ih =>
      exact ((PolyTime.quotPairs (hP i) hQ).append ih).congr fun a => by
        rw [List.flatMap_cons]
  refine (hlist (List.finRange n)).congr fun a => ?_
  unfold coordinateList
  rw [List.map_flatMap]
  refine List.flatMap_congr fun i _ => ?_
  have hne := IntVec.det_mulMatrix_ne_zero hT (hv a)
  have hrepr : b.repr ((c a).val b) i =
      (((NatDiff.ofInt (((IntVec.mulMatrix T (c a).2).updateCol i fun k =>
        NatDiff.val (IntVec.smul T.den (c a).1 k)).det)).val : ℤ) : ℚ) /
        (((NatDiff.ofInt (IntVec.mulMatrix T (c a).2).det).val : ℤ) : ℚ) := by
    rw [NatDiff.val_ofInt, NatDiff.val_ofInt, eq_div_iff (Int.cast_ne_zero.2 hne)]
    exact Frac.repr_val_mul_det hT (hv a) i
  rw [intDet_cramerRows, intDet_mulRows,
    quotPairs_eq _ _ (by rw [NatDiff.val_ofInt]; exact hne), ← hrepr]
  rfl

/-- **The word of the value of a function into a number field.** If a function into a field
`K` with a finite basis `b` over `ℚ` is computed in polynomial time, then the word that writes
its value by the numerators and the denominators of the coordinates in the basis `b` is
computed in polynomial time. -/
theorem FieldPolyTime.coordinateCode {b : Module.Basis (Fin n) ℚ K} {f : α → K}
    (hf : FieldPolyTime b f) : PolyTime fun a => coordinateCode b (f a) := by
  obtain ⟨c, hc, hc'⟩ := hf
  refine (polyTime_flatMap_binaryInt.comp
    (PolyTime.map_coordinateList_fracVal b hc fun a => (hc' a).1)).congr fun a => ?_
  rw [flatMap_map_natAbs_eq_intListCode, (hc' a).2]
  rfl

end Complexity
