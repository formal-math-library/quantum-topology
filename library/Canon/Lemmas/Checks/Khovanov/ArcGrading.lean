/-
The graded rank of Khovanov's arc algebra.
-/
import Canon.Khovanov.ArcAlgebra.Algebra
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The graded rank of the arc algebra

Khovanov's ring `Hⁿ` is the sum of the graded groups `F(W(b) a){n}`, where `F` of `k` circles is the
tensor power `A^{⊗ k}` of a group with one generator in degree `1` and one in degree `-1`. So the
rank of its part of degree `d` is the coefficient of `q ^ d` in the sum of `q ^ n (q + q⁻¹) ^ k`
over the pairs `a`, `b`.

## Main results

* `Checks.ArcGrading.finrank_grading`: the ranks of the graded pieces of the arc algebra.
-/

open KhovanovArc TangleB LaurentPolynomial

namespace Checks.ArcGrading

/-- The degrees of the labellings of a finite set of circles, in which `1` counts `-1` and `X`
counts `1`, have the generating function `(q + q⁻¹) ^ k`. -/
theorem sum_T_labelling (K : Type*) [Fintype K] [DecidableEq K] :
    ∑ ℓ : K → Bool, (T (((Finset.univ.filter fun C => ℓ C = true).card : ℤ) -
      (Finset.univ.filter fun C => ℓ C = false).card) : ℤ[T;T⁻¹]) =
      (T 1 + T (-1)) ^ Fintype.card K := by
  have h := Finset.prod_univ_sum (fun _ : K => (Finset.univ : Finset Bool))
    fun _ b => if b then (T 1 : ℤ[T;T⁻¹]) else T (-1)
  simp only [Fintype.sum_bool, if_true, Finset.prod_const, Finset.card_univ,
    Fintype.piFinset_univ, Bool.false_eq_true, if_false] at h
  rw [h]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, T_pow, T_pow, ← T_add]
  congr 1
  simp [sub_eq_add_neg]

/-- The rank of a graded piece is the number of basis vectors of its degree. -/
theorem finrank_grading_eq_card (n : ℕ) (d : ℤ) :
    Module.finrank ℤ (ArcAlgebra.grading n d) =
      Fintype.card {v : Generator (vertical n) (verticalState n) // v.degree = d} := by
  let e : ArcAlgebra.grading n d ≃+
      ({v : Generator (vertical n) (verticalState n) // v.degree = d} → ℤ) :=
    { toFun := fun x v => x.1 v.1
      invFun := fun y => ⟨fun v => if h : v.degree = d then y ⟨v, h⟩ else 0, fun v hv => by
        by_contra h
        exact hv (dif_neg h)⟩
      left_inv := fun x => Subtype.ext (funext fun v => by
        by_cases h : v.degree = d
        · exact dif_pos h
        · exact (dif_neg h).trans (by_contra fun h0 => h (x.2 v fun h1 => h0 h1.symm)))
      right_inv := fun y => funext fun v => dif_pos v.2
      map_add' := fun _ _ => rfl }
  rw [e.toIntLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card]

/-- **The graded rank of `Hⁿ`**: the part of degree `d` has the rank of the part of degree `d` of
the sum of the groups `A^{⊗ k}{n}`, one for each pair of matchings that closes to `k` circles. -/
theorem finrank_grading (n : ℕ) (d : ℤ) :
    (Module.finrank ℤ (ArcAlgebra.grading n d) : ℤ) =
      (∑ p : Matching n × Matching n, (T n * (T 1 + T (-1)) ^
        Fintype.card (Circle (vertical n) (verticalState n) p.1 p.2) : ℤ[T;T⁻¹])).coeff d := by
  have h : ∑ v : Generator (vertical n) (verticalState n), (T v.degree : ℤ[T;T⁻¹]) =
      ∑ p : Matching n × Matching n, T n * (T 1 + T (-1)) ^
        Fintype.card (Circle (vertical n) (verticalState n) p.1 p.2) := by
    refine (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun p _ => ?_)
    rw [← sum_T_labelling, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← T_add, add_comm]
    rfl
  rw [← h, finrank_grading_eq_card, Fintype.card_subtype]
  simp

end Checks.ArcGrading
