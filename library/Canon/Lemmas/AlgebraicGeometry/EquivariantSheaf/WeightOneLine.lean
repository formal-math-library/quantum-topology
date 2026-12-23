/-
The affine line with the coordinate of weight one, as a diagram of graded rings.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.GradedRingDiagram.Modules
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The affine line with the coordinate of weight one

The diagram of the line with one open and its weight spaces.

## Main definitions

* `AlgebraicGeometry.GradedRingDiagram.weightOneLine`, `lineAt`, `coordHom`
-/

open CategoryTheory Limits LaurentPolynomial LaurentCoaction CategoryTheory.Linear

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

/-- The coaction for which the variable has weight one. -/
def weightOneCoaction : Polynomial ℂ →ₐ[ℂ] (Polynomial ℂ)[T;T⁻¹] :=
  Polynomial.aeval (LaurentPolynomial.C Polynomial.X * T 1)

theorem weightOneCoaction_monomial (n : ℕ) (c : ℂ) :
    weightOneCoaction (Polynomial.monomial n c) =
      LaurentPolynomial.C (Polynomial.monomial n c) * T n := by
  rw [weightOneCoaction, Polynomial.aeval_monomial, mul_pow, T_pow, mul_one, ← map_pow,
    LaurentPolynomial.algebraMap_apply, ← mul_assoc, ← map_mul, Polynomial.algebraMap_eq,
    Polynomial.C_mul_X_pow_eq_monomial]

theorem isCoaction_weightOneCoaction : IsCoaction weightOneCoaction := by
  refine ⟨fun r => ?_, fun r e => ?_⟩
  · induction r using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | monomial n c => rw [weightOneCoaction_monomial, eval₂_C_mul_T]; simp
  · induction r using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, hp, hq, map_add,
        add_mul]
    | monomial n c =>
      rw [weightOneCoaction_monomial, coeff_C_mul_T]
      split_ifs with h
      · rw [weightOneCoaction_monomial, h]
      · simp

/-- The affine line with the coordinate of weight one. -/
abbrev weightOneLine : GradedRingDiagram PUnit where
  ring _ := Polynomial ℂ
  res _ := AlgHom.id ℂ (Polynomial ℂ)
  res_self _ _ := rfl
  res_trans _ _ _ := rfl
  coaction _ := weightOneCoaction
  isCoaction _ := isCoaction_weightOneCoaction
  res_equivariant _ f := LaurentPolynomial.ext fun e => by
    rw [coeff_eval₂_C_comp]
    rfl

theorem weightOne_coeff (f : Polynomial ℂ) (e : ℤ) :
    (weightOneCoaction f).coeff e =
      if 0 ≤ e then Polynomial.monomial e.toNat (f.coeff e.toNat) else 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
    split_ifs <;> simp
  | monomial n c =>
    rw [weightOneCoaction_monomial, coeff_C_mul_T]
    by_cases h : e = (n : ℤ)
    · subst h; simp
    · rw [if_neg h, Polynomial.coeff_monomial]
      split_ifs with h0 h1
      · omega
      · simp
      · rfl

/-- The weight spaces of the line. -/
theorem mem_piece_weightOneLine {e : ℤ} {f : Polynomial ℂ} :
    f ∈ LaurentCoaction.piece weightOneCoaction e ↔
      f = if 0 ≤ e then Polynomial.monomial e.toNat (f.coeff e.toNat) else 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg (fun p => p.coeff e) ((mem_piece _).1 h)
    simp only [coeff_C_mul_T, if_true] at h1
    exact h1.symm.trans (weightOne_coeff f e)
  · refine (mem_piece _).2 ?_
    by_cases he : 0 ≤ e
    · rw [if_pos he] at h
      show weightOneCoaction f = _
      rw [h, weightOneCoaction_monomial, Int.toNat_of_nonneg he]
    · rw [if_neg he] at h
      subst h
      simp

theorem X_mem_piece_weightOneLine :
    (Polynomial.X : Polynomial ℂ) ∈ LaurentCoaction.piece weightOneCoaction 1 :=
  mem_piece_weightOneLine.2 (by simp [Polynomial.monomial_one_one_eq_X])

/-- The open with a weight. -/
abbrev lineAt (a : ℤ) : weightOneLine.Site := ⟨PUnit.unit, a⟩

/-- The coordinate as a morphism of weights. -/
def coordHom (a : ℤ) : lineAt a ⟶ lineAt (a + 1) :=
  ⟨(Polynomial.X : Polynomial ℂ),
    by rw [show a + 1 - a = (1 : ℤ) by ring]; exact X_mem_piece_weightOneLine,
    fun h => absurd le_rfl h⟩

theorem coordHom_comp_val {a : ℤ} {B : weightOneLine.Site} (f : lineAt (a + 1) ⟶ B) :
    (coordHom a ≫ f).1 = (Polynomial.X * f.1 : Polynomial ℂ) :=
  Site.compVal_eq (coordHom a).2.2 f.1 le_rfl

end AlgebraicGeometry.GradedRingDiagram
