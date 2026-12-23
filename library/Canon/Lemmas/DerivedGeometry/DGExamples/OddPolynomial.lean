import Canon.AlgebraicTopology.Quasicategory.DGAlgebra
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.Grading

/-!
# A polynomial algebra on a variable of odd degree

The polynomials in one variable of degree one over the field with two elements, with zero
differential: a commutative dg algebra in which an element of odd degree has a nonzero square.
-/

namespace DerivedGeometry.DGExamples

/-- The polynomials over `𝔽₂` in a variable of degree one, with zero differential. -/
noncomputable def oddPolynomial : CommDGAlgCat.{0} (ZMod 2) where
  obj :=
    { carrier := AddMonoidAlgebra (ZMod 2) ℕ
      deg := AddMonoidAlgebra.gradeBy (ZMod 2) (Nat.castAddMonoidHom ℤ)
      d := 0
      d_mem := fun _ => zero_mem _
      d_d := fun _ => rfl
      d_mul := fun _ _ => by simp }
  property {m n x y} _ _ := by
    have h : ∀ a b : AddMonoidAlgebra (ZMod 2) ℕ, a * b = ((m * n).negOnePow : ℤ) • (b * a) := by
      intro a b
      rcases Int.units_eq_one_or ((m * n).negOnePow) with h | h
      · rw [h, Units.val_one, one_zsmul, mul_comm]
      · rw [h, Units.val_neg, Units.val_one, neg_one_zsmul, mul_comm, ZModModule.neg_eq_self]
    exact h x y

/-- The variable. -/
noncomputable def oddVariable : oddPolynomial.obj.carrier :=
  (AddMonoidAlgebra.single 1 1 : AddMonoidAlgebra (ZMod 2) ℕ)

theorem oddVariable_mem : oddVariable ∈ oddPolynomial.obj.deg 1 :=
  AddMonoidAlgebra.single_mem_gradeBy _ 1 1

end DerivedGeometry.DGExamples
