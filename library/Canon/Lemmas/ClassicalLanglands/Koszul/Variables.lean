import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Basic

/-!
# Polynomial objects

The polynomial object `M[x₀, …, x_{n-1}]` is the coproduct of copies of `M` over the exponents
`Fin n → ℕ`. The variables act on it by shifting the exponent and commute.
-/

noncomputable section

open CategoryTheory Limits

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] (M : C) (n : ℕ) [HasCoproductsOfShape (Fin n → ℕ) C]

/-- The polynomial object `M[x₀, …, x_{n-1}]`. -/
abbrev polyObj : C := ∐ fun _ : Fin n → ℕ => M

/-- Multiplication by the variable `x_i` on a polynomial object. -/
def polyVar (i : Fin n) : polyObj M n ⟶ polyObj M n :=
  Sigma.desc fun a => Sigma.ι (fun _ : Fin n → ℕ => M) (a + Pi.single i 1)

/-- The variable `x_i` takes the summand of exponent `a` to that of exponent `a + e_i`. -/
@[reassoc (attr := simp)]
theorem ι_polyVar (i : Fin n) (a : Fin n → ℕ) :
    Sigma.ι (fun _ : Fin n → ℕ => M) a ≫ polyVar M n i =
      Sigma.ι (fun _ : Fin n → ℕ => M) (a + Pi.single i 1) :=
  Sigma.ι_desc _ _

/-- The variables commute. -/
theorem polyVar_comm (i j : Fin n) :
    polyVar M n i ≫ polyVar M n j = polyVar M n j ≫ polyVar M n i :=
  Sigma.hom_ext _ _ fun a => by simp [add_right_comm]

end CategoryTheory

end
