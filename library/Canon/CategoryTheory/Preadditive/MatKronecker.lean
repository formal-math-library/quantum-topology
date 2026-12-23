/-
The Kronecker tensor product on the additive completion of a monoidal preadditive category.
-/
import Canon.Lemmas.CategoryTheory.MatMonoidal.Monoidal

/-!
# The Kronecker tensor product on the additive completion

The additive completion of a preadditive category `C` is Mathlib's `Mat_ C`: its objects are the
finite families of objects of `C`, its morphisms are the matrices of morphisms, composed by
matrix multiplication. When `C` is monoidal with a tensor product that is additive in each
variable, the completion is monoidal as well (`Mat_.kroneckerMonoidalCategory`): families are
multiplied member by member, and matrices by the Kronecker product. The laws of a monoidal
category are those proved in `Canon.Lemmas.CategoryTheory.MatMonoidal.Monoidal` for the same
data.
-/

namespace CategoryTheory.Mat_

open MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

open Classical in
/-- The matrix of morphisms with at most one nonzero entry in each row: for a map `e` of the
index sets of two finite families `M` and `N` and morphisms `φ i : M.X i ⟶ N.X (e i)`, the row
`i` has the entry `φ i` in the column `e i` and zero in the other columns. -/
noncomputable def monomial {M N : Mat_ C} (e : M.ι → N.ι) (φ : ∀ i, M.X i ⟶ N.X (e i)) : M ⟶ N :=
  fun i j => if h : e i = j then φ i ≫ eqToHom (congrArg N.X h) else 0

/-- The entry of a monomial matrix in the column chosen by the index map. -/
theorem monomial_apply_self {M N : Mat_ C} (e : M.ι → N.ι) (φ : ∀ i, M.X i ⟶ N.X (e i))
    (i : M.ι) : monomial e φ i (e i) = φ i :=
  mono_apply_self e φ i

/-- The entries of a monomial matrix outside the columns chosen by the index map vanish. -/
theorem monomial_apply_of_ne {M N : Mat_ C} (e : M.ι → N.ι) (φ : ∀ i, M.X i ⟶ N.X (e i))
    {i : M.ι} {j : N.ι} (h : e i ≠ j) : monomial e φ i j = 0 :=
  mono_apply_of_ne e φ h

variable (C) [MonoidalCategory C] [MonoidalPreadditive C]

end CategoryTheory.Mat_
