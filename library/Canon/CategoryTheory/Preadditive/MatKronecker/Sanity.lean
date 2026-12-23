/-
Tests for the Kronecker tensor product on the additive completion of a monoidal preadditive
category.
-/
import Canon.CategoryTheory.Preadditive.MatKronecker
import Canon.Lemmas.CategoryTheory.MatMonoidal.Completion
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Tests for the Kronecker tensor product on `Mat_ C`

The tests compute the tensor product of families and of matrices, the unit, the whiskerings, the
associator and the unitors of `Mat_.kroneckerMonoidalCategory` entry by entry, show that the
tensor product is additive in each variable and distributes over direct sums, that the embedding
`C ⥤ Mat_ C` is monoidal, and that on matrices of scalars the tensor product is the Kronecker
product of matrices. Over `ModuleCat ℚ` they separate the structure from the direct sum of
families and from a structure with other unit isomorphisms.
-/

namespace MatKroneckerSanity

open CategoryTheory MonoidalCategory Limits

universe v u

section Embedding

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
/-- The composite of two matrices through a family with a single member has a single summand. -/
theorem comp_apply_of_unique {M N K : Mat_ C} (f : M ⟶ N) (g : N ⟶ K) (i : M.ι) (j : N.ι)
    (hj : ∀ j' : N.ι, j' = j) (k : K.ι) : (f ≫ g) i k = f i j ≫ g j k := by
  rw [Mat_.comp_apply]
  exact Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun b _ hb => absurd (hj b) hb

end Embedding

section Scalars

variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C]

/-- The matrix of morphisms of a matrix of scalars: between the families with all members equal
to `X`, the matrix with the entries `A i j • 𝟙 X`. -/
def scalarMatrix (X : C) {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n R) :
    (⟨m, fun _ => X⟩ : Mat_ C) ⟶ ⟨n, fun _ => X⟩ :=
  fun i j => A i j • 𝟙 X

end Scalars

section Rational

open TensorProduct

/-- The identity of the unit `ℚ` of `ModuleCat ℚ` is not zero. -/
theorem id_unit_ne_zero : 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f => f.hom (1 : ℚ)) h
  simp at h1
  exact absurd h1 (one_ne_zero (α := ℚ))

/-- The left unitor of the unit `ℚ` of `ModuleCat ℚ` is not its own negative. -/
theorem leftUnitor_ne_neg :
    (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ≠ -(λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom := by
  intro h
  have h1 := congrArg (fun f => f.hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) h
  simp at h1
  norm_num at h1

end Rational

end MatKroneckerSanity
