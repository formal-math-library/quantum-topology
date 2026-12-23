/-
The tensor product of graded finite sets and matrices of degree zero.
-/
import Canon.Lemmas.CategoryTheory.GradedMat.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The tensor product of graded finite sets

The category `GradedMat` of graded finite sets and rational matrices of degree zero is monoidal:
the tensor product of `X` and `Y` is the set of pairs `(x, y)` with the degree
`deg x + deg y`, the tensor product of two morphisms is the Kronecker product of their matrices,
and the unit is a one-point set of degree zero.  This is the tensor product of finite-dimensional
graded vector spaces, written on homogeneous bases.

## Main definitions and results

* `CategoryTheory.GradedMat.tensor`, `CategoryTheory.GradedMat.unit`: the tensor product of two
  objects and the unit object.
* the instance `MonoidalCategory GradedMat`.
* `CategoryTheory.GradedMat.whiskerLeft_add`, `CategoryTheory.GradedMat.add_whiskerRight`: the
  tensor product is additive in each variable.
-/

namespace CategoryTheory

open MonoidalCategory
open scoped Kronecker

namespace GradedMat

/-- The tensor product of two graded finite sets: the set of pairs, a pair having the sum of
the degrees of its entries. -/
abbrev tensor (X Y : GradedMat) : GradedMat where
  carrier := X.carrier × Y.carrier
  deg p := X.deg p.1 + Y.deg p.2

/-- The unit graded finite set: one point, of degree zero. -/
abbrev unit : GradedMat where
  carrier := PUnit.{1}
  deg _ := 0

/-- The Kronecker product of two matrices of degree zero has degree zero. -/
theorem kronecker_mem_homSub {X X' Y Y' : GradedMat} {M : Matrix X.carrier X'.carrier ℚ}
    {N : Matrix Y.carrier Y'.carrier ℚ} (hM : M ∈ homSub X X') (hN : N ∈ homSub Y Y') :
    M ⊗ₖ N ∈ homSub (tensor X Y) (tensor X' Y') := fun p q h => by
  rw [Matrix.kronecker_apply]
  by_cases h₁ : X.deg p.1 = X'.deg q.1
  · rw [hN p.2 q.2 fun h₂ => h (congrArg₂ (· + ·) h₁ h₂), mul_zero]
  · rw [hM p.1 q.1 h₁, zero_mul]

/-- The tensor product of two morphisms: the Kronecker product of their matrices. -/
def tensorMap {X X' Y Y' : GradedMat} (f : X ⟶ X') (g : Y ⟶ Y') : tensor X Y ⟶ tensor X' Y' :=
  ofMat (mat f ⊗ₖ mat g)
    (kronecker_mem_homSub (Subtype.property (p := fun M => M ∈ homSub X X') f)
      (Subtype.property (p := fun M => M ∈ homSub Y Y') g))

/-- The tensor product of the category of graded finite sets: the tensor product of two objects is
`GradedMat.tensor`, the unit is `GradedMat.unit`, the tensor product of two morphisms is the
Kronecker product of their matrices, and the associator and the unitors are given by the
reassociation of pairs and the removal of the point of the unit. -/
instance : MonoidalCategoryStruct GradedMat where
  tensorObj := tensor
  whiskerLeft X _ _ f := tensorMap (𝟙 X) f
  whiskerRight f Y := tensorMap f (𝟙 Y)
  tensorHom := tensorMap
  tensorUnit := unit
  associator X Y Z :=
    ofEquiv (X := tensor (tensor X Y) Z) (Y := tensor X (tensor Y Z))
      (Equiv.prodAssoc X.carrier Y.carrier Z.carrier) fun _ => (add_assoc _ _ _).symm
  leftUnitor X :=
    ofEquiv (X := tensor unit X) (Y := X) (Equiv.punitProd X.carrier) fun _ => (zero_add _).symm
  rightUnitor X :=
    ofEquiv (X := tensor X unit) (Y := X) (Equiv.prodPUnit X.carrier) fun _ => (add_zero _).symm

/-- The matrix of the tensor product of two morphisms is the Kronecker product of their matrices. -/
@[simp]
theorem mat_tensorHom {X X' Y Y' : GradedMat} (f : X ⟶ X') (g : Y ⟶ Y') :
    mat (f ⊗ₘ g) = mat f ⊗ₖ mat g :=
  rfl

/-- The matrix of `X ◁ g` is the Kronecker product of the identity matrix on `X` and the matrix of
`g`. -/
@[simp]
theorem mat_whiskerLeft (X : GradedMat) {Y Y' : GradedMat} (g : Y ⟶ Y') :
    mat (X ◁ g) = (1 : Matrix X.carrier X.carrier ℚ) ⊗ₖ mat g :=
  rfl

/-- The matrix of `f ▷ Y` is the Kronecker product of the matrix of `f` and the identity matrix on
`Y`. -/
@[simp]
theorem mat_whiskerRight {X X' : GradedMat} (f : X ⟶ X') (Y : GradedMat) :
    mat (f ▷ Y) = mat f ⊗ₖ (1 : Matrix Y.carrier Y.carrier ℚ) :=
  rfl

/-- The matrix of the associator is the matrix of the reassociation `((x, y), z) ↦ (x, (y, z))` of
the bases. -/
@[simp]
theorem mat_associator_hom (X Y Z : GradedMat) :
    mat (α_ X Y Z).hom = permMat (Equiv.prodAssoc X.carrier Y.carrier Z.carrier) :=
  rfl

/-- The matrix of the left unitor is the matrix of the bijection of the bases that removes the point
of the unit from a pair. -/
@[simp]
theorem mat_leftUnitor_hom (X : GradedMat) :
    mat (λ_ X).hom = permMat (Equiv.punitProd X.carrier) :=
  rfl

/-- The matrix of the right unitor is the matrix of the bijection of the bases that removes the
point of the unit from a pair. -/
@[simp]
theorem mat_rightUnitor_hom (X : GradedMat) :
    mat (ρ_ X).hom = permMat (Equiv.prodPUnit X.carrier) :=
  rfl

/-- The Kronecker product of the matrices of two maps of the bases is the matrix of their
product map. -/
theorem permMat_kronecker_permMat {α β α' β' : Type} [DecidableEq β] [DecidableEq β']
    (e : α → β) (e' : α' → β') : permMat e ⊗ₖ permMat e' = permMat (Prod.map e e') := by
  ext ⟨x, x'⟩ ⟨y, y'⟩
  simp only [Matrix.kronecker_apply, permMat_apply, Prod.map_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- The category of graded finite sets is monoidal, with the tensor product of graded finite sets
and the Kronecker product of matrices. -/
instance : MonoidalCategory GradedMat :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y => hom_ext (by
      change (1 : Matrix X.carrier X.carrier ℚ) ⊗ₖ (1 : Matrix Y.carrier Y.carrier ℚ) = 1
      exact Matrix.one_kronecker_one))
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ =>
      hom_ext (Matrix.mul_kronecker_mul (mat f₁) (mat g₁) (mat f₂) (mat g₂)).symm)
    (associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ => hom_ext (by
      change (mat f₁ ⊗ₖ mat f₂ ⊗ₖ mat f₃) * permMat (Equiv.prodAssoc _ _ _) =
        permMat (Equiv.prodAssoc _ _ _) * (mat f₁ ⊗ₖ (mat f₂ ⊗ₖ mat f₃))
      rw [mul_permMat, permMat_mul]
      ext ⟨⟨x₁, x₂⟩, x₃⟩ ⟨y₁, y₂, y₃⟩
      simp [mul_assoc]))
    (leftUnitor_naturality := fun {X Y} f => hom_ext (by
      change ((1 : Matrix PUnit.{1} PUnit.{1} ℚ) ⊗ₖ mat f) * permMat (Equiv.punitProd _) =
        permMat (Equiv.punitProd _) * mat f
      rw [mul_permMat, permMat_mul]
      ext ⟨u, x⟩ y
      simp))
    (rightUnitor_naturality := fun {X Y} f => hom_ext (by
      change (mat f ⊗ₖ (1 : Matrix PUnit.{1} PUnit.{1} ℚ)) * permMat (Equiv.prodPUnit _) =
        permMat (Equiv.prodPUnit _) * mat f
      rw [mul_permMat, permMat_mul]
      ext ⟨x, u⟩ y
      simp))
    (pentagon := fun W X Y Z => hom_ext (by
      change (permMat (Equiv.prodAssoc W.carrier X.carrier Y.carrier) ⊗ₖ
          (1 : Matrix Z.carrier Z.carrier ℚ)) *
          (permMat (Equiv.prodAssoc W.carrier (X.carrier × Y.carrier) Z.carrier) *
            ((1 : Matrix W.carrier W.carrier ℚ) ⊗ₖ
              permMat (Equiv.prodAssoc X.carrier Y.carrier Z.carrier))) =
        permMat (Equiv.prodAssoc (W.carrier × X.carrier) Y.carrier Z.carrier) *
          permMat (Equiv.prodAssoc W.carrier X.carrier (Y.carrier × Z.carrier))
      rw [← permMat_id, ← permMat_id, permMat_kronecker_permMat, permMat_kronecker_permMat,
        permMat_mul_permMat, permMat_mul_permMat, permMat_mul_permMat]
      rfl))
    (triangle := fun X Y => hom_ext (by
      change permMat (Equiv.prodAssoc X.carrier PUnit.{1} Y.carrier) *
          ((1 : Matrix X.carrier X.carrier ℚ) ⊗ₖ permMat (Equiv.punitProd Y.carrier)) =
        permMat (Equiv.prodPUnit X.carrier) ⊗ₖ (1 : Matrix Y.carrier Y.carrier ℚ)
      rw [← permMat_id, ← permMat_id, permMat_kronecker_permMat, permMat_kronecker_permMat,
        permMat_mul_permMat]
      rfl))

/-- The tensor product of morphisms is additive in the second variable. -/
theorem whiskerLeft_add (X : GradedMat) {Y Y' : GradedMat} (g g' : Y ⟶ Y') :
    X ◁ (g + g') = X ◁ g + X ◁ g' :=
  hom_ext (Matrix.kronecker_add _ _ _)

/-- The tensor product of morphisms is additive in the first variable. -/
theorem add_whiskerRight {X X' : GradedMat} (f f' : X ⟶ X') (Y : GradedMat) :
    (f + f') ▷ Y = f ▷ Y + f' ▷ Y :=
  hom_ext (Matrix.add_kronecker _ _ _)

end GradedMat

end CategoryTheory
