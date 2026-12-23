import Canon.ClassicalLanglands.Picard.Prestack
import Canon.DerivedGeometry.SchemePoints

/-!
# The sources of the Abel–Jacobi map and of the tensor product

The Abel–Jacobi map of a scheme `X` goes from `X` to the Picard stack of `X`, and the tensor product
of line bundles from the square of the Picard stack.  Both are morphisms of prestacks in groupoids.

## Main definitions

* `ClassicalLanglands.schemePrestack X`: the points of `X`, as a prestack in sets.
* `ClassicalLanglands.picardSquare X`: the square of the Picard stack.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite DerivedGeometry

namespace ClassicalLanglands

variable {k : CommRingCat.{u}} (X : Over (Spec k))

/-- The scheme `X` as a prestack in groupoids on `k`-algebras: a point over `R` is a point
`Spec R ⟶ X`, and there are no morphisms over an identity but identities.

See more: standard textbooks -/
def schemePrestack : ClassicalPrestack k :=
  ClassicalPrestack.ofFunctor ((Scheme.schemePoints k).obj X)

/-- The square `Pic × Pic` of the Picard stack: a point over `R` is a pair of line bundles on
`X_R`.

See more: standard textbooks
Convention: the second bundle is given with an identification of its algebra with that of the first. -/
def picardSquare : ClassicalPrestack k :=
  (picardPrestack X).prod (picardPrestack X)

/-- The first bundle of a pair. -/
def picardSquareFst : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory :=
  ClassicalPrestack.fiberProductFst _ _

/-- The second bundle of a pair. -/
def picardSquareSnd : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory :=
  ClassicalPrestack.fiberProductSnd _ _

variable {X}

/-- The line bundle on `X_R` of a point of the Picard stack over `R`. -/
def bundleAt (b : (picardPrestack X).obj) :
    (X ⊗ (algSpec k).obj (op ((picardPrestack X).p.obj b))).left.Modules :=
  (b : Pseudofunctor.Grothendieck (picardPoints X)).fiber.of.obj

end ClassicalLanglands

end
