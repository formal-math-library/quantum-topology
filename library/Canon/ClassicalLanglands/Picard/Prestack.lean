import Canon.ClassicalLanglands.Picard.Stack
import Canon.DerivedGeometry.ClassicalStack.OfPseudofunctor
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# The Picard stack on algebras

The Picard stack of a scheme `X` over `Spec k`, restricted to affine test schemes, as a prestack
in groupoids on `k`-algebras.

## Main definitions

* `ClassicalLanglands.picardPrestack`: a point over `R` is a line bundle on `X_R`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite
open scoped CategoryTheory.Bicategory

namespace ClassicalLanglands

variable {k : CommRingCat.{u}} (X : Over (Spec k))

/-- The groupoids of line bundles on the `X_R` for `k`-algebras `R`, as a pseudofunctor. -/
def picardPoints : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1} :=
  (algSpec k).rightOp.toPseudofunctor.comp (picardStack X)

/-- The values are groupoids. -/
theorem isGroupoid_picardPoints (R : LocallyDiscrete (CommAlgCat.{u} k)) :
    IsGroupoid ((picardPoints X).obj R) :=
  inferInstanceAs (IsGroupoid (Core _))

/-- The Picard stack `Pic` of `X` as a prestack in groupoids on `k`-algebras: a point over `R` is
a line bundle on `X_R`, and a morphism over `R ⟶ S` is an isomorphism from the inverse image on
`X_S` of the first line bundle to the second.

See more: glc-i-construction-functor p.13
Convention: line bundles are invertible modules, for any scheme `X` over `k`; the multiplicative group as `G`, with torsors written as line bundles. -/
def picardPrestack : DerivedGeometry.ClassicalPrestack k :=
  DerivedGeometry.ClassicalPrestack.ofPseudofunctor (picardPoints X) (isGroupoid_picardPoints X)

end ClassicalLanglands

end
