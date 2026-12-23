import Canon.ClassicalLanglands.DModule.DirectImage
import Canon.ClassicalLanglands.DModule.Duality

/-!
# Direct image with proper supports

For a map `f : X ⟶ Y` of smooth schemes the functor `f_!` on complexes of D-modules is the
conjugate of the direct image by duality, `f_! = D_Y f_* D_X`.
-/

universe w w' u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- The direct image with proper supports `f_! = D_Y ∘ f_* ∘ D_X` along a map `f : X ⟶ Y` of
smooth schemes, a covariant functor of derived categories.

Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Mustaţă, D-modules and singularities, Section 6.7

Convention: the functor is defined on all complexes; it has the usual meaning on complexes with holonomic cohomology. -/
def exceptionalDirectImage (f : X ⟶ Y) :
    DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) ⥤
      DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
  (duality X).rightOp ⋙ (directImage f).op ⋙ duality Y

end ClassicalLanglands
