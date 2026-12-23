import Canon.ClassicalLanglands.DModule.Holonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.HomologyIn
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

/-!
# Bounded complexes with holonomic cohomology

The category `Hol(X)` is the full subcategory of the derived category of left `D_X`-modules on the
bounded objects all of whose cohomology modules are holonomic.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [CommRing k]

/-- The bounded objects of the derived category of left `D_X`-modules with holonomic cohomology.
The category `Hol(X)` is the full subcategory on them.
Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Mustaţă, D-modules and singularities (lecture notes, Math 732, Winter 2023), Remark 6.34;
Chen, Geometric Representation Theory I, Lecture 11, Fact 10.4; Miličić, Lectures on Algebraic
Theory of D-Modules -/
def holonomicComplexes (X : Over (Spec (CommRingCat.of k)))
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] :
    ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) :=
  DerivedCategory.boundedHomologyIn IsHolonomicDModule

end ClassicalLanglands
