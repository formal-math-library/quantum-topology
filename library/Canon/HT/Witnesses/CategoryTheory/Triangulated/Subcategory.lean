import Canon.CategoryTheory.Triangulated.Subcategory
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomotopyCategory.KProjective

universe w

open CategoryTheory Limits

namespace HT.Witnesses.CategoryTheory.Triangulated.Subcategory

/-- The homotopy category `K(ℤ)` of unbounded cochain complexes of abelian groups. -/
abbrev KZ : Type 1 := HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)

/-- The acyclic complexes in `K(ℤ)`. -/
abbrev acyclic : ObjectProperty KZ := HomotopyCategory.subcategoryAcyclic (ModuleCat.{0} ℤ)

/-- The K-projective complexes in `K(ℤ)`: the left orthogonal of the acyclic complexes. -/
abbrev kProjective : ObjectProperty KZ := acyclic.leftOrthogonal

/-- The acyclic complexes form a triangulated subcategory of the homotopy category `K(ℤ)`. -/
theorem acyclic_isStrictlyTriangulated : acyclic.IsStrictlyTriangulated where

/-- The acyclic complexes form a thick subcategory of the homotopy category `K(ℤ)`: a retract
of an acyclic complex is acyclic, since each homology functor preserves retracts. -/
theorem acyclic_isThick : acyclic.IsThick :=
  { acyclic_isStrictlyTriangulated with
    of_retract := fun {X Y} r hY => by
      refine (HomotopyCategory.mem_subcategoryAcyclic_iff X).2 fun n => ?_
      exact IsZero.of_mono ((HomotopyCategory.homologyFunctor _ _ n).map r.i)
        ((HomotopyCategory.mem_subcategoryAcyclic_iff Y).1 hY n) }

/-- The K-projective complexes form a localizing subcategory of the homotopy category `K(ℤ)`:
a map out of a coproduct vanishes when it vanishes on every summand. -/
theorem kProjective_isLocalizing : kProjective.IsLocalizing.{w} where
  isClosedUnderCoproducts _ := ⟨fun _ ⟨h⟩ _ f hY =>
    h.isColimit.hom_ext fun j => by simpa using h.prop_diag_obj j _ hY⟩

end HT.Witnesses.CategoryTheory.Triangulated.Subcategory
