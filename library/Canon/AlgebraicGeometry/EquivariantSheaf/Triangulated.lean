/-
The triangulated structure of the bounded derived category of equivariant coherent sheaves.
-/
import Canon.StatementNotions.KernelProduct

/-!
# The triangulated structure of `D(X)`

The bounded derived category `D(X)` of equivariant coherent sheaves is a triangulated subcategory of
the derived category of coherent sheaves.
-/

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {P : Type} [Preorder P] (X : GradedRingDiagram P) [IsSmoothVariety X]

instance : HasShift (BoundedDerived X) ℤ := inferInstanceAs (HasShift (bounded X).FullSubcategory ℤ)

instance : HasZeroObject (BoundedDerived X) :=
  inferInstanceAs (HasZeroObject (bounded X).FullSubcategory)

instance : HasZeroMorphisms (BoundedDerived X) :=
  inferInstanceAs (HasZeroMorphisms (bounded X).FullSubcategory)

instance : Preadditive (BoundedDerived X) := inferInstanceAs (Preadditive (bounded X).FullSubcategory)

instance (n : ℤ) : (shiftFunctor (BoundedDerived X) n).Additive :=
  inferInstanceAs (shiftFunctor (bounded X).FullSubcategory n).Additive

instance : Pretriangulated (BoundedDerived X) :=
  inferInstanceAs (Pretriangulated (bounded X).FullSubcategory)

end FurtherTheory.EquivariantSheaf

end
