/-
Tensor products of complexes over the functions on each open.
-/
import Canon.Lemmas.Algebra.Homology.MapBifunctorTransport
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.TensorCoproducts
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.OpenwiseTensor

/-!
# Tensor products of complexes over the functions on each open

The tensor product of two complexes of modules is the total complex of the tensor products of
their terms over the functions on each open.  It is the restriction to the diagonal, term by term,
of the external product of the complexes.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.tensorTotal`
* `AlgebraicGeometry.GradedRingDiagram.externalTotalDiagonalIso`
-/

open CategoryTheory CategoryTheory.Linear.RightModule ComplexShape

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] (X : GradedRingDiagram P)

instance : (openwiseTensor X).Additive := Functor.additive_of_iso (externalDiagonalIso X)

instance (M : X.Modules) : ((openwiseTensor X).obj M).Additive :=
  have : ((externalProduct X X ⋙ (Functor.whiskeringRight _ _ _).obj
      (tensorWith (Map.diagonal X).bimodule)).obj M).Additive :=
    inferInstanceAs ((externalProduct X X).obj M ⋙ tensorWith (Map.diagonal X).bimodule).Additive
  Functor.additive_of_iso ((externalDiagonalIso X).app M)

/-- **The tensor product of complexes**: the total complex of the tensor products of their terms
over the functions on each open. -/
def tensorTotal :
    CochainComplex X.Modules ℤ ⥤ CochainComplex X.Modules ℤ ⥤ CochainComplex X.Modules ℤ :=
  (openwiseTensor X).mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙
    (Functor.whiskeringRight _ _ _).obj
      (HomologicalComplex₂.totalFunctor X.Modules (up ℤ) (up ℤ) (up ℤ))

/-- **It is the restriction to the diagonal of the external product of complexes.** -/
def externalTotalDiagonalIso :
    externalTotal X X ⋙ (Functor.whiskeringRight _ _ _).obj
      ((tensorWith (Map.diagonal X).bimodule).mapHomologicalComplex (up ℤ)) ≅ tensorTotal X :=
  (Functor.mapBifunctorTotalTransportIso (G₁ := 𝟭 X.Modules) (G₂ := 𝟭 X.Modules)
    (F := externalProduct X X) (F' := openwiseTensor X)
    (H := tensorWith (Map.diagonal X).bimodule) (externalDiagonalIso X).symm).symm

end AlgebraicGeometry.GradedRingDiagram

end
