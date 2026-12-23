import Canon.Export.Higher.FibreMappingSpace
import Canon.HigherCat.WeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Levelwise equivalences and mapping spaces
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HomotopicalAlgebra SSet.modelCategoryQuillen

namespace Export

/-- A levelwise weak homotopy equivalence between simplicial spaces with Kan levels and fibrant
source-target maps induces weak homotopy equivalences of mapping spaces.

Catalogue: qt-thm-w-export-islevelwiseweakequivalence-maphom -/
theorem isLevelwiseWeakEquivalence_mapHom {X Y : SimplicialObject SSet.{u}}
    (hX : ∀ k, SSet.KanComplex (X _⦋k⦌)) (hY : ∀ k, SSet.KanComplex (Y _⦋k⦌))
    (hXf : Fibration (lift (X.δ (1 : Fin 2)) (X.δ 0)))
    (hYf : Fibration (lift (Y.δ (1 : Fin 2)) (Y.δ 0))) (F : X ⟶ Y)
    (hF : ∀ k, HigherCat.IsWeakEquivalence (F.app (op ⦋k⦌))) (x y : (X _⦋0⦌) _⦋0⦌) :
    HigherCat.IsWeakEquivalence (fibreMappingSpace.map F x y) :=
  sorry

end Export
