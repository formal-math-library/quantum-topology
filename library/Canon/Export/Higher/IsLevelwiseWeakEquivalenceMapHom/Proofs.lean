import Canon.Export.Higher.IsLevelwiseWeakEquivalenceMapHom.Statements
import Canon.Lemmas.Export.Higher.PullbackMapInvariance
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.SegalSpaceInvariance

/-!
# Levelwise equivalences and mapping spaces: proof
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat

namespace Export

/-- A levelwise weak equivalence induces weak equivalences of strict fibres of source and target.

Route: the argument of `Canon.MultiSimplicialSpace.isLevelwiseWeakEquivalence_mapHom`
for simplicial spaces: the product of the maps of objects is a weak
equivalence (`HigherCat.isWeakEquivalence_tensorHom_of_kanComplex`), and pullbacks of Kan
fibrations are invariant (`Export.isWeakEquivalence_pullback_map`). -/
theorem isLevelwiseWeakEquivalence_mapHom_proved {X Y : SimplicialObject SSet.{u}}
    (hX : ∀ k, SSet.KanComplex (X _⦋k⦌)) (hY : ∀ k, SSet.KanComplex (Y _⦋k⦌))
    (hXf : Fibration (lift (X.δ (1 : Fin 2)) (X.δ 0)))
    (hYf : Fibration (lift (Y.δ (1 : Fin 2)) (Y.δ 0))) (F : X ⟶ Y)
    (hF : ∀ k, HigherCat.IsWeakEquivalence (F.app (op ⦋k⦌))) (x y : (X _⦋0⦌) _⦋0⦌) :
    HigherCat.IsWeakEquivalence (fibreMappingSpace.map F x y) := by
  have := hX 0
  have := hX 1
  have := hY 0
  have := hY 1
  have : SSet.KanComplex (X _⦋0⦌ ⊗ X _⦋0⦌) := kanComplex_tensor (X _⦋0⦌) (X _⦋0⦌)
  have : SSet.KanComplex (Y _⦋0⦌ ⊗ Y _⦋0⦌) := kanComplex_tensor (Y _⦋0⦌) (Y _⦋0⦌)
  have := kanComplex_stdSimplex_zero.{u}
  unfold fibreMappingSpace.map
  exact Export.isWeakEquivalence_pullback_map (hF 1) (isWeakEquivalence_id _)
    (isWeakEquivalence_tensorHom_of_kanComplex (hF 0) (hF 0)) _ _

end Export
