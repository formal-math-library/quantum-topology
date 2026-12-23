import Canon.CobordismGeneral.Values.Proofs.Exchange.Cuts
import Canon.CobordismGeneral.Values.Proofs.Exchange.Dictionary.Slice
import Canon.CobordismGeneral.Values.Proofs.Hom.FibreAdjointable

/-!
# The morphisms of the fibres over edges of a target with adjoints have adjoints

The level over an edge of the last three directions is the last two directions, where every
morphism is adjointable when the target has adjoints.  So every 1-morphism between words in the
fibres over edges has a right adjoint, in particular the counit that the exchange needs.

## Main results

* `CobordismGeneral.Exchange.exists_rightAdjoint_edgeFibre`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Exchange

variable {j : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)}
  (hC : IsSymmetricMonoidalComplete C) (hA : HasAdjoints (C.obj (1 : ℕ)))
  {hW : IsTripleSegal (diagramTriple (lastThree j ⋙ Local.model C))}

include hC hA in
/-- Over an edge every morphism is adjointable. -/
theorem isAdjointable_diagramTriple_edge
    (f : levelPoint ((diagramTriple (lastThree j ⋙ Local.model C)).obj (op ⦋1⦌)) 1) :
    IsAdjointable ((diagramTriple (lastThree j ⋙ Local.model C)).obj (op ⦋1⦌)) f := by
  have h : ∀ g,
      IsAdjointable (diagramCells (fixIndex (.mk 1) 2 ⋙ lastThree j ⋙ Local.model C)) g :=
    (congrArg (fun F : Local.Index 2 ⥤ Local.Index (j + 3) =>
      ∀ g, IsAdjointable (diagramCells (F ⋙ Local.model C)) g) (fixIndex_comp_lastThree j)).mpr
      (isAdjointable_lastTwo (j := j + 1) hC hA)
  let e := sliceIso (lastThree j ⋙ Local.model C)
  have he : mapPoint e.inv (mapPoint e.hom f) = f :=
    congrArg (fun s => mapPoint s f) e.hom_inv_id
  exact he ▸ (h (mapPoint e.hom f)).map e.inv

variable {x y : Objects (diagramTriple (lastThree j ⋙ Local.model C))}
  {a b : ShapeBicat (isSegalFamily_chainFibre hW) (edgeShape x y)}

include hC hA in
/-- **Every 1-morphism between words has a right adjoint**, for a target with adjoints. -/
theorem exists_rightAdjoint_edgeFibre (f : a ⟶ b) :
    ∃ g : b ⟶ a, Nonempty (Bicategory.Adjunction f g) :=
  exists_rightAdjoint_shape hW (isCompleteSegalSpace_diagramTriple
    (isSymmetricMonoidalComplete_curry_lastThree
      (Local.isSymmetricMonoidalComplete_curry_model hC))) (edgeShape x y)
    (isAdjointable_diagramTriple_edge hC hA) f

end CobordismGeneral.Exchange
