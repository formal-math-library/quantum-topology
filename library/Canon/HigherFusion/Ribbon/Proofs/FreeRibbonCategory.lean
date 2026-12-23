import Canon.HigherFusion.Ribbon.Proofs.FreeRibbonTangles
import Canon.HigherFusion.Ribbon.Proofs.Interchange
import Canon.HigherFusion.Ribbon.Proofs.StackUnitor
import Canon.HigherFusion.Ribbon.Proofs.TensorCoherence
import Canon.HigherFusion.Ribbon.Proofs.TensorUnitor
import Canon.HigherFusion.Ribbon.Statements

/-!
# Oriented framed tangles form the free ribbon category on one generator

The products of words at vertices exist: juxtaposition in the first horizontal direction and
stacking in the second.  With them the ribbon category presented by oriented framed tangles is
free on the positively oriented framed point and its truncation is the category of isotopy
classes of framed tangles.

## Main results

* `HigherFusion.Ribbon.columnProducts`: the two products at vertices.
* `HigherFusion.exists_free_ribbonCategory_tangles`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat

universe v u

noncomputable section

namespace HigherFusion

namespace Ribbon

/-- **The products at vertices**: juxtaposition and stacking with their equations. -/
def columnProducts : ColumnProducts where
  tensor := columnTensor
  tensorUnit := columnTensorUnit
  stack := columnStack
  stackUnit := columnStackUnit
  associator_eq := columnTensor_associatorAt
  leftUnitor_eq := columnTensor_leftUnitorAt
  stackLeftUnitor_eq := columnStack_leftUnitorAt
  stackRightUnitor_eq := columnStack_rightUnitorAt
  interchange_eq := columnInterchange_at

end Ribbon

/-- **The free ribbon (∞,1)-category on one generator is that of oriented framed tangles**, and
its truncation is the free ribbon category of isotopy classes of framed tangles.

Route: the source reads the result off the proof of the tangle hypothesis (Lurie, Theorem 4.4.7,
by singularity data and Theorem 2.4.6), with oriented bordisms in place of framed ones.  Here
freeness is proved directly instead: the tangles present a ribbon category
(`exists_ribbonCategory_tangles`), and complete ribbon categories see framed tangles only through
their pictures in boxes, so ribbon functors are their values at the framed point
(`RotatedPictureExtension.TangleModel.isWeakEquivalence_evalFunctors_point`).  For the truncation, which
the source takes from Bakalov–Kirillov, paths of tangles are read as classes of framed tangles, an
equivalence (`Ribbon.Presented.isEquivalence_truncation`) that carries juxtaposition, stacking
(`Ribbon.columnProducts`) and the full turn, so the freeness of framed tangles
(`isFreeRibbonOn_strand_false`) passes to it. -/
theorem exists_free_ribbonCategory_tangles :
    ∃ (C : RotatedPictureExtension) (e : C.TangleModel),
      (∀ D : RotatedPictureExtension, D.IsFixedPoint → IsWeakEquivalence (C.evalFunctors D e.point)) ∧
      (∃ (T : NUpleSimplicialSpace.{0} 3) (c : C.Y ⟶ T),
        Canon.MultiSimplicialSpace.IsInnerCompletion (k := 2) (n := 1) c ∧
          IsDwyerKanEquivalence c ∧ IsKMonoidal 2 0 T ∧ HasAdjoints T) ∧
      ∃ (_ : MonoidalCategory (BraidedTruncation C.Y))
        (_ : BraidedCategory (BraidedTruncation C.Y))
        (_ : RigidCategory (BraidedTruncation C.Y))
        (θ : 𝟭 (BraidedTruncation C.Y) ≅ 𝟭 (BraidedTruncation C.Y)),
        Nonempty (C.FullTurnTwistComparisons θ) ∧
        IsFreeRibbonOn.{v, u} θ (C.objectClass e.point) ∧
        ∃ (F : TangleB.FT ⥤ BraidedTruncation C.Y) (_ : F.Braided),
          F.IsEquivalence ∧ TensorCat.IsRibbonFunctor F TangleB.FT.twist θ ∧
            Nonempty (F.obj ([false] : List Bool) ≅ C.objectClass e.point) :=
  exists_free_of_columnProducts Ribbon.columnProducts

end HigherFusion

end
