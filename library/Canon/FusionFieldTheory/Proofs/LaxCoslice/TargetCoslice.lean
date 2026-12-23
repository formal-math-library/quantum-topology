/-
Objects under the units and maps of targets.
-/
import Canon.FusionFieldTheory.Proofs.Extension.TargetMap
import Canon.FusionFieldTheory.Proofs.LaxCoslice.LabelMonoidal

/-!
# Objects under the units along a map of targets

The functors which a map of targets gives between the categories of objects under compatible
units commute strictly with those of the maps of labels.  So they form a natural transformation
of the diagrams over Segal's category of the two families of units.

## Main definitions and results

* `FusionFieldTheory.Extension.comp_targetMarkMap_labelMarkMap`: the marked maps commute.
* `FusionFieldTheory.UnderUnits.targetDiagram`: the natural transformation.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Extension

noncomputable section

namespace FusionFieldTheory

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {hC' : IsSymmetricMonoidalComplete C'} (F : C ⟶ C')

/-- The marked maps of a map of targets and of a map of labels commute. -/
theorem Extension.comp_targetMarkMap_labelMarkMap {m m' : SegalGamma} (g : m ⟶ m') :
    MarkMapComposition.comp (targetMarkMap hC hC' F m) (labelMarkMap hC' g) =
      MarkMapComposition.comp (labelMarkMap hC g) (targetMarkMap hC hC' F m') :=
  markMap_ext (pinnedMap_cellsMap_naturality F g).symm
    (funext fun x ↦ congrArg MarkedBicat.mark (labelMap_obj_targetMap F g ⟨x⟩))

namespace UnderUnits

variable {U : ∀ m : SegalGamma, LabelBicat hC m} {U' : ∀ m : SegalGamma, LabelBicat hC' m}
  (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC g).obj (U m) = U m')
  (hU' : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC' g).obj (U' m) = U' m')
  (hF : ∀ m, (targetMap hC hC' F m).obj (U m) = U' m)

include hU in
/-- The functor of a map of targets under the units commutes with the maps of labels. -/
theorem push_comp_targetMap {m m' : SegalGamma} (g : m ⟶ m') :
    push hU g ⋙ BicatCoslice.map (targetMap hC hC' F m') (hF m') =
      BicatCoslice.map (targetMap hC hC' F m) (hF m) ⋙ push hU' g := by
  have key : ∀ (G : MarkMap (isMarked_label hC m) (isMarked_label hC' m'))
      (_ : MarkMapComposition.comp (targetMarkMap hC hC' F m) (labelMarkMap hC' g) = G)
      (hG : G.pseudofunctor.obj (U m) = U' m'),
      BicatCoslice.map (targetMap hC hC' F m) (hF m) ⋙ push hU' g =
        BicatCoslice.map G.pseudofunctor hG := by
    rintro G rfl hG
    exact MarkMapComposition.map_pseudofunctor_comp _ _ (hF m) (hU' g) hG
  have hG : (MarkMapComposition.comp (labelMarkMap hC g)
      (targetMarkMap hC hC' F m')).pseudofunctor.obj (U m) = U' m' :=
    (congrArg (targetMap hC hC' F m').obj (hU g)).trans (hF m')
  exact (MarkMapComposition.map_pseudofunctor_comp _ _ (hU g) (hF m') hG).trans
    (key _ (comp_targetMarkMap_labelMarkMap F g) hG).symm

/-- **The diagrams of objects under the units along a map of targets.** -/
def targetDiagram : diagram hU ⟶ diagram hU' where
  app m := (BicatCoslice.map (targetMap hC hC' F m) (hF m)).toCatHom
  naturality _ _ g := Cat.ext (push_comp_targetMap F hU hU' hF g)

end UnderUnits

end FusionFieldTheory
