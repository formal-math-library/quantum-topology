/-
The presentation of a model of the Morita 3-category as the 3-category of finite tensor categories.
-/
import Canon.Bridge.Proofs.TensorCat.TC.LabelsCompose
import Canon.Bridge.Proofs.TensorCat.TC.LabelsComposite
import Canon.Bridge.Proofs.TensorCat.TC.LabelsHorizontal
import Canon.Bridge.Proofs.TensorCat.TC.LabelsProductNatural
import Canon.Bridge.Proofs.TensorCat.TC.SymmetryModel

/-!
# A model of the Morita 3-category presents the 3-category of finite tensor categories

* the cells of a model, read by `HigherCat.homTo`, `HigherCat.homTo₂` and `HigherCat.homTo₃`,
  label those of its 3-fold space;
* `Canon.TensorMoritaModel.presentation`: a model whose pairs commute with the exchange gives a
  `TensorCat.TCPresentation`, if its space is the 3-category of finite tensor categories.
-/

universe w

noncomputable section

open CategoryTheory HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open TensorCat.FinBimodCat (toOtherFunctor toOtherTransformation)

namespace Canon

variable {k : Type w} [Field k]

/-- The cells of a model with pairs of products label the 3-category of finite tensor categories, if
the space of the model is this 3-category. -/
def TensorMoritaModel.presentation [PerfectField k] (T : TensorMoritaModel k) (p : T.Pairs)
    (hT : ComparisonTheorems.TCPresentation.IsTC k (ofGammaSpace T.category.space)) :
    TensorCat.TCPresentation k (ofGammaSpace T.category.space) :=
  have hA := isSymmetricMonoidalComplete_ofGammaSpace T.category.symmetricMonoidal
  { monoidal := hA
    obj C := T.cells.obj C.toOther
    one M := objMap (homTo _ _ _) (T.cells.bimodule M.toOther)
    two f := objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor f))
    three η := objMap (homTo₃ _ _ _) (T.cells.transformation (toOtherTransformation η))
    cells := ⟨fun x => T.exists_isEquivalentObj_obj x, fun x => T.exists_isEquivalentObj_bimodule x,
      fun x => T.exists_isEquivalentObj_functor x,
      fun x => T.exists_isEquivalentObj_transformation x,
      fun {C D} => T.isEquivalentObj_obj_iff C D,
      fun {_ _ M N} => T.isEquivalentObj_bimodule_iff M N,
      fun {_ _ _ _ f g} => T.isEquivalentObj_functor_iff f g,
      fun η θ h => (T.isEquivalentObj_transformation_iff η θ).1 h,
      fun f g => T.isHomotopyDiscrete_transformations f g⟩
    one_regular C := T.isEquivalentObj_regular C
    two_id M := T.isEquivalentObj_functor_id M
    three_id f := T.isEquivalentObj_transformation_id f
    composition B C D := T.isNaturalComposite_composition B C D
    three_hcomp M N Q := T.isNaturalComposite_horizontal M N Q
    three_comp η θ := T.isCompositeArrow_transformation η θ
    product := ⟨hA.1, T.isUnitObj_vect, TensorCat.isSymmetricTensorFamily_of_cells T.cells hA.1
        T.isCompleteNFoldSegal_one T.bimoduleComposition.1 p.objProd p.faces_objProd
        p.map_exchangePoints p.bimoduleProd p.faces_bimoduleProd,
      fun TC TD => T.isSymmetricTensorFamily_product_two TC TD,
      fun E E' => T.isSymmetricTensorFamily_product_three E E'⟩
    isTC := hT }

end Canon

end
