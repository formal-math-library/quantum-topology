/-
The tensor product of two lax triangles as the fold of a triangle over two labels.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.TensorFunctor

/-!
# The tensor product of lax triangles

A lax triangle over two labels, a cell `F ≫ θ ⟶ G` between 1-morphisms of pairs, has two
components and a fold. Read through the tensor product of 1-morphisms, the fold is the
interchange followed by the tensor product of the components.

## Main results

* `FusionFieldTheory.Extension.tensor_triangle`: the fold is the tensor product of the components.
* `FusionFieldTheory.Extension.interchange_hom_app_pairFun`: the interchange at pairs.
-/

universe u

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {a b c a' b' c' a'' b'' c'' : LabelBicat hC oneLabel} (w : TensorObj hC a b c)
  (w' : TensorObj hC a' b' c') (w'' : TensorObj hC a'' b'' c'')

/-- The folds of two composable 1-morphisms of pairs and of their composite, read through the
tensor product. -/
def foldComp (F : w.pair ⟶ w'.pair) (θ : w'.pair ⟶ w''.pair) :
    (TensorObj.tensor w w').obj ((TensorObj.pairFun w w').obj F) ≫
        (TensorObj.tensor w' w'').obj ((TensorObj.pairFun w' w'').obj θ) ≅
      (labelHom hC gammaFold w.fold_eq w''.fold_eq).obj (F ≫ θ) :=
  Bicategory.whiskerRightIso ((TensorObj.pairIso w w').app F) _ ≪≫
    Bicategory.whiskerLeftIso _ ((TensorObj.pairIso w' w'').app θ) ≪≫
    ((labelHomCompNat hC gammaFold w.fold_eq w'.fold_eq w''.fold_eq).app (F, θ)).symm

/-- The components of a composite of 1-morphisms of pairs are the composites of the components. -/
def splitComp (F : w.pair ⟶ w'.pair) (θ : w'.pair ⟶ w''.pair) :
    (TensorObj.pairFun w w'').obj (F ≫ θ) ≅
      TensorObj.pairComp.obj
        ((TensorObj.pairFun w w').obj F, (TensorObj.pairFun w' w'').obj θ) :=
  Iso.prod ((labelHomCompNat hC fstLabel w.fst_eq w'.fst_eq w''.fst_eq).app (F, θ))
    ((labelHomCompNat hC sndLabel w.snd_eq w'.snd_eq w''.snd_eq).app (F, θ))

set_option maxHeartbeats 800000 in
/-- The interchange at the components of 1-morphisms of pairs: compose the folds, then split the
composite into its components. -/
theorem interchange_hom_app_pairFun (F : w.pair ⟶ w'.pair) (θ : w'.pair ⟶ w''.pair) :
    (TensorObj.interchange w w' w'').hom.app
        ((TensorObj.pairFun w w').obj F, (TensorObj.pairFun w' w'').obj θ) =
      (foldComp w w' w'' F θ).hom ≫ (TensorObj.pairIso w w'').inv.app (F ≫ θ) ≫
        (TensorObj.tensor w w'').map (splitComp w w' w'' F θ).hom := by
  let P := (TensorObj.pairFun w w').prod (TensorObj.pairFun w' w'')
  have h := congrArg (fun t => NatTrans.app t (F, θ))
    (show ((Functor.whiskeringLeft _ _ _).obj P).map (TensorObj.interchange w w' w'').hom = _ by
      rw [TensorObj.interchange, Functor.preimageIso_hom, Functor.map_preimage])
  refine Eq.trans h ?_
  simp [foldComp, splitComp, Bicategory.compFunctor]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)

/-- **The tensor product of lax triangles.** The fold of a lax triangle over two labels, read
through the tensor product, is the interchange followed by the tensor product of its two
components. -/
theorem tensor_triangle {F : w.pair ⟶ w'.pair} {θ : w'.pair ⟶ w''.pair} {G : w.pair ⟶ w''.pair}
    (α : F ≫ θ ⟶ G) :
    (foldComp w w' w'' F θ).hom ≫ (labelHom hC gammaFold w.fold_eq w''.fold_eq).map α =
      (TensorObj.interchange w w' w'').hom.app
          ((TensorObj.pairFun w w').obj F, (TensorObj.pairFun w' w'').obj θ) ≫
        (TensorObj.tensor w w'').map
          ((splitComp w w' w'' F θ).inv ≫ (TensorObj.pairFun w w'').map α) ≫
        (TensorObj.pairIso w w'').hom.app G := by
  refine Eq.trans ?_ (congrArg (· ≫ _) (interchange_hom_app_pairFun w w' w'' F θ)).symm
  refine ((Category.assoc _ _ _).trans (congrArg ((foldComp w w' w'' F θ).hom ≫ ·) ?_)).symm
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ ((TensorObj.pairIso w w'').inv_hom_id_app_assoc (F ≫ θ)
    ((labelHom hC gammaFold w.fold_eq w''.fold_eq).map α))
  refine congrArg ((TensorObj.pairIso w w'').inv.app (F ≫ θ) ≫ ·) ?_
  refine Eq.trans ?_ ((TensorObj.pairIso w w'').hom.naturality α)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine ((TensorObj.tensor w w'').map_comp _ _).symm.trans
    (congrArg (TensorObj.tensor w w'').map ?_)
  exact (splitComp w w' w'' F θ).hom_inv_id_assoc _

end FusionFieldTheory.Extension
