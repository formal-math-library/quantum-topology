/-
The value of a member beside an idle sheet.
-/
import Canon.FusionFieldTheory.Proofs.Extension.BendPasting
import Canon.FusionFieldTheory.Proofs.Extension.TensorTriangle

/-!
# The value beside an idle sheet

Let a lax triangle over two labels have as second component the unit triangle along a cell `q` to
the identity. Pasted with the value of the elbow, its fold is the bent value of its first
component, after `q` beside the boundaries.

## Main results

* `FusionFieldTheory.Extension.pasting_fold_eq_bendValue`: the fold pasted with an elbow is bent.
-/

universe u

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {e P z T o : LabelBicat hC oneLabel} (ue : TensorObj hC e e e) (wP : TensorObj hC P z T)
  (R : T ⟶ o) {fo : e ⟶ o} (F : ue.pair ⟶ wP.pair)

set_option maxHeartbeats 800000 in
/-- **The fold pasted with an elbow is bent.** For a triangle `αp` over two labels whose second
component is the unit triangle after `q`, the fold read through the tensor product and pasted with
`α` is the bent value of the first component, after `q` beside the boundaries. -/
theorem pasting_fold_eq_bendValue (α : (sideBend ue wP R ((TensorObj.pairFun ue wP).obj F).2).obj
    ((TensorObj.pairFun ue wP).obj F).1 ⟶ fo)
    {θ : wP.pair ⟶ wP.pair} (αp : F ≫ θ ⟶ F)
    (q : (labelHom hC sndLabel wP.snd_eq wP.snd_eq).obj θ ⟶ 𝟙 z)
    (hq : (labelHomCompNat hC sndLabel ue.snd_eq wP.snd_eq wP.snd_eq).inv.app (F, θ) ≫
      (labelHom hC sndLabel ue.snd_eq wP.snd_eq).map αp = ((TensorObj.pairFun ue wP).obj F).2 ◁ q ≫
          (ρ_ ((TensorObj.pairFun ue wP).obj F).2).hom) :
    (α_ ((TensorObj.tensor ue wP).obj (((TensorObj.pairFun ue wP).obj F).1,
        ((TensorObj.pairFun ue wP).obj F).2))
        ((TensorObj.tensor wP wP).obj ((TensorObj.pairFun wP wP).obj θ)) R).inv ≫
        ((foldComp ue wP wP F θ).hom ≫ (labelHom hC gammaFold ue.fold_eq wP.fold_eq).map αp ≫
          (TensorObj.pairIso ue wP).inv.app F) ▷ R ≫ α =
      (TensorObj.tensor ue wP).obj (((TensorObj.pairFun ue wP).obj F).1,
          ((TensorObj.pairFun ue wP).obj F).2) ◁ ((TensorObj.tensor wP wP).map
          (((𝟙 _, q)) : (TensorObj.pairFun wP wP).obj θ ⟶
            ((labelHom hC fstLabel wP.fst_eq wP.fst_eq).obj θ, 𝟙 z)) ▷ R) ≫
        bendValue ue wP R ((TensorObj.pairFun ue wP).obj F).1 α
          ((labelHomCompNat hC fstLabel ue.fst_eq wP.fst_eq wP.fst_eq).inv.app (F, θ) ≫
            (labelHom hC fstLabel ue.fst_eq wP.fst_eq).map αp) := by
  refine Eq.trans ?_ (pasting_tensor_eq_bendValue ue wP R ((TensorObj.pairFun ue wP).obj F).1 α q _)
  refine congrArg (fun x ↦ _ ≫ x ▷ R ≫ α) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (tensor_triangle ue wP wP αp)).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((TensorObj.pairIso ue wP).hom_inv_id_app F)).trans ((Category.comp_id _).trans ?_))
  exact congrArg (TensorObj.tensor ue wP).map (Prod.ext rfl hq)

end FusionFieldTheory.Extension
