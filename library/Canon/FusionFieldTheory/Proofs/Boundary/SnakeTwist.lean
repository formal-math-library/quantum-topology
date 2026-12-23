/-
The snake of a left adjoint of an evaluation is a Serre twist.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.SnakeTensor
import Canon.FusionFieldTheory.Proofs.Caps.SerreNatural
import Canon.FusionFieldTheory.Proofs.LaxCoslice.BendingLift

/-!
# The snake of a left adjoint of an evaluation

Read in the opposite order, a bracketing of `x`, `y`, `x` is a frame of Serre twists.  So the snake
of a left adjoint of an evaluation with this evaluation is a Serre twist of `x`.  As Serre twists
commute with invertible 1-morphisms, it is the identity when some object equivalent to `x` has a
trivial Serre twist.

## Main results

* `FusionFieldTheory.Boundary.isSerreTwist_snakeArrow`
* `FusionFieldTheory.Boundary.nonempty_iso_snakeArrow`: the snake is the identity.
-/

universe u

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {o : LabelBicat hC noLabel} {e x y m t : LabelBicat hC oneLabel}
  {uz : TensorObj hC e x x} {ux : TensorObj hC x e x} {wm : TensorObj hC x y m}
  {wt : TensorObj hC m x t} {wt' : TensorObj hC x m t} {zt : TripleObj hC x y x}
  (ht : TripleObj.Bracketing zt wm wt wm.swap wt')
  (ho : (labelMap hC (SegalGamma.unitHom oneLabel)).obj o = e)
  (hx₀ : (labelMap hC (gammaToZero 1)).obj x = o)
  (hux : (labelMap hC inlLabel).obj x = ux.pair) (huz : (labelMap hC inrLabel).obj x = uz.pair)
  {c : e ⟶ m} {ev : m ⟶ e}

include ht ho hx₀ hux huz

/-- **The snake of a left adjoint of an evaluation is a Serre twist.** -/
theorem isSerreTwist_snakeArrow (adj : c ⊣ ev) (hev : IsEvaluation wm.swap ev) :
    IsSerreTwist x (snakeArrow ux wt wt' uz c ev) := by
  let P := (labelMap hC revThree).obj zt.triple
  have sub : ∀ {l : SegalGamma} (g : threeLabel ⟶ l) {h : threeLabel ⟶ l}
      {d : LabelBicat hC l}, revThree ≫ g = h → (labelMap hC h).obj zt.triple = d →
        (labelMap hC g).obj P = d :=
    fun {_} _ {_} {_} hg he => (labelMap_obj_comp hC hg zt.triple).symm.trans he
  have thru : ∀ {l l' : SegalGamma} {f : threeLabel ⟶ l} {g : l ⟶ l'} {h : threeLabel ⟶ l'}
      {d : LabelBicat hC l}, f ≫ g = h → (labelMap hC f).obj zt.triple = d →
        (labelMap hC h).obj zt.triple = (labelMap hC g).obj d :=
    fun hg he => (labelMap_obj_comp hC hg zt.triple).trans (congrArg _ he)
  let F : TwistFrame P x y x e m m t :=
    { pairing := wm.swap
      copyPairing := wm.swap
      unitLeft := uz
      left := wt'.swap
      right := wt.swap
      unitRight := ux
      obj_eq := sub headLabel (SegalGamma.hom_ext (by decide +revert)) zt.last_eq
      dual_eq := sub midLabel (SegalGamma.hom_ext (by decide +revert)) zt.mid_eq
      copy_eq := sub lastLabel (SegalGamma.hom_ext (by decide +revert)) zt.head_eq
      unit_eq := sub _ (h := headLabel ≫ gammaToZero 1 ≫ SegalGamma.unitHom oneLabel)
        (SegalGamma.hom_ext (by decide +revert))
        ((thru rfl zt.head_eq).trans ((labelMap_obj_comp hC rfl x).trans
          ((congrArg _ hx₀).trans ho)))
      fold_eq := sub _ (h := lastPair ≫ gammaFold) (SegalGamma.hom_ext (by decide +revert))
        ((thru rfl ht.right).trans wm.swap.fold_eq)
      copyFold_eq := sub _ (h := headPair ≫ gammaFold) (SegalGamma.hom_ext (by decide +revert))
        ((thru rfl ht.left).trans wm.fold_eq)
      all_eq := sub _ (h := foldHead ≫ gammaFold) (SegalGamma.hom_ext (by decide +revert))
        ((thru rfl ht.outerLeft).trans wt.fold_eq)
      pairing_eq := sub _ (h := lastPair) (SegalGamma.hom_ext (by decide +revert)) ht.right
      copyPairing_eq := sub _ (h := headPair ≫ TensorObj.swapLabel)
        (SegalGamma.hom_ext (by decide +revert)) (thru rfl ht.left)
      unitLeft_eq := sub _ (h := headLabel ≫ inrLabel) (SegalGamma.hom_ext (by decide +revert))
        ((thru rfl zt.head_eq).trans huz)
      left_eq := sub _ (h := foldLast ≫ TensorObj.swapLabel)
        (SegalGamma.hom_ext (by decide +revert)) (thru rfl ht.outerRight)
      right_eq := sub _ (h := foldHead ≫ TensorObj.swapLabel)
        (SegalGamma.hom_ext (by decide +revert)) (thru rfl ht.outerLeft)
      unitRight_eq := sub _ (h := lastLabel ≫ inlLabel) (SegalGamma.hom_ext (by decide +revert))
        ((thru rfl zt.last_eq).trans hux) }
  have hswap : (labelMap hC TensorObj.swapLabel).obj ux.pair = uz.pair := by
    rw [← hux, ← huz]
    exact (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) x).symm
  have hswap' : (labelMap hC TensorObj.swapLabel).obj uz.pair = ux.pair := by
    rw [← hux, ← huz]
    exact (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) x).symm
  refine ⟨P, x, y, x, e, m, m, t, F, c, ev, 𝟙 x, 𝟙 x, ⟨adj⟩, hev, isInvertible_id x,
    isInvertible_id x, ⟨?_⟩⟩
  refine Bicategory.rightUnitor _ ≪≫ ?_ ≪≫ (Bicategory.leftUnitor _).symm ≪≫
    Bicategory.whiskerLeftIso _ (Bicategory.leftUnitor _).symm
  exact Bicategory.whiskerRightIso
      (TensorObj.flipIso ux wt' (v := uz) (v' := wt'.swap) hswap rfl (𝟙 x) c).symm _ ≪≫
    Bicategory.whiskerLeftIso _
      (TensorObj.tensorConstCongr (Iso.refl _)
          (Bicategory.whiskerRightIso (TensorObj.idIso wm.swap) ev ≪≫ Bicategory.leftUnitor ev) ≪≫
        (TensorObj.flipIso wt uz (v := wt.swap) (v' := ux) rfl hswap' ev (𝟙 x)).symm)

/-- **The snake is the identity** when an object equivalent to `x` has a trivial Serre twist. -/
theorem nonempty_iso_snakeArrow (adj : c ⊣ ev) (hev : IsEvaluation wm.swap ev)
    {a : LabelBicat hC oneLabel} {S : a ⟶ a} (hS : IsSerreTwist a S) (hi : Nonempty (S ≅ 𝟙 a))
    {F : x ⟶ a} (hF : IsInvertible F) : Nonempty (𝟙 x ≅ snakeArrow ux wt wt' uz c ev) := by
  obtain ⟨i⟩ := hi
  obtain ⟨n⟩ := (isSerreTwist_snakeArrow ht ho hx₀ hux huz adj hev).natural_of_isInvertible hS hF
  exact (hF.nonempty_iso_cancel_right (n ≪≫ Bicategory.whiskerLeftIso F i ≪≫
    Bicategory.rightUnitor F ≪≫ (Bicategory.leftUnitor F).symm)).map Iso.symm

end FusionFieldTheory.Boundary
