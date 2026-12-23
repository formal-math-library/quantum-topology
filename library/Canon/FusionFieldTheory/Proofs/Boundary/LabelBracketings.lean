/-
Bracketings of labelled objects from their images.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.BendTransport

/-!
# Bracketings of labelled objects from their images

An object over no labels gives its images as objects over units. A tensor product of `x` and
`y`, completed to an object over the three labels `x`, `y`, `x`, gives the bracketings of the
latter.

## Main results

* `FusionFieldTheory.Boundary.exists_swapBracketing`: a tensor product beside its first factor.
-/

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

universe u

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {e x y m : LabelBicat hC oneLabel}

/-- The images of the image of an object over no labels are its images. -/
theorem obj_image_unit {k l : SegalGamma} (g : k ⟶ l) (o : LabelBicat hC noLabel) :
    (labelMap hC g).obj ((labelMap hC (SegalGamma.unitHom k)).obj o) =
      (labelMap hC (SegalGamma.unitHom l)).obj o :=
  (labelMap_obj_comp hC (g := SegalGamma.unitHom k) (g' := g) (h := SegalGamma.unitHom l)
    (SegalGamma.hom_zero_ext _ _) o).symm

/-- **A tensor product beside its first factor.** An object over three labels restricting to a
tensor product of `x` and `y` and to the same with its factors exchanged gives the bracketings of
`x`, `y`, `x`, and the tensor product of 1-morphisms from the unit into the exchanged one is that
into the tensor product, exchanged. -/
theorem exists_swapBracketing {ue : TensorObj hC e e e} (hue : ue.swap = ue)
    (wm : TensorObj hC x y m) {p : LabelBicat hC threeLabel}
    (hl : (labelMap hC headPair).obj p = wm.pair)
    (hr : (labelMap hC lastPair).obj p = wm.swap.pair) :
    ∃ (t : LabelBicat hC oneLabel) (wt : TensorObj hC m x t) (wt' : TensorObj hC x m t)
      (zt : TripleObj hC x y x), TripleObj.Bracketing zt wm wt wm.swap wt' ∧
      Nonempty (TensorObj.tensor ue wm.swap ≅
        (CategoryTheory.Prod.snd _ _).prod' (CategoryTheory.Prod.fst _ _) ⋙
          TensorObj.tensor ue wm) := by
  have img : ∀ {k : SegalGamma} {g : threeLabel ⟶ twoLabel} {g' : twoLabel ⟶ k}
      {h : threeLabel ⟶ k}, g ≫ g' = h →
      (labelMap hC g').obj ((labelMap hC g).obj p) = (labelMap hC h).obj p :=
    fun e => (labelMap_obj_comp hC e p).symm
  have hhead : (labelMap hC headLabel).obj p = x := by
    rw [← img (g := headPair) (g' := fstLabel) (SegalGamma.hom_ext (by decide +revert)), hl,
      wm.fst_eq]
  have hmid : (labelMap hC midLabel).obj p = y := by
    rw [← img (g := headPair) (g' := sndLabel) (SegalGamma.hom_ext (by decide +revert)), hl,
      wm.snd_eq]
  have hlast : (labelMap hC lastLabel).obj p = x := by
    rw [← img (g := lastPair) (g' := sndLabel) (SegalGamma.hom_ext (by decide +revert)), hr,
      wm.swap.snd_eq]
  let wt : TensorObj hC m x ((labelMap hC foldThree).obj p) :=
    ⟨(labelMap hC foldHead).obj p,
      (img (h := headPair ≫ gammaFold) (SegalGamma.hom_ext (by decide +revert))).trans
        ((img rfl).symm.trans ((congrArg _ hl).trans wm.fold_eq)),
      (img (SegalGamma.hom_ext (by decide +revert))).trans hlast,
      img (SegalGamma.hom_ext (by decide +revert))⟩
  let wt' : TensorObj hC x m ((labelMap hC foldThree).obj p) :=
    ⟨(labelMap hC foldLast).obj p,
      (img (SegalGamma.hom_ext (by decide +revert))).trans hhead,
      (img (h := lastPair ≫ gammaFold) (SegalGamma.hom_ext (by decide +revert))).trans
        ((img rfl).symm.trans ((congrArg _ hr).trans wm.swap.fold_eq)),
      img (SegalGamma.hom_ext (by decide +revert))⟩
  refine ⟨_, wt, wt', ⟨p, hhead, hmid, hlast⟩, ⟨hl, rfl, hr, rfl⟩, ?_⟩
  have i := TensorObj.swapIso ue wm
  rw [hue] at i
  exact ⟨NatIso.ofComponents (fun X => (i.app (X.2, X.1)).symm) fun {X Y} η =>
    i.inv.naturality (Prod.mkHom η.2 η.1 : (X.2, X.1) ⟶ (Y.2, Y.1))⟩

end FusionFieldTheory.Boundary
