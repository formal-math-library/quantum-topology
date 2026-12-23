/-
The extension of diagrams from framed pictures to all pictures keeps weak equivalences.
-/
import Canon.HigherFusion.Ribbon.Proofs.RotationKan
import Canon.Lemmas.HigherFusion.CoproductWeakEquivalence

/-!
# The extension to all pictures keeps levelwise weak equivalences

At a cell the left Kan extension of a presheaf on framed pictures is a disjoint union of copies of
its value at that cell, so a levelwise weak equivalence extends to one.

* `HigherFusion.Ribbon.isWeakEquivalence_lan_map`: the statement.
-/

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace HigherFusion.Ribbon

/-- The extension to all pictures of a levelwise weak equivalence is a levelwise weak
equivalence. -/
theorem isWeakEquivalence_lan_map {X X' : FramedPictureCellᵒᵖ ⥤ SSet.{0}} (φ : X ⟶ X')
    (hφ : ∀ J, HigherCat.IsWeakEquivalence (φ.app J)) (J : PictureCellᵒᵖ) :
    HigherCat.IsWeakEquivalence ((FramedPictureCell.incl.op.lan.map φ).app J) := by
  suffices h : ∀ J₀ : FramedPictureCell, HigherCat.IsWeakEquivalence
      ((FramedPictureCell.incl.op.lan.map φ).app (op (FramedPictureCell.incl.obj J₀))) from
    h (FramedPictureCell.mk J.unop.cell)
  intro J₀
  refine isWeakEquivalence_of_cofan (isColimit_rotationCofan X J₀) (isColimit_rotationCofan X' J₀)
    ((FramedPictureCell.incl.op.lan.map φ).app (op (FramedPictureCell.incl.obj J₀)))
    (g := fun _ => φ.app (op J₀)) (fun γ => ?_) fun _ => hφ _
  have h := congr_app (FramedPictureCell.incl.op.lanUnit.naturality φ) (op J₀)
  refine (Category.assoc _ _ _).trans ?_
  refine ((congrArg ((FramedPictureCell.incl.op.lanUnit.app X).app (op J₀) ≫ ·)
    ((FramedPictureCell.incl.op.lan.map φ).naturality _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ _) h.symm).trans (Category.assoc _ _ _)

end HigherFusion.Ribbon

end
