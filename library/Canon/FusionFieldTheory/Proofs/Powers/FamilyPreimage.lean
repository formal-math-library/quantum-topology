/-
1-morphisms of a power of the fibrant model between images of constants are families.
-/
import Canon.FusionFieldTheory.Proofs.Extension.EvaluationReflect
import Canon.FusionFieldTheory.Proofs.Extension.LabelComposites
import Canon.FusionFieldTheory.Proofs.Powers.FamilyCells
import Canon.FusionFieldTheory.Proofs.Powers.PowerTarget

/-!
# Families behind 1-morphisms of a power of the fibrant model

The power of a truncation maps to the power of its fibrant model by a levelwise weak equivalence,
and every edge of the power between the labels of two constant families is that of a 1-morphism
between them, which is a family of 1-morphisms. So every 1-morphism of the power of the model
between the images of two constants is isomorphic to the edge of a family.

## Main results

* `FusionFieldTheory.Extension.exists_family_iso`: **the family behind a 1-morphism.**
-/

open CategoryTheory Simplicial Opposite MonoidalClosed HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)

noncomputable section

namespace FusionFieldTheory.Extension

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {x y : (D.obj oneLabel).Obj} {S : SSet.{0}}
  {hMS : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom S))}
  {hS : IsSymmetricMonoidalComplete ((powerTarget S).obj D ⋙ truncation 2 1)}

/-- **The family behind a 1-morphism.** Between images of the labels of two constant families,
every 1-morphism of the power of the model is isomorphic to the edge of a family. -/
theorem exists_family_iso (hD : IsSymmetricMonoidalComplete D) {a b : LabelBicat hS oneLabel}
    (ha : a.mark = labelMark (D := (powerTarget S).obj D) (constObj S x))
    (hb : b.mark = labelMark (D := (powerTarget S).obj D) (constObj S y))
    {a' b' : LabelBicat hMS oneLabel}
    (ha' : (targetMap hS hMS (truncationPowerUnit S D) oneLabel).obj a = a')
    (hb' : (targetMap hS hMS (truncationPowerUnit S D) oneLabel).obj b = b') (R : a' ⟶ b') :
    ∃ (w : S ⟶ ((D.obj oneLabel).homSpace x y).core) (F : a' ⟶ b'),
      F.edge = mapPoint (targetCellsMap (truncationPowerUnit S D))
        (labelEdge ((powerTarget S).obj D)
          (objMap (powerHomSpace S (D.obj oneLabel) x y) (Canon.ihomVertex w))) ∧
        Nonempty (R ≅ F) := by
  have := isEquivalence_targetHom (hC := hS) (hC' := hMS) (F := truncationPowerUnit S D)
    (isWeakEquivalence_powerTargetUnit S
      ((fixLast_zero D) ▸ isSymmetricMonoidalComplete_fixLast hD ⦋0⦌)) ha' hb'
  let Ψ := targetHom (truncationPowerUnit S D) ha' hb'
  obtain ⟨g, ⟨i⟩⟩ : ∃ g, Nonempty (Ψ.obj g ≅ R) :=
    ⟨Ψ.objPreimage R, ⟨Ψ.objObjPreimageIso R⟩⟩
  obtain ⟨u, hu⟩ := exists_labelEdge_eq (D := (powerTarget S).obj D)
    (isSymmetricMonoidalComplete_powerTarget S hD) ha hb g
  have hinv : objMap (powerHomSpace S (D.obj oneLabel) x y)
      (objMap (inv (powerHomSpace S (D.obj oneLabel) x y)) u) = u :=
    (NatTrans.comp_app_apply _ _ _ _).symm.trans
      (congrArg (fun φ ↦ objMap φ u) (IsIso.inv_hom_id (powerHomSpace S (D.obj oneLabel) x y)))
  obtain ⟨w, hw⟩ := Canon.ihomVertex_surjective
    (objMap (inv (powerHomSpace S (D.obj oneLabel) x y)) u)
  refine ⟨w, Ψ.obj g, (edge_targetHom _ ha' hb' g).trans (congrArg _ ?_), ⟨i.symm⟩⟩
  rw [hu, hw, hinv]

end FusionFieldTheory.Extension
