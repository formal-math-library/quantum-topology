/-
Adjoint elbows make the identity a Serre twist.
-/
import Canon.FusionFieldTheory.Proofs.Caps.ListSerre

/-!
# Adjoint elbows make the identity a Serre twist

When the cup is left adjoint to the cap at an object, the snake of the two, which is the strand,
shows that the identity is a Serre twist there.

## Main results

* `FusionFieldTheory.isSerreTwist_id_of_hasAdjointElbows`: the identity is a Serre twist.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow CobordismLow.DimensionTwo.DualPart CobordismLow.Slices
open CobordismLow.DimensionOne (Lists.Family Lists.Name Lists.posName)
open CobordismLow.DimensionOne.Lists (capFamily capPoints singleStrand singlePoint listsDiagram)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

variable {Z : Local.Diagram 2} (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
  {x : Bridge.levelPoint (labelCells Z 1) 0}

/-- **Adjoint elbows make the identity a Serre twist.** -/
theorem isSerreTwist_id_of_hasAdjointElbows (hx : HasAdjointElbows hZ x)
    (z : forgetLast ⋙ listsDiagram ⟶ Z)
    (hz : SSet.π₀.mk (familyValue z (singlePoint true Lists.posName)) = SSet.π₀.mk x) :
    IsSerreTwist (hC := hZ) ⟨x⟩ (𝟙 _) := by
  obtain ⟨m, hm, -, -⟩ := exists_names sideName_true_ne_false
  have hn : Function.Injective (m ∘ (![1, 2, 0, 3, 4] : Fin 5 → Fin 5)) := hm.comp (by decide)
  have hab : (m ∘ (![1, 2, 0, 3, 4] : Fin 5 → Fin 5)) 0 ≠
      (m ∘ (![1, 2, 0, 3, 4] : Fin 5 → Fin 5)) 1 := hn.ne (by decide)
  obtain ⟨adj⟩ : Nonempty ((positiveData hn hZ z).coev ⊣ listCap hZ z hn) :=
    nonempty_adjunction_familyArr_congr hZ z
      (hA' := (congrArg (familyObj hZ z) (cupFamily_face_one hab)).trans
        (familyObj_empty_eq_imgU hZ z hn))
      (hB' := ((congrArg (familyObj hZ z) (cupFamily_face_zero hab)).trans
        (labelMap_familyObj hZ z _ _).symm).trans (familyObj_capPoints_fold hZ z hn))
      (familyObj_empty_eq_imgU hZ z hn) (familyObj_capPoints_fold hZ z hn) (hx z hab hz).some
  obtain ⟨r', hr'⟩ := exists_invertible_of_π₀_eq
    (a := familyObj hZ z (singlePoint true Lists.posName))
    (b := (⟨x⟩ : LabelBicat hZ oneLabel)) hz
  let r : imgX (positivePoint hn hZ z) ⟶ familyObj hZ z (singlePoint true Lists.posName) :=
    familyArr hZ z (singleStrand true ((m ∘ (![1, 2, 0, 3, 4] : Fin 5 → Fin 5)) 0) Lists.posName)
      ((congrArg (familyObj hZ z) (DimensionOne.Lists.singleStrand_faces _ _ _).1).trans
        ((congrArg (familyObj hZ z) DimensionOne.Lists.Family.pull_id.symm).trans
          (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))))
      (congrArg (familyObj hZ z) (DimensionOne.Lists.singleStrand_faces _ _ _).2)
  obtain ⟨τ⟩ := nonempty_twist_coev_iso hZ z hn
  exact ⟨_, _, _, _, _, _, _, _, listFrame hZ z hn, (positiveData hn hZ z).coev,
    listCap hZ z hn, listStrand hZ z hn, r ≫ r', ⟨adj⟩, isEvaluation_listCap hZ z hn,
    isInvertible_familyArr_strand hZ z true _ _,
    (isInvertible_familyArr_strand hZ z true _ _).comp hr',
    ⟨Bicategory.whiskerRightIso τ _ ≪≫
      Bicategory.whiskerLeftIso _ (Bicategory.rightUnitor _).symm⟩⟩

end FusionFieldTheory
