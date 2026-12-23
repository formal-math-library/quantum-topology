import Canon.Bridge.Proofs.InfinityCat.FunctorModule.Map
import Canon.Bridge.Proofs.InfinityCat.TensorPairing.Bilinear
import Canon.Lemmas.InfinityCat.ModuleExteriorProduct.Action

/-!
# Exterior products preserve colimits in each variable

Let `hA : A ⟶ T` and `hB : B ⟶ T` be symmetric monoidal functors under `V` that preserve small
colimits, with `T` presentably symmetric monoidal.  An exterior product is the action of `T` on
itself at the images of the two variables, so it is bilinear and preserves small colimits in each
variable.

See more: Lurie, *Higher algebra*, Sections 4.4.1 and 4.8.1.

## Main results

* `InfinityCat.IsExternalTensorProduct.isBilinearFunctor`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed

namespace InfinityCat

variable {V A B T : SSet.{u}} {q : V ⟶ NFin.{u}} {qA : A ⟶ NFin.{u}} {qB : B ⟶ NFin.{u}}
  {qT : T ⟶ NFin.{u}} {fA : V ⟶ A} {fB : V ⟶ B} {fT : V ⟶ T} {hA : A ⟶ T} {hB : B ⟶ T}

namespace IsExternalTensorProduct

/-- **An exterior product is bilinear and preserves small colimits in each variable.** -/
theorem isBilinearFunctor (hV : IsSymmetricMonoidal q) (hA' : IsSymmetricMonoidal qA)
    (hB' : IsSymmetricMonoidal qB)
    (hT : IsPresentableCommutativeModule.{w} qT (selfModule.toBase qT) (selfModule.toAlgebra qT))
    (hfA : IsSymMonFunctor q qA fA) (hfB : IsSymMonFunctor q qB fB)
    (hfT : IsSymMonFunctor q qT fT) (hhA : IsSymMonFunctor qA qT hA)
    (hhB : IsSymMonFunctor qB qT hB)
    (hhA₁ : SSet.PreservesSmallColimits.{w} (fibreMap hA hhA.1 (NFin.pt.{u} 1)))
    (hhB₁ : SSet.PreservesSmallColimits.{w} (fibreMap hB hhB.1 (NFin.pt.{u} 1)))
    {P : functorPairs qA qB fA fB ⟶ functorModule qT fT}
    (hP : IsExternalTensorProduct qA qB qT fA fB fT hA hB P) :
    modulePairs.IsBilinearFunctor.{w} (functorModule.toBase qA fA) (functorModule.toAlgebra qA fA)
      (functorModule.toBase qB fB) (functorModule.toAlgebra qB fB)
      (functorModule.toBase qT fT) (functorModule.toAlgebra qT fT) P := by
  have hT' := hT.1.isSymmetricMonoidal
  refine modulePairs.isBilinearFunctor_iff.2 ⟨hP.comp_toAlgebra, hP.comp_toBase, hP.2.2.1.2.2, ?_⟩
  have hTm := selfModule.isCommutativeModule hT'
  obtain ⟨act, ha⟩ := IsSelfAction.exists_action hTm
  obtain ⟨-, hs, -, H, hH, hact⟩ := modulePairs.isBilinearFunctor_iff.1 (ha.isBilinearFunctor hT)
  have := hTm.isCoCartesianFibration.1
  have := (hTm.restrictAlong hV hfT).isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have hE := hTm.isEquivalence_fibreMap_restrictAlong hV hfT
  let E := fibreMap (pullback.fst (selfModule.toAlgebra qT) fT) (q := selfModule.toBase qT) rfl
    (NMarked.pt.{u} (ι := Unit) 0)
  obtain ⟨-, -, E', hE₁, hE₂⟩ := id hE
  have hE' : IsEquivalence E' := ⟨hE.2.1, hE.1, E, hE₂.symm, hE₁.symm⟩
  let aA := fibreMap (functorModule.map hhA hP.fst_comp ≫ pullback.fst _ _)
    (functorModule.map_fst_toBase hhA hP.fst_comp) (NMarked.pt 0)
  let aB := fibreMap (functorModule.map hhB hP.snd_comp ≫ pullback.fst _ _)
    (functorModule.map_fst_toBase hhB hP.snd_comp) (NMarked.pt 0)
  have haA : SSet.PreservesSmallColimits.{w} aA := by
    have h := PresentableObj.preservesSmallColimits_comp
      (functorModule.isCocontinuousModuleFunctor_map hhA hP.fst_comp hV hA' hT' hfA hfT hhA₁).2.2.2
      hE.preservesSmallColimits
    refine (congrArg SSet.PreservesSmallColimits.{w} ((cancel_mono
      (fibre (selfModule.toBase qT) (NMarked.pt 0)).ι).1 ?_)).mpr h
    exact (Straightening.fibreMap_ι _ _ _).trans (((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Straightening.fibreMap_ι _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _)
          (Straightening.fibreMap_ι _ _ _)).trans (Category.assoc _ _ _))))).symm)
  have haB : SSet.PreservesSmallColimits.{w} aB := by
    have h := PresentableObj.preservesSmallColimits_comp
      (functorModule.isCocontinuousModuleFunctor_map hhB hP.snd_comp hV hB' hT' hfB hfT hhB₁).2.2.2
      hE.preservesSmallColimits
    refine (congrArg SSet.PreservesSmallColimits.{w} ((cancel_mono
      (fibre (selfModule.toBase qT) (NMarked.pt 0)).ι).1 ?_)).mpr h
    exact (Straightening.fibreMap_ι _ _ _).trans (((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Straightening.fibreMap_ι _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _)
          (Straightening.fibreMap_ι _ _ _)).trans (Category.assoc _ _ _))))).symm)
  refine ⟨(aA ⊗ₘ aB) ≫ H ≫ E', ⟨fun y => ?_, fun x => ?_⟩, ?_⟩
  · have h := PresentableObj.preservesSmallColimits_comp
      (PresentableObj.preservesSmallColimits_comp haA (hH.1 (aB.app _ y)))
      hE'.preservesSmallColimits
    refine (congrArg SSet.PreservesSmallColimits.{w} ?_).mpr h
    rw [lift_map_assoc, ← Category.assoc aA, comp_lift, Category.id_comp, Category.comp_id,
      const_comp, comp_const, Category.assoc]
    rfl
  · have h := PresentableObj.preservesSmallColimits_comp
      (PresentableObj.preservesSmallColimits_comp haB (hH.2 (aA.app _ x)))
      hE'.preservesSmallColimits
    refine (congrArg SSet.PreservesSmallColimits.{w} ?_).mpr h
    rw [lift_map_assoc, ← Category.assoc aB, comp_lift, Category.id_comp, Category.comp_id,
      const_comp, comp_const, Category.assoc]
    rfl
  let pt₂ := NMarked.pt.{u} (ι := Fin 2) 0
  let G := functorPairs.images hhA hhB hP.fst_comp hP.snd_comp
  let G₀ := fibreMap G (functorPairs.images_toBase hhA hhB hP.fst_comp hP.snd_comp) pt₂
  let P₀ := fibreMapOver (NMarked.relabel NMarked.keepBoth) P hP.comp_toBase pt₂
  have hGa : (G ≫ act) ≫ selfModule.toBase qT =
      functorPairs.set qA qB fA fB ≫ NMarked.relabel NMarked.keepBoth := by
    rw [Category.assoc, hs, ← Category.assoc]
    exact congrArg (· ≫ _) (functorPairs.images_toBase hhA hhB hP.fst_comp hP.snd_comp)
  have hPE : (P ≫ pullback.fst _ _) ≫ selfModule.toBase qT =
      functorPairs.set qA qB fA fB ≫ NMarked.relabel NMarked.keepBoth :=
    (Category.assoc _ _ _).trans hP.comp_toBase
  have key := (hP.areNaturallyEquivalentOver_action hT' hhA hhB ha).fibreMapOver
    (hF := hGa) (hG := hPE) pt₂
  have e₁ : fibreMapOver (NMarked.relabel NMarked.keepBoth) (G ≫ act) hGa pt₂ =
      G₀ ≫ fibreMapOver (NMarked.relabel NMarked.keepBoth) act hs pt₂ := by
    rw [← cancel_mono (fibre (selfModule.toBase qT) _).ι, fibreMapOver_ι, Category.assoc,
      fibreMapOver_ι, Straightening.fibreMap_ι_assoc]
  have e₂ : fibreMapOver (NMarked.relabel NMarked.keepBoth) (P ≫ pullback.fst _ _) hPE pt₂ =
      P₀ ≫ E := by
    refine (cancel_mono (fibre (selfModule.toBase qT) _).ι).1 ?_
    refine (fibreMapOver_ι _ _ _ _).trans ?_
    refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg (P₀ ≫ ·)
      (Straightening.fibreMap_ι _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ pullback.fst _ _) (fibreMapOver_ι _ _ _ _)).trans
          (Category.assoc _ _ _)))))
  rw [e₁, e₂] at key
  have : InnerFibration (functorModule.toBase qT fT) :=
    (hTm.restrictAlong hV hfT).isCoCartesianFibration.1
  have := quasicategory_fibre (functorModule.toBase qT fT) (NMarked.pt.{u} (ι := Unit) 0)
  have : Quasicategory (fibre (functorModule.toBase qT fT)
      ((NMarked.relabel NMarked.keepBoth).app _ pt₂) : SSet.{u}) := quasicategory_fibre _ _
  have h₁ : AreNaturallyEquivalent P₀ (P₀ ≫ E ≫ E') :=
    (congrArg (AreNaturallyEquivalent · _) (Category.comp_id P₀)).mp (hE₁.comp_left P₀)
  have h₂ := (key.symm.trans (hact.comp_left G₀)).comp_right E'
  have e₃ := (Category.assoc G₀ _ E').trans ((congrArg (G₀ ≫ ·) (Category.assoc _ H E')).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H ≫ E')
      (functorPairs.fibreMap_images_ends hhA hhB hP.fst_comp hP.snd_comp)).trans
        (Category.assoc _ _ _))))
  exact h₁.trans ((congrArg (AreNaturallyEquivalent · _) (Category.assoc P₀ E E')).mp
    ((congrArg (AreNaturallyEquivalent _) e₃).mp h₂))

end IsExternalTensorProduct

end InfinityCat
