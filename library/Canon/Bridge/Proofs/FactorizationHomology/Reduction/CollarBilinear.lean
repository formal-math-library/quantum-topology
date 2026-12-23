/-
Attaching along the collar of a puncture is cocontinuous and linear in each variable.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedCocone
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PunctureAttachments

/-!
# The action of the collar in the value at a punctured surface

The action of the collar is attaching at the site of the puncture read in the value, so it is
cocontinuous and linear in each variable.

* `FactorizationHomology.Bridge.punctureCarryIso`: carrying to the site is the inclusion of the
  value, so `isEquivalence_punctureCarry`.
* `FactorizationHomology.Bridge.isCocontinuousBilinear_collarAction`.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface DiskFunctor

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
  (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾)
  {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  {c : Surface.plane.{w + 1} false ⟶ S'}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)
  (hp : Surface.IsProperAtEnd c)
  {D A : Pr.{w, w, w + 1} k}
  (eD : readObj (markedData 𝔾) ⟨markedOne (unmarked S'), trivial⟩ = single D)
  (eA : readObj (markedData 𝔾) ⟨markedOne plane.{w + 1}, trivial⟩ = single A)
  (K : PlaneCoordinates (unmarkedPart 𝔾) A.carrier) (η : K.one ≅ oneIncl eA)
  [(pairingFunctor K (X₀ := ⟨Mfld2Op.single S', trivial⟩)
    (Xd := ⟨Mfld2Op.withDisk S', trivial⟩) (Fam.memberHom (Mfld2Op.withDisk S') 0)
    (Fam.memberHom (Mfld2Op.withDisk S') 1)).IsEquivalence]

/-- Carrying the value to the site of the puncture is including it. -/
def punctureCarryIso (hcj : c ≫ j = Surface.punctureMap ≫ e) :
    (punctureMorphisms hr hp h hG K
      (singleEquiv eD : D.carrier ≌ (unmarkedPart 𝔾).obj ⟨Mfld2Op.single S', trivial⟩) hcj).carry ≅
      oneIncl eD :=
  Functor.isoWhiskerLeft _ ((markedReading 𝔾).mapId _) ≪≫ Functor.rightUnitor _ ≪≫
    eqToIso (eq_of_heq (singleIn_totalCast_heq_oneIncl eD eD))

/-- Carrying the value to the site of the puncture is an equivalence. -/
theorem isEquivalence_punctureCarry (hcj : c ≫ j = Surface.punctureMap ≫ e) :
    (punctureMorphisms hr hp h hG K
      (singleEquiv eD : D.carrier ≌ (unmarkedPart 𝔾).obj ⟨Mfld2Op.single S', trivial⟩)
      hcj).carry.IsEquivalence :=
  @Functor.isEquivalence_of_iso _ _ _ _ _ _ (Functor.isoWhiskerLeft (singleEquiv eD).functor
    ((markedReading 𝔾).mapId _) ≪≫ Functor.rightUnitor _).symm
    (singleEquiv eD).isEquivalence_functor

include h hG hr η in
/-- **The action of the collar is cocontinuous and linear in each variable.** -/
theorem isCocontinuousBilinear_collarAction (hcj : c ≫ j = Surface.punctureMap ≫ e) :
    Canon.IsCocontinuousBilinear k
      (collarAction K (hd := trivial) (h₀ := trivial)
        (singleEquiv eD : D.carrier ≌ (unmarkedPart 𝔾).obj ⟨Mfld2Op.single S', trivial⟩) c hp) := by
  let eM : D.carrier ≌ (unmarkedPart 𝔾).obj ⟨Mfld2Op.single S', trivial⟩ := singleEquiv eD
  let T := punctureMorphisms hr hp h hG K eM hcj
  let I : T.carry ≅ oneIncl eD := punctureCarryIso h hG hr hp eD K hcj
  let Lb : T.labels ≅ oneIncl eA :=
    Functor.isoWhiskerLeft K.one ((markedReading 𝔾).mapId _) ≪≫ Functor.rightUnitor _ ≪≫ η
  let act := (punctureSite h hG hr).act
  let ψ : collarAction K (hd := trivial) (h₀ := trivial) eM c hp ≅
      oneIncl eA ⋙ act ⋙ (Functor.whiskeringLeft D.carrier _ _).obj (oneIncl eD) ⋙
        (Functor.whiskeringRight D.carrier _ _).obj (oneEval eD) :=
    (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft _ (Functor.whiskeringRightObjIdIso.symm ≪≫
        (Functor.whiskeringRight D.carrier _ _).mapIso
          (eqToIso (oneIncl_comp_oneEval eD).symm ≪≫
            Functor.isoWhiskerRight I.symm (oneEval eD)) ≪≫
        (Functor.whiskeringRightObjCompIso _ _).symm) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (T.actNatIso ≪≫ Functor.isoWhiskerRight Lb _ ≪≫
          Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
            ((Functor.whiskeringLeft D.carrier _ _).mapIso I)))
        ((Functor.whiskeringRight D.carrier _ _).obj (oneEval eD)) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _)
  have key : Canon.IsCocontinuousBilinear k
      (oneIncl eA ⋙ act ⋙ (Functor.whiskeringLeft D.carrier _ _).obj (oneIncl eD) ⋙
        (Functor.whiskeringRight D.carrier _ _).obj (oneEval eD)) :=
    isCocontinuousBilinear_markedSite h hG _ eA _ _ _ _ _ _ _ _ eD
  exact ⟨fun a => isCocontinuousLinear_of_iso (ψ.app a).symm (key.1 a), fun p =>
    isCocontinuousLinear_of_iso (((flipFunctor _ _ _).mapIso ψ).app p).symm (key.2 p)⟩

end FactorizationHomology.Bridge

end
