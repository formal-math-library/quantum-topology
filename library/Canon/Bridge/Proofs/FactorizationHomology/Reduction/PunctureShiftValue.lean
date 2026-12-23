/-
The shift at a puncture on the category of the glued surface, and its criterion.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSlitShift
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PunctureShift
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedValueLinear
import Canon.Other.Proofs.Category.DeligneKellyProduct

/-!
# The shift at a puncture on the category of the glued surface

The gluing of the punctured surface and the marked plane, read in the category of the glued
surface, carries a shift. A functor out of that category carries it to a given shift exactly when
its agreement at the gluing presents the identification of that shift as the interchange at every
disc in the slit.

* `punctureShiftValue`: the shift.
* `valueShift_iff`: the criterion.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor MarkedPointSurface

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
  (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾)
  {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)
  {A : Pr.{w, w, w + 1} k}
  (hA : readObj (markedData 𝔾) ⟨markedOne plane.{w + 1}, trivial⟩ = single A)

attribute [local instance] markedPreadditive markedLinear

local instance valueLeftPreadditive : Preadditive ((markedReading 𝔾).obj
    (markedOverlap h hG hr).left₀) :=
  inferInstanceAs (Preadditive ((markedReading 𝔾).obj ⟨markedOne (unmarked S'), trivial⟩))

local instance valueLeftLinear :
    Linear k ((markedReading 𝔾).obj (markedOverlap h hG hr).left₀) :=
  inferInstanceAs (Linear k ((markedReading 𝔾).obj ⟨markedOne (unmarked S'), trivial⟩))

local instance valueRightPreadditive : Preadditive ((markedReading 𝔾).obj
    (markedOverlap h hG hr).right₀) :=
  inferInstanceAs (Preadditive ((markedReading 𝔾).obj ⟨markedOne markedPlane, trivial⟩))

local instance valueRightLinear :
    Linear k ((markedReading 𝔾).obj (markedOverlap h hG hr).right₀) :=
  inferInstanceAs (Linear k ((markedReading 𝔾).obj ⟨markedOne markedPlane, trivial⟩))

variable {P₀ M₀ T₀ : Pr.{w, w, w + 1} k}
  (eO : readObj (markedData 𝔾) ⟨markedOne (unmarked S'), trivial⟩ = single P₀)
  (eN : readObj (markedData 𝔾) ⟨markedOne markedPlane.{w + 1}, trivial⟩ = single M₀)
  (eT : readObj (markedData 𝔾) ⟨markedOne (ofChart e), trivial⟩ = single T₀)

/-- **The shift at the puncture on the category of the glued surface.** -/
def punctureShiftValue : MarkedShift (punctureAttachments h hG hr hA) k T₀.carrier :=
  (markedPunctureShift h hG hr hA eO eN eT).map (oneEval eT)
    (Canon.IsCocontinuousBilinear.comp k (markedPunctureShift h hG hr hA eO eN eT).bilinear
      (isCocontinuousLinear_oneEval eT))

/-- **The criterion**: a functor carries the shift at the puncture to a shift exactly when its
agreement presents the identification of that shift as the interchange in the slit. -/
theorem valueShift_iff {T : Pr.{w, w, w + 1} k}
    {Q : MarkedShift (punctureAttachments h hG hr hA) k T.carrier}
    {κ : Q.intoCocone (roundAttachments h hG hr hA) ≅ Q.outCocone (roundAttachments h hG hr hA)}
    (hκ : Functor.isoWhiskerRight κ (PathCocone.legFunctor planeDisks (slitHom 0)) =
      Q.slitShift (roundAttachments h hG hr hA))
    {Θ : (markedOverlap h hG hr).intoRing Q.functor ≅ (markedOverlap h hG hr).outRing Q.functor}
    (hΘ : RingOverlap.RoundFilling.IsShift Q
      (ringFilling h hG hr (R := roundAttachments h hG hr hA) (Iso.refl _) (Iso.refl _)) κ Θ)
    (Φ : T₀.carrier ⥤ T.carrier)
    (η : (punctureShiftValue h hG hr hA eO eN eT).functor ⋙
      (Functor.whiskeringRight _ _ _).obj Φ ≅ Q.functor)
    (ξ : ((markedReading 𝔾).map ⟨markedPair (unmarked S') markedPlane, trivial⟩
        ⟨markedOne (ofChart e), trivial⟩).obj ⟨glueMu hr⟩ ⋙ oneEval eT ⋙ Φ ≅
      (markedOverlap h hG hr).bothValue Q.functor)
    (hξ : ∀ P m, (η.hom.app P).app m =
      (pairAgreement (pairPairing h hG (unmarked S') markedPlane) rfl rfl ξ P m).hom) :
    (∀ P a m, Φ.map ((punctureShiftValue h hG hr hA eO eN eT).shift P a m).hom ≫
          (η.hom.app (((punctureAttachments h hG hr hA).out.obj a).obj P)).app m =
        (η.hom.app P).app (((punctureAttachments h hG hr hA).into.obj a).obj m) ≫
          (Q.shift P a m).hom) ↔
      ∀ P x m, ((markedOverlap h hG hr).theta Q.functor Θ).hom.app (slitElement h hG hr P x m) =
        throughHom ξ ξ (Path.Homotopic.Quotient.mk (interchangePath hr).symm)
          (slitElement h hG hr P x m) :=
  (discValue_iff h hG hr hA Q (Ψ := oneEval eT ⋙ Φ) η).trans (forall_congr' fun P =>
    forall_congr' fun x => forall_congr' fun m =>
      (Eq.to_iff (congrArg₂ Eq (congrArg (_ ≫ ·) (hξ _ m)) (congrArg (· ≫ _) (hξ P _)))).trans
      (theta_slit_eq_throughHom_iff h hG hr P x m hκ hΘ ξ).symm)

end FactorizationHomology.Bridge

end
