/-
A twist at the end of the torus after the unit slides through the pants.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Braid
import Canon.Lemmas.BordismPresentation.Presentation.Planar.ModuleAssoc
import Canon.Lemmas.BordismPresentation.Presentation.Planar.SegmentSides
import Canon.Lemmas.BordismPresentation.Presentation.Push.Past

/-!
# A twist after the unit

By the unit law `T` is the multiplication with the pierced torus `u ≫ T`.  A twist at the end
of `u ≫ T` gives an automorphism of `T` which `iotaR` carries to the second input: the torus is
a map of left modules, and a cell carried after an endomorphism isomorphic to the identity is
carried.

## Main results

* `BordismPresentation.Planar.Carries.of_section`: a section of the action reflects carrying.
* `BordismPresentation.MappingClass.endTwist`: the automorphism of `T`.
* `BordismPresentation.MappingClass.endTwist_mem_carriedRight`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation

namespace Planar

variable {B : Type u} [Bicategory.{w, v} B] {S : TensorAssociator B} {Z X Y : B}
  {μX : S.tensorObj Z X ⟶ X} {μY : S.tensorObj Z Y ⟶ Y} {P P' : X ⟶ Y}
  {i : S.tensorHom (𝟙 Z) P ≫ μY ≅ μX ≫ P} {i' : S.tensorHom (𝟙 Z) P' ≫ μY ≅ μX ≫ P'}

/-- A cell which is carried after a map isomorphic to the identity is carried. -/
theorem Carries.of_section {R : X ⟶ X} (r : S.tensorHom (𝟙 Z) R ≫ μX ≅ μX ≫ R) (k : R ≅ 𝟙 X)
    {x : P ⟶ P'} (hx : Carries (carryComp r i) (carryComp r i') (R ◁ x)) : Carries i i' x := by
  refine Bicategory.eq_of_whiskerLeft_eq
    (λ_ _ ≪≫ S.tensorHomIso (Iso.refl (𝟙 Z)) k ≪≫ S.tensorIdIso Z X) ?_
  unfold Carries at hx
  rw [← cancel_mono ((α_ _ _ _).inv ≫ r.hom ▷ P' ≫ (α_ _ _ _).hom),
    ← cancel_epi ((S.tensorCompLeft Z R P).hom ▷ μY ≫ (α_ _ _ _).hom)]
  simp only [carryComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.symm_hom] at hx
  calc _ = tensorMap₂ S.tensor (𝟙 (𝟙 Z)) (R ◁ x) ▷ μY ≫ (S.tensorCompLeft Z R P').hom ▷ μY ≫
        (α_ _ _ _).hom ≫ S.tensorHom (𝟙 Z) R ◁ i'.hom ≫ (α_ _ _ _).inv ≫ r.hom ▷ P' ≫
          (α_ _ _ _).hom := by
        rw [tensorMap₂_whiskerLeft_right]
        simp [← comp_whiskerRight_assoc]
    _ = _ := hx
    _ = (S.tensorCompLeft Z R P).hom ▷ μY ≫ (α_ _ _ _).hom ≫ S.tensorHom (𝟙 Z) R ◁ i.hom ≫
        (α_ _ _ _).inv ≫ ((S.tensorHom (𝟙 Z) R ≫ μX) ◁ x ≫ r.hom ▷ P') ≫ (α_ _ _ _).hom := by
        rw [whisker_exchange]; simp
    _ = _ := by simp

end Planar

namespace MappingClass

open Planar

variable {N : SymMonBicat.{w, v, u}} (D : ModularObjectData N)

/-- The cup on the second input commutes with the multiplication on the left. -/
def cupPast : Push.Equivariant D.mul (Push.liftAct D.mul D.obj)
    (N.monoidal.tensorUnit.rightUnitor.inv.app D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.unit) :=
  ((Push.rightUnitorPast D.mul).inverse
      (N.monoidal.tensorUnit.rightUnitor.unitAppIso D.obj)
      (N.monoidal.tensorUnit.rightUnitor.counitAppIso D.obj)).comp
    (Push.tensorPast D.mul D.unit)

variable {D} (h : D.IsRibbon)

/-- An automorphism of `𝟙` at the end of `u ≫ T`, as an automorphism of `T`. -/
def endTwist : Aut (𝟙 D.obj) →* Aut (torus D) :=
  (unitHom (a := D.obj) (m := D.mul) (unitIso D) (torus D)).comp
    ((carryHom (iotaR h).symm).comp ((onRight D).comp (targetHom (torus D))))

/-- **A twist at the end of `u ≫ T` is carried** to the second input. -/
theorem endTwist_mem_carriedRight (x : Aut (𝟙 D.obj)) : endTwist h x ∈ carriedRight h := by
  let e : D.obj ⟶ N.monoidal.tensorObj D.obj D.obj :=
    N.monoidal.tensorUnit.rightUnitor.inv.app D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.unit
  let k : e ≫ D.mul ≅ 𝟙 D.obj := unitIso D
  let c := (endTwist h x).hom
  have ha := carries_associator (P := e) (cupPast D) (leftAssoc D).symm (iotaR h).symm
  have hL := (carries_pairEndLoop h x.hom).whiskerLeft (R := e) (cupPast D)
  have hR : (e ≫ D.mul) ◁ c = (α_ e D.mul (torus D)).hom ≫ e ◁ pairEndLoop h x.hom ≫
      (α_ e D.mul (torus D)).inv := by
    have hc : c = ((α_ e D.mul (torus D)).symm ≪≫ whiskerRightIso k (torus D) ≪≫
        λ_ (torus D)).inv ≫ e ◁ pairEndLoop h x.hom ≫
        ((α_ e D.mul (torus D)).symm ≪≫ whiskerRightIso k (torus D) ≪≫
          λ_ (torus D)).hom := rfl
    rw [← cancel_mono (k.hom ▷ torus D), whisker_exchange, hc]
    simp
  have hc : Carries (iotaR h).symm (iotaR h).symm c :=
    Carries.of_section (R := e ≫ D.mul) (carryComp (cupPast D) (leftAssoc D).symm) k (by
      rw [hR]
      exact ha.comp (hL.comp ha.inv))
  rw [mem_carriedRight, ← cancel_mono (iotaR h).inv, ← cancel_epi (iotaR h).inv]
  simpa [Carries] using hc.symm

end MappingClass

end BordismPresentation
