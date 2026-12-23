/-
A disc in the slit attached, and attached as its image in the punctured plane.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedRoundAttachments
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.RingPairElements

/-!
# A disc in the slit, attached and glued

Along an isotopy to an attachment, the attached disc is the image of the disc in the plane without
its origin, glued.

* `FactorizationHomology.Bridge.legAttachIso_hom_app`: the leg at a disc compared along the isotopy.
* `move_symm_lift_symm_trans`: a morphism moved back, compared.
* `attachGlueIso`: the attached disc as the glued image; `move_toAlong_attachGlueIso`.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface DiskFunctor DiskFunctor.Elements

section Abstract

universe vC uC v u

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {W : F.Elements}
  {Z : {D : C // P D}} {a b c : F.obj Z}

/-- A morphism moved back, followed by a comparison undone and a map, is the other morphism
followed by the map. -/
theorem move_symm_lift_symm_trans {n : W ⟶ ⟨Z, a⟩} {m : W ⟶ ⟨Z, b⟩}
    [IsIso (Hom.fibre (Y := ⟨Z, a⟩) n)] [IsIso (Hom.fibre (Y := ⟨Z, b⟩) m)]
    (γ : Path (Hom.base (Y := ⟨Z, a⟩) n) (Hom.base (Y := ⟨Z, b⟩) m)) (i : a ≅ b)
    (hi : i.hom = (pathCompare n m γ).hom) (l : a ≅ c) :
    move m γ.symm ≫ lift (i.symm ≪≫ l).hom = n ≫ lift l.hom := by
  obtain rfl : i = pathCompare n m γ := Iso.ext hi
  rw [Iso.trans_hom, Iso.symm_hom, pathCompare_inv, ← lift_comp_lift, ← Category.assoc,
    move_comp_lift_pathCompare]

end Abstract

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
  (h : 𝔾 ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrTensor.PrOp.proj k) 𝔾)
  {X : MarkedPointSurface.{w + 1}}
  {g : markedPair X (unmarked puncturedPlane) ⟶ markedOne X}
  {f : Surface.plane.{w + 1} false ⟶ puncturedPlane}
  {a : markedPair X MarkedPointSurface.plane ⟶ markedOne X}
  (Γ : Path (besideArrow X f ≫ g) a)
  (x : (markedReading 𝔾).obj ⟨markedOne MarkedPointSurface.plane, trivial⟩)
  (P : (markedReading 𝔾).obj ⟨markedOne X, trivial⟩)

/-- The leg at a disc is the comparison of the two gluings along the isotopy. -/
theorem legAttachIso_hom_app :
    ((legAttachIso h hG Γ).hom.app x).app P = (pathCompare
      ((pairPairing h hG X MarkedPointSurface.plane).toAlong (V := ⟨markedOne X, trivial⟩) P x
        (besideArrow X f ≫ g))
      ((pairPairing h hG X MarkedPointSurface.plane).toAlong (V := ⟨markedOne X, trivial⟩) P x a)
      Γ).hom := by
  unfold legAttachIso pathCompare
  change _ = inv (𝟙 _) ≫ _ ≫ 𝟙 _
  rw [IsIso.inv_id, Category.id_comp]
  exact (Category.comp_id _).symm

/-- The attached disc is its image in the plane without its origin, glued. -/
def attachGlueIso :
    (((pairPairing h hG X MarkedPointSurface.plane).along (V := ⟨markedOne X, trivial⟩) a).obj
        P).obj x ≅
      (((pairPairing h hG X (unmarked puncturedPlane)).along (V := ⟨markedOne X, trivial⟩) g).obj
        P).obj (((ringCocone 𝔾).cocone.leg planeDisks f).obj x) :=
  (((legAttachIso h hG Γ).app x).app P).symm ≪≫
    ((PathCocone.appIso (roundCoconeIso h hG X g) planeDisks f).app x).app P

/-- The attachment moved back along the isotopy is gluing the image. -/
theorem move_toAlong_attachGlueIso (h₁ h₂) :
    move ((pairPairing h hG X MarkedPointSurface.plane).toAlong (V := ⟨markedOne X, trivial⟩) P x a)
        Γ.symm ≫ lift (attachGlueIso h hG Γ x P).hom =
      (pairPairing h hG X (unmarked puncturedPlane)).toPair P
        (((ringCocone 𝔾).cocone.leg planeDisks f).obj x)
        ((pairPairing h hG X MarkedPointSurface.plane).proj₁ P x)
        ((pairPairing h hG X MarkedPointSurface.plane).proj₂ P x ≫
          carry (F := markedReading 𝔾) (X := ⟨markedOne MarkedPointSurface.plane, trivial⟩)
            (Y := ⟨markedOne (unmarked puncturedPlane), trivial⟩) (unmarkedOne.map f) x)
        ((besideFunctor X).map f) h₁ h₂ ≫
          (pairPairing h hG X (unmarked puncturedPlane)).toAlong (V := ⟨markedOne X, trivial⟩) P _
            g := by
  let π := pairPairing h hG X MarkedPointSurface.plane
  have e := move_symm_lift_symm_trans
    (n := π.toAlong (V := ⟨markedOne X, trivial⟩) P x (besideArrow X f ≫ g))
    (m := π.toAlong (V := ⟨markedOne X, trivial⟩) P x a) Γ
    (((legAttachIso h hG Γ).app x).app P) (legAttachIso_hom_app h hG Γ x P)
    (((PathCocone.appIso (roundCoconeIso h hG X g) planeDisks f).app x).app P)
  have e₂ := toPair_toAlong_roundCoconeIso h hG X g planeDisks f x P h₁ h₂
  exact e.trans e₂.symm

end FactorizationHomology.Bridge

end
