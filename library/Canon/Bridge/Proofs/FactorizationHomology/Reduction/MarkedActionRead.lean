/-
The simplices of a right action between families equal to those of the action.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedHomotopyReadings
import Canon.FactorizationHomology.MarkedSurface
import Canon.PrTensor.ModuleCells

/-!
# The action read between equal families

Simplices whose morphisms are those of an action read between equal families, and whose
isomorphisms compose to its associator and unitor read there, carry the action; likewise for the
tensor product beside the module.

* `carriesRightAction_read`, `isTensorBeside_read`.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
  {X Y W Z : PrOp.Fam.{w} k}

/-- Simplices of the action read between equal families carry it. -/
theorem carriesRightAction_read [MonoidalRightAction A.carrier M.carrier]
    (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
    (hM : IsCocontinuousMultilinear k
      (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip))
    (hX : triple M A A = X) (hY : pair M A = Y) (hZ : single M = Z) {h₁ h₂ : X ⟶ Z} {h₃ : Z ⟶ Z}
    (a₁ : h₁ ⟶ (CellMap.readHom hX hY).obj (actionTensorHom A M hA) ≫
      (CellMap.readHom hY hZ).obj (actionHom A M hM))
    (a₂ : h₂ ⟶ (CellMap.readHom hX hY).obj (actionLeftHom A M hM) ≫
      (CellMap.readHom hY hZ).obj (actionHom A M hM))
    (a₃ : h₃ ⟶ (CellMap.readHom hZ hY).obj (actionUnitHom A M) ≫
      (CellMap.readHom hY hZ).obj (actionHom A M hM))
    (p : h₁ ⟶ h₂) (q : 𝟙 Z ⟶ h₃)
    (hp : p ≫ a₂ = a₁ ≫ eqToHom (CellMap.readHom_comp hX hY hZ _ _).symm ≫
      (CellMap.readHom hX hZ).map (actionAssocCell A M hA hM) ≫
        eqToHom (CellMap.readHom_comp hX hY hZ _ _))
    (hq : q ≫ a₃ = eqToHom (readHom_obj_id hZ).symm ≫
      (CellMap.readHom hZ hZ).map (Groupoid.inv (actionUnitCell A M hM)) ≫
        eqToHom (CellMap.readHom_comp hZ hY hZ _ _)) :
    PrOp.CarriesRightAction A M
      (PrOp.triangle ((CellMap.readHom hX hY).obj (actionTensorHom A M hA))
        ((CellMap.readHom hY hZ).obj (actionHom A M hM)) a₁)
      (PrOp.triangle ((CellMap.readHom hX hY).obj (actionLeftHom A M hM))
        ((CellMap.readHom hY hZ).obj (actionHom A M hM)) a₂)
      (PrOp.homotopy p)
      (PrOp.triangle ((CellMap.readHom hZ hY).obj (actionUnitHom A M))
        ((CellMap.readHom hY hZ).obj (actionHom A M hM)) a₃)
      (PrOp.homotopy q) := by
  subst hX hY hZ
  refine ⟨hA, hM, ⟨_, a₁, rfl, _, a₂, p, rfl, rfl, hp.trans ?_⟩, _, a₃, q, rfl, rfl, hq.trans ?_⟩
  · exact congrArg (a₁ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))
  · exact (Category.id_comp _).trans (Category.comp_id _)

/-- A triangle with a trivial isomorphism. -/
theorem triangle_eqToHom {h : X ⟶ Z} (f : X ⟶ Y) (g : Y ⟶ Z) (e : h = f ≫ g) :
    PrOp.triangle f g (eqToHom e) = PrOp.triangle f g (𝟙 (f ≫ g)) := by
  subst e
  rfl

/-- Simplices of the tensor product beside the module, read between equal families. -/
theorem isTensorBeside_read
    (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
    (hX : triple M A A = X) (hY : pair M A = Y) (hW : pair A A = W) (hZ : single A = Z)
    {h : X ⟶ Z}
    (e : h = (CellMap.readHom hX hY).obj (actionTensorHom A M hA) ≫
      (CellMap.readHom hY hZ).obj (Hom.proj (pair M A) 1))
    (e' : h = (CellMap.readHom hX hW).obj (Hom.tripleSndThd M A A) ≫
      (CellMap.readHom hW hZ).obj (tensorHom A hA))
    {a : h ⟶ (CellMap.readHom hX hY).obj (actionTensorHom A M hA) ≫
      (CellMap.readHom hY hZ).obj (Hom.proj (pair M A) 1)}
    {a' : h ⟶ (CellMap.readHom hX hW).obj (Hom.tripleSndThd M A A) ≫
      (CellMap.readHom hW hZ).obj (tensorHom A hA)}
    (ha : a = eqToHom e) (ha' : a' = eqToHom e') :
    PrOp.IsTensorBeside A M
      (PrOp.triangle ((CellMap.readHom hX hY).obj (actionTensorHom A M hA))
        ((CellMap.readHom hY hZ).obj (Hom.proj (pair M A) 1)) a)
      (PrOp.triangle ((CellMap.readHom hX hW).obj (Hom.tripleSndThd M A A))
        ((CellMap.readHom hW hZ).obj (tensorHom A hA)) a') := by
  subst hX hY hW hZ ha ha'
  exact ⟨hA, triangle_eqToHom _ _ e, triangle_eqToHom _ _ e'⟩

end FactorizationHomology.Bridge

end
