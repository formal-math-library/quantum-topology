/-
Squares in the loops at a base point, read by a reading of its arrows.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.LoopedHub

/-!
# Readings of squares in the loops

A functor of the arrows at the base point of a leg which agrees, through an equivalence, with
their loops reads a morphism whose loops are that of a square along one isomorphism at each end.
So the long side of the rows of a step is read as the value of the step.

## Main results

* `FusionFieldTheory.Handles.exists_readingIsos`: **the reading of a square in the loops.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable (pt arrFunctor)

noncomputable section

namespace FusionFieldTheory.Handles

variable {X : NUpleSimplicialSpace.{0} 2} (hX : IsCompleteNFoldSegal X)
  {F : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {l : F ⟶ X.curry _⦋0⦌}
  {c : (Functor.const _).obj Δ[0] ⟶ F} {u : X.Obj}
  (hu : c ≫ l = X.objPoint u ≫ (curryMap (𝟙 X)).app (op ⦋0⦌))
  {C : Type*} [Category C]

include hu in
/-- **The readings of a square in the loops.** A reading of the arrows at the base point which is
the loops through an equivalence `L` takes the long side of a square in the loops to a morphism
read by the inverse of `L`. -/
theorem exists_readingIsos (E : (pt hX u ⟶ pt hX u) ⥤ C) (L : C ⥤ hoCat (legsHom l l))
    [L.IsEquivalence]
    (N : arrFunctor hX u u ⋙ E ⋙ L ≅ hoCat.map (toLegsHom (𝟙 X) hu hu))
    {Y : Type*} [Category Y] (S : Y ⥤ hoCat (legsHom l l)) (V : Y ⥤ C) (η : S ⋙ L.inv ≅ V)
    {t₁ t₂ : pt hX u ⟶ pt hX u} (σt : t₁ ⟶ t₂) {y y' : Y} (f : y ⟶ y')
    (ι₁ : (legsLoops hX hu).obj t₁ ≅ S.obj y) (ι₂ : (legsLoops hX hu).obj t₂ ≅ S.obj y')
    (h : (legsLoops hX hu).map σt ≫ ι₂.hom = ι₁.hom ≫ S.map f) :
    ∃ (κ₁ : E.obj t₁ ≅ V.obj y) (κ₂ : E.obj t₂ ≅ V.obj y'),
      E.map σt ≫ κ₂.hom = κ₁.hom ≫ V.map f := by
  let I : E ≅ legsLoops hX hu ⋙ L.inv :=
    (Functor.rightUnitor E).symm ≪≫ Functor.isoWhiskerLeft E L.asEquivalence.unitIso ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
        ((Functor.leftUnitor _).symm ≪≫
          Functor.isoWhiskerRight (arrFunctor hX u u).asEquivalence.counitIso.symm _ ≪≫
          Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ N) L.inv
  refine ⟨I.app t₁ ≪≫ L.inv.mapIso ι₁ ≪≫ η.app y, I.app t₂ ≪≫ L.inv.mapIso ι₂ ≪≫ η.app y', ?_⟩
  have h₁ : L.inv.map ((legsLoops hX hu).map σt) ≫ L.inv.map ι₂.hom =
      L.inv.map ι₁.hom ≫ L.inv.map (S.map f) := by
    rw [← Functor.map_comp, ← Functor.map_comp, h]
  exact ((CommSq.mk (I.hom.naturality σt).symm).horiz_comp
    ((CommSq.mk h₁.symm).horiz_comp (CommSq.mk (η.hom.naturality f).symm))).w.symm

end FusionFieldTheory.Handles
