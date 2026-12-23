import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.DualizablePart
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapPairings
import Canon.FusionFieldTheory.Proofs.Extension.CoherentLift

/-!
# Values of maps into the model at vertices

Maps into the model of a target in one component have their values at a vertex in one component,
and the values of a coherent transformation into the target are those of its map into the model
followed by the counit.

## Main results

* `FusionFieldTheory.TwoDim.isIso_objectCell`: the index of the objects read as that of a cell.
* `FusionFieldTheory.TwoDim.π₀_app_eq_of_π₀_ofHom_eq`: values of maps in one component.
* `FusionFieldTheory.TwoDim.counit_app_coherentNatIso`: the values of a coherent transformation.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Canon.Bordism
open CobordismLow (objectIndex)
open CobordismLow.Slices (forgetLast)
open CobordismLow.Local (model)
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.TwoDim

/-- The index of the objects, read as that of a cell. -/
def objectCell :
    CobordismLow.Local.Index.mk 1 (CobordismLow.DimensionTwo.DualPart.cellIndex 0 0) ⟶
      objectIndex 2 :=
  (𝟙 _, (CobordismLow.DimensionTwo.DualPart.levelVertex (0 : Fin 1)).op)

/-- It is an isomorphism. -/
theorem isIso_objectCell : IsIso objectCell := by
  have : IsIso (CobordismLow.DimensionTwo.DualPart.levelVertex (0 : Fin 1)) :=
    ⟨fun _ ↦ SimplexCategory.const _ ⦋0⦌ 0, funext fun j ↦ Subsingleton.elim _ _,
      CobordismLow.DimensionTwo.DualPart.hom_two_ext
        (Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _)
        (Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _)⟩
  exact (isIso_prod_iff _ _).2 ⟨inferInstanceAs (IsIso (𝟙 _)),
    isIso_op (CobordismLow.DimensionTwo.DualPart.levelVertex (0 : Fin 1))⟩

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- Maps into the model in one component have their values at a vertex in one component. -/
theorem π₀_app_eq_of_π₀_ofHom_eq {X : CobordismLow.Local.Diagram 2} {g g' : X ⟶ model C}
    (h : SSet.π₀.mk (mapSpace.ofHom g) = SSet.π₀.mk (mapSpace.ofHom g'))
    (d : CobordismLow.Local.Index 2) (q : (X.obj d) _⦋0⦌) :
    SSet.π₀.mk ((g.app d).app (op ⦋0⦌) q) = SSet.π₀.mk ((g'.app d).app (op ⦋0⦌) q) := by
  let Φ := mapSpace.precomp (CobordismLow.Slices.elementMap q) (model C) ≫
    (CobordismLow.Local.evalModel C d).hom
  have key : ∀ g : X ⟶ model C, Φ.app (op ⦋0⦌) (mapSpace.ofHom g) = (g.app d).app (op ⦋0⦌) q :=
    fun g ↦ by
      rw [NatTrans.comp_app_apply, mapSpace.precomp_ofHom]
      exact congrArg ((g.app d).app (op ⦋0⦌)) (CobordismLow.Slices.elementMap_app_id q)
  have h' := congrArg (SSet.mapπ₀ Φ) h
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, key, key] at h'

/-- The value of a coherent transformation into the target is that of its map into the model. -/
theorem counit_app_coherentNatIso {X : CobordismLow.Local.Diagram 2}
    {z : (coherentNat X (Functor.uncurry.obj C)) _⦋0⦌} {f : X ⟶ model C}
    (hf : (Bridge.coherentNatIso X (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) z =
      mapSpace.ofHom f) (d : CobordismLow.Local.Index 2) (q : (X.obj d) _⦋0⦌) :
    (Canon.InjectiveReplacement.counit (Functor.uncurry.obj C) d).app (op ⦋0⦌)
        ((f.app d).app (op ⦋0⦌) q) =
      (coherentNat.evalAt (F := X) (G := Functor.uncurry.obj C) d q).app (op ⦋0⦌) z := by
  have e : coherentNat.evalAt (F := X) (G := Functor.uncurry.obj C) d q =
      (Bridge.coherentNatIso X (Functor.uncurry.obj C)).hom ≫
        mapSpace.precomp (CobordismLow.Slices.elementMap q) (model C) ≫
          (CobordismLow.Local.evalModel C d).hom ≫
            Canon.InjectiveReplacement.counit (Functor.uncurry.obj C) d :=
    ((congrArg (coherentNat.evalAt d) (CobordismLow.Slices.elementMap_app_id q).symm).trans
      (coherentNat.precomp_evalAt (CobordismLow.Slices.elementMap q) d _).symm).trans
      ((congrArg (_ ≫ ·) (CobordismLow.DimensionOne.coherentNatIso_evalCorep_counit
        (Functor.uncurry.obj C) d).symm).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
            (Bridge.precomp_coherentNatIso _ _)).trans (Category.assoc _ _ _))))
  rw [e, NatTrans.comp_app_apply, hf, NatTrans.comp_app_apply, NatTrans.comp_app_apply,
    mapSpace.precomp_ofHom]
  exact congrArg (fun t ↦ (Canon.InjectiveReplacement.counit _ d).app (op ⦋0⦌) t)
    (congrArg ((f.app d).app (op ⦋0⦌)) (CobordismLow.Slices.elementMap_app_id q)).symm

end FusionFieldTheory.TwoDim
