/-
Shifted cells and the first leg of a décalage.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Diagonal
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Parts
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Undercategory
import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Reindex
import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Reindex

/-!
# Shifted cells, strictly

A natural map to the cells with a first vertex adjoined has an outer face, a map to the plain
cells; the first leg of the décalage is such a map, and rows give simplices of the total simplicial
space.

## Main definitions

* `FusionFieldTheory.CircleValue.decalageShift`: the first leg of the décalage.
* `FusionFieldTheory.CircleValue.plainHom`: the outer face of the map to the shifted cells.
* `FusionFieldTheory.CircleValue.rowFill`: rows as simplices of the total simplicial space.
-/

open CategoryTheory Simplicial Opposite HigherCat HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open CobordismLow.Local (Index IsTarget model corep corepMap part vertexIndex evalModel)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (pairIndex pairHom planeHom restrict boxLift shiftLevels
  shiftTail cellsAt onLevels decalageLeg unitLeg)

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {D C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

variable (ψ : Functor.uncurry.obj D ⟶ cellsAt C shiftLevels)

variable (C) in
/-- The first leg of the décalage, as a map to the shifted cells. -/
def decalageShift : Functor.uncurry.obj (Codiagonal.decalage C) ⟶ cellsAt C shiftLevels where
  app d := (hoPullbackFunctor.fst (decalageLeg C) (unitLeg C)).app d
  naturality d d' f := by
    refine Eq.trans ?_ ((hoPullbackFunctor.fst (decalageLeg C) (unitLeg C)).naturality f)
    refine congrArg (· ≫ _) ?_
    change (hoPullbackFunctor _ _).map _ ≫ (hoPullbackFunctor _ _).map _ = _
    rw [← Functor.map_comp]
    exact congrArg (hoPullbackFunctor _ _).map (Prod.ext (Category.comp_id _) (Category.id_comp _))

/-- The maps of levels followed by the outer face. -/
def plainMap : Functor.uncurry.obj D ⟶ Functor.uncurry.obj C :=
  ψ ≫ Codiagonal.cellsMap C shiftTail

/-- The maps of levels followed by the outer face, as a map of functors. -/
def plainHom : D ⟶ C where
  app m :=
    { app := fun k ↦ (plainMap ψ).app (m, k)
      naturality := fun k k' f ↦ by
        have h := (plainMap ψ).naturality ((𝟙 m, f) : (m, k) ⟶ (m, k'))
        change ((D.map (𝟙 m)).app k ≫ (D.obj m).map f) ≫ _ =
          _ ≫ (C.map (𝟙 m)).app k ≫ (C.obj m).map f at h
        simpa using h }
  naturality m m' g := NatTrans.ext (funext fun k ↦ by
    have h := (plainMap ψ).naturality ((g, 𝟙 k) : (m, k) ⟶ (m', k))
    change ((D.map g).app k ≫ (D.obj m').map (𝟙 k)) ≫ _ =
      _ ≫ (C.map g).app k ≫ (C.obj m').map (𝟙 k) at h
    simpa using h)

/-- The first row. -/
def rowLevel : Index 1 ⥤ Index 2 where
  obj k := (k.1, op (pairIndex (k.2.unop 0) ⦋0⦌))
  map u := (u.1, (pairHom (u.2.unop 0) (𝟙 ⦋0⦌)).op)
  map_id _ := Prod.ext rfl (congrArg Quiver.Hom.op (Codiagonal.pairHom_id _ _))
  map_comp u v := Prod.ext rfl (congrArg Quiver.Hom.op
    (((Codiagonal.pairHom_comp (v.2.unop 0) (𝟙 _) (u.2.unop 0) (𝟙 _)).trans
      (by rw [Category.id_comp]; rfl)).symm))

/-- An index is below the index of its first row. -/
def rowUnit : 𝟭 (Index 1) ⟶ rowLevel ⋙ forgetLast where
  app k := (𝟙 k.1, Quiver.Hom.op fun i ↦ match i with | 0 => 𝟙 (k.2.unop 0))
  naturality _ _ u := Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    (Quiver.Hom.unop_inj (funext fun i ↦ match i with
      | 0 => (Category.id_comp (u.2.unop 0)).trans (Category.comp_id (u.2.unop 0)).symm))

/-- The square over its first row. -/
def rowSquare : rowLevel ⟶ Codiagonal.planeFunctor where
  app x := (𝟙 x.1, Quiver.Hom.op fun i ↦ match i with
    | 0 => 𝟙 (x.2.unop 0)
    | 1 => SimplexCategory.const (x.2.unop 0) ⦋0⦌ 0)
  naturality x y u := by
    refine Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    fin_cases i
    · exact (Category.id_comp (u.2.unop 0)).trans (Category.comp_id (u.2.unop 0)).symm
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
        Subsingleton.elim (α := Fin 1) _ _))

/-- A row as a simplex of the total simplicial space, constant in the second direction. -/
def rowFill (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    rowLevel ⋙ model C ⟶ Codiagonal.diagram C :=
  Functor.whiskerRight rowSquare (model C) ≫
    { app := fun x ↦ (evalModel C (Codiagonal.planeFunctor.obj x)).inv ≫
        Canon.mapSpace.precomp (part (Codiagonal.triangle x.1 (x.2.unop 0))).ι (model C)
      naturality := fun x y u ↦ by
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        refine Eq.trans ?_ (congrArg ((evalModel C (Codiagonal.planeFunctor.obj x)).inv ≫ ·)
          (Canon.mapSpace.precomp_comp (Codiagonal.shapeMap u)
            (part (Codiagonal.triangle x.1 (x.2.unop 0))).ι (model C)))
        refine Eq.trans ?_ (congrArg (fun v ↦ (evalModel C (Codiagonal.planeFunctor.obj x)).inv ≫
          Canon.mapSpace.precomp v (model C))
          (rfl : (part (Codiagonal.triangle y.1 (y.2.unop 0))).ι ≫
            corepMap (Codiagonal.planeFunctor.map u) = _))
        refine Eq.trans ?_ (congrArg ((evalModel C (Codiagonal.planeFunctor.obj x)).inv ≫ ·)
          (Canon.mapSpace.precomp_comp _ _ (model C)).symm)
        refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _) ?_)
          (Category.assoc _ _ _))
        refine (Iso.comp_inv_eq _).2 ?_
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        exact ((congrArg ((evalModel C (Codiagonal.planeFunctor.obj x)).inv ≫ ·)
          (CobordismLow.Local.precomp_evalModel (Codiagonal.planeFunctor.map u))).trans
            (Iso.inv_hom_id_assoc _ _)).symm }

end FusionFieldTheory.CircleValue
