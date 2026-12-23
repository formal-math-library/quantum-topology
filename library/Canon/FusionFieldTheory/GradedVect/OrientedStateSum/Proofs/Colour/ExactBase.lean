import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ExactCurves
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.RowCurves

/-!
# The base of lifts with exact boxes

The one theory in the base of strict rows is their image under the unit of the base. So after a
map of the base to another target, read in two directions, it is exactly the strict map of the
theory followed by the map out of the model: the lifts with exact boxes lie over that theory.

## Main results

* `FusionFieldTheory.Codiagonal.eq_joinTranspose`: maps into the total space are transposes.
* `FusionFieldTheory.CircleValue.exactBase_eq`: the base is the image of the pushed rows.
* `FusionFieldTheory.CircleValue.rowTheories_exactBase`: **the image of the base.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord CobordismLow
open CobordismLow.Local (Index model)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (rowCells rowCellsFunctor baseUnit baseFunctor constantColumns
  joinIndex joinRight joinRestrict joinTranspose)

noncomputable section

namespace FusionFieldTheory.Codiagonal

variable {F : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- A map out of a square in its triangle is the join of its two sides. -/
theorem map_triangleJoin_joinSides {x : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ} {d : Index 2}
    (σ : planeFunctor.obj x ⟶ d)
    (h : CobordismLow.Local.face σ ∈ triangle x.1 (x.2.unop 0)) :
    planeFunctor.map (triangleJoin σ h) ≫ joinSides d = σ :=
  Prod.ext (Category.comp_id _) (Quiver.Hom.unop_inj (funext fun i ↦ match i with
    | 0 => inRight_triangleJoin σ h
    | 1 => inLeft_triangleJoin σ h))

/-- **Maps into the total simplicial space are the transposes of their values at the joins.** -/
theorem eq_joinTranspose (Ψ : F ⟶ diagram C) :
    Ψ = joinTranspose (Functor.whiskerLeft joinIndex Ψ ≫ joinRestrict C) := by
  refine NatTrans.ext (funext fun x ↦ Canon.mapSpace.homEquiv.injective
    (Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm))
  refine NatTrans.ext (funext fun e ↦ ?_)
  apply SSet.hom_ext
  intro l
  ext ⟨z, y⟩
  have hn := ConcreteCategory.congr_hom
    (NatTrans.congr_app (Ψ.naturality (triangleJoin z.1 z.2)) l) y
  refine Eq.trans ?_ (congrArg (((joinRestrict C).app e).app l) hn).symm
  refine congrArg (fun w ↦ (((Ψ.app x).app l y).app e).app l (w, _)) (Subtype.ext ?_)
  exact (map_triangleJoin_joinSides z.1 z.2).symm.trans
    (congrArg (_ ≫ ·) (Category.comp_id (joinSides e)).symm)

end FusionFieldTheory.Codiagonal

namespace FusionFieldTheory.CircleValue

variable {C B B' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- Rows of a natural map out of the curves read in two directions. -/
def rowsOf (ψ : forgetLast ⋙ curves ⟶ Functor.uncurry.obj B) :
    curves ⟶ Functor.uncurry.obj (rowCells B) :=
  toRowLevel ≫ Functor.whiskerLeft rowLevel ψ

/-- The rows of a natural map are natural in the target. -/
theorem rowsOf_map (ψ : forgetLast ⋙ curves ⟶ Functor.uncurry.obj B) (η : B ⟶ B') :
    rowsOf ψ ≫ Functor.uncurry.map (rowCellsFunctor.map η) =
      rowsOf (ψ ≫ Functor.uncurry.map η) :=
  Category.assoc _ _ _

/-- Read back in two directions the rows give the map. -/
theorem whiskerLeft_rowsOf_rowDegeneracy (ψ : forgetLast ⋙ curves ⟶ Functor.uncurry.obj B) :
    Functor.whiskerLeft forgetLast (rowsOf ψ) ≫ Colour.rowDegeneracy B = ψ := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  let k : rowLevel.obj (forgetLast.obj d) ⟶ d := (𝟙 d.1, (Codiagonal.rowCollapse.app d.2.unop).op)
  have hk : rowUnit.app (forgetLast.obj d) ≫ forgetLast.map k = 𝟙 _ :=
    Prod.ext (Category.comp_id _) (Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i; rfl))
  refine (congrArg (_ ≫ ·) (show (Colour.rowDegeneracy B).app d =
    (Functor.uncurry.obj B).map k from rfl)).trans ?_
  refine (congrArg (· ≫ _) (congrArg (· ≫ _) (Category.id_comp _))).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ψ.naturality k).symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.id_comp _))))
  exact (curves.map_comp _ _).symm.trans ((congrArg curves.map hk).trans (curves.map_id _))

/-- The unit of a base, restricted at a join to the rectangle of its parts, is the first side. -/
theorem baseUnit_joinRestrict (Y : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) (d : Index 2) :
    (Functor.uncurry.map (baseUnit Y)).app (joinIndex.obj d) ≫
        (fromTotal (constantColumns Y)).app (joinIndex.obj d) ≫
          (joinRestrict (constantColumns Y)).app d =
      (Functor.uncurry.obj Y).map (joinRight.app d) ≫
        (Canon.InjectiveReplacement.unit (Functor.uncurry.obj (constantColumns Y))).app d := by
  let x := joinIndex.obj d
  let p := Codiagonal.planeFunctor.obj x
  have e₁ : (Functor.uncurry.map (baseUnit Y)).app x ≫ (fromTotal (constantColumns Y)).app x =
      ((Codiagonal.squaresIso Y).hom.app x.1).app x.2 ≫
        (Canon.InjectiveReplacement.unit (Functor.uncurry.obj (constantColumns Y))).app p ≫
          (CobordismLow.Local.evalModel (constantColumns Y) p).inv ≫
            Canon.mapSpace.precomp
              (CobordismLow.Local.part (Codiagonal.triangle x.1 (x.2.unop 0))).ι
              (model (constantColumns Y)) := by
    refine (Category.comp_id _).trans ?_
    exact congrArg (_ ≫ ·) (Category.assoc _ _ _)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e₁)).trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (Codiagonal.square_joinRestrict d)))))).trans ?_
  refine (congrArg (_ ≫ ·) ((Canon.InjectiveReplacement.unit
    (Functor.uncurry.obj (constantColumns Y))).naturality (Codiagonal.joinSides d)).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  change (Y.obj d.1).map _ ≫ (Y.map (𝟙 d.1)).app _ ≫ (Y.obj d.1).map _ =
    (Y.map (𝟙 d.1)).app _ ≫ (Y.obj d.1).map _
  have hid : ∀ (r : SegalGamma) k, (Y.map (𝟙 r)).app k = 𝟙 _ := fun r k ↦ by simp
  refine (congrArg (_ ≫ ·) ((congrArg (· ≫ _) (hid _ _)).trans (Category.id_comp _))).trans
    (Eq.trans ?_ ((congrArg (· ≫ _) (hid _ _)).trans (Category.id_comp _)).symm)
  refine ((Y.obj d.1).map_comp _ _).symm.trans (congrArg (Y.obj d.1).map ?_)
  exact Quiver.Hom.unop_inj (funext fun i ↦ by
    fin_cases i
    exact Category.comp_id (Codiagonal.inRight (d.2.unop 0) (d.2.unop 1)))

/-- The rows of a map out of the curves at the joins. -/
theorem rowsAt_eq (φ : forgetLast ⋙ curves ⟶ model C) (d : Index 2) :
    (rowsOf (φ ≫ (Functor.currying.counitIso.app (model C)).inv)).app (joinIndex.obj d) ≫
        (Functor.uncurry.obj (rowCells (modelCells C))).map (joinRight.app d) =
      (rowsAt φ).app d := by
  let a := joinRight.app d
  refine ((rowsOf (φ ≫ (Functor.currying.counitIso.app (model C)).inv)).naturality a).symm.trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun t ↦ (_ ≫ t) ≫ _) (Category.id_comp _)).trans ?_
  refine (congrArg (· ≫ _) (curves.map_comp _ _).symm).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ _) (congrArg curves.map (show joinRight.app d ≫
    rowForget.app d = _ from rfl)))
  refine congrArg₂ (fun u v ↦ curves.map u ≫ v) ?_ rfl
  exact Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i; rfl))

/-- **The theory of the rows is their image under the unit of the base.** -/
theorem rowsBase_eq (φ : forgetLast ⋙ curves ⟶ model C) :
    rowsBase φ = theoryOfHom (rowsOf (φ ≫ (Functor.currying.counitIso.app (model C)).inv) ≫
      Functor.uncurry.map (baseUnit (rowCells (modelCells C)))) := by
  refine congrArg theoryOfHom ?_
  let X := (rowsOf (φ ≫ (Functor.currying.counitIso.app (model C)).inv) ≫
    Functor.uncurry.map (baseUnit (rowCells (modelCells C)))) ≫ fromTotal _
  have hX : joinTranspose (F := curves) (rowsAt φ ≫ Canon.InjectiveReplacement.unit
      (Functor.uncurry.obj (constantColumns (rowCells (modelCells C))))) = X := by
    refine Eq.trans ?_ (Codiagonal.eq_joinTranspose X).symm
    refine congrArg joinTranspose (NatTrans.ext (funext fun d ↦ ?_))
    refine Eq.trans ?_ (((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans
      ((congrArg (_ ≫ ·) (baseUnit_joinRestrict (rowCells (modelCells C)) d)).trans
        (Category.assoc _ _ _).symm)).symm
    exact congrArg (· ≫ _) (rowsAt_eq φ d).symm
  rw [hX]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (show fromTotal _ ≫ toTotal _ = 𝟙 _ from
    (Functor.currying.counitIso.app _).hom_inv_id)).trans (Category.comp_id _))

/-- A theory of a natural map carried along a map of values. -/
theorem theoryOfHom_postcomp {G G' : Local.Index 1 ⥤ SSet.{0}} (ψ : curves ⟶ G) (β : G ⟶ G') :
    (coherentNat.postcomp curves β).app (op ⦋0⦌) (theoryOfHom ψ) = theoryOfHom (ψ ≫ β) := by
  have h := familyOfHom_postcomp (K := Δ[0]) (Canon.mapSpace.proj curves Δ[0] ≫ ψ) β
  rw [Category.assoc, familyOfHom_proj, familyOfHom_proj, SSet.const_comp] at h
  exact HigherCat.eq_of_const_eq h

/-- **The base of the lifts is the image of the pushed rows.** -/
theorem exactBase_eq (ρ : model C ⟶ Functor.uncurry.obj B) (φ : forgetLast ⋙ curves ⟶ model C) :
    exactBase ρ φ = theoryOfHom (rowsOf (φ ≫ ρ) ≫
      Functor.uncurry.map (baseUnit (rowCells B))) := by
  rw [exactBase, rowsBase_eq, pushBase, theoryOfHom_postcomp]
  have hρ : (Functor.currying.counitIso.app (model C)).inv ≫
      Functor.uncurry.map (pushModel ρ) = ρ :=
    NatTrans.ext (funext fun d ↦ by simp [pushModel])
  have hn : baseUnit (rowCells (modelCells C)) ≫ baseFunctor.map (pushModel ρ) =
      rowCellsFunctor.map (pushModel ρ) ≫ baseUnit (rowCells B) :=
    (CosliceTwo.baseUnit_naturality _).symm
  refine congrArg theoryOfHom ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Functor.uncurry.map_comp _ _).symm.trans
    ((congrArg Functor.uncurry.map hn).trans (Functor.uncurry.map_comp _ _)))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((rowsOf_map _ _).trans ?_))
  exact congrArg rowsOf ((Category.assoc _ _ _).trans (congrArg (φ ≫ ·) hρ))

/-- A theory is that of its strict map. -/
theorem eq_inv_ofHom_strictHom {J : Type} [SmallCategory J] {F G : J ⥤ SSet.{0}}
    (x : (coherentNat F G) _⦋0⦌) :
    x = (Bridge.coherentNatIso F G).inv.app (op ⦋0⦌) (Canon.mapSpace.ofHom (strictHom x)) := by
  rw [ofHom_strictHom]
  exact (ConcreteCategory.congr_hom
    (NatTrans.congr_app (Bridge.coherentNatIso F G).hom_inv_id (op ⦋0⦌)) x).symm

/-- The strict map of a theory of a natural map. -/
theorem strictHom_theoryOfHom {G : Local.Index 1 ⥤ SSet.{0}} (ψ : curves ⟶ G) :
    strictHom (theoryOfHom ψ) = ψ ≫ Canon.InjectiveReplacement.unit G :=
  Canon.mapSpace.ofHom_injective ((ofHom_strictHom _).trans
    (Iso.inv_hom_id_app_apply (Bridge.coherentNatIso curves G) _ _))

/-- **The image of the base, read in two directions**, is the pushed strict theory. -/
theorem rowTheories_exactBase (ρ : model C ⟶ Functor.uncurry.obj B)
    (φ : forgetLast ⋙ curves ⟶ model C) (r : CosliceTwo.doubleBase B ⟶ B') :
    (Colour.rowTheories (CosliceTwo.zeroRowUnit B ≫ rowCellsFunctor.map r)).app (op ⦋0⦌)
        (exactBase ρ φ) =
      (Bridge.coherentNatIso (forgetLast ⋙ curves) (Functor.uncurry.obj B')).inv.app (op ⦋0⦌)
        (Canon.mapSpace.ofHom (φ ≫ ρ ≫ Functor.uncurry.map (CosliceTwo.doubleUnit B ≫ r) ≫
          Canon.InjectiveReplacement.unit (Functor.uncurry.obj B'))) := by
  let g := CosliceTwo.zeroRowUnit B ≫ rowCellsFunctor.map r
  let η := CosliceTwo.doubleUnit B ≫ r
  have hg : baseUnit (rowCells B) ≫ g = rowCellsFunctor.map η :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (CosliceTwo.baseUnit_zeroRowUnit B)).trans (rowCellsFunctor.map_comp _ _).symm)
  let β : forgetLast ⋙ Functor.uncurry.obj (Codiagonal.obj (constantColumns (rowCells B))) ⟶
      Functor.uncurry.obj B' :=
    Functor.whiskerLeft forgetLast (Functor.uncurry.map g) ≫ Colour.rowDegeneracy B'
  refine (eq_inv_ofHom_strictHom _).trans (congrArg
    (fun t ↦ (Bridge.coherentNatIso _ _).inv.app (op ⦋0⦌) (Canon.mapSpace.ofHom t)) ?_)
  refine (strictHom_postcomp β _).trans ((congrArg (· ≫ _) (strictHom_reindex
    (F := curves) forgetLast (exactBase ρ φ))).trans ?_)
  rw [exactBase_eq, strictHom_theoryOfHom, Functor.whiskerLeft_comp]
  refine (congrArg (· ≫ _) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (Canon.InjectiveReplacement.whiskerLeft_unit_reindex forgetLast _)))).trans ?_
  refine ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Canon.InjectiveReplacement.unit_map β))).trans ?_
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _) ?_)
    ((Category.assoc (φ ≫ ρ) (Functor.uncurry.map η) _).trans (Category.assoc _ _ _)))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Colour.rowDegeneracy B') ?_).trans
    (whiskerLeft_rowsOf_rowDegeneracy ((φ ≫ ρ) ≫ Functor.uncurry.map η)))
  refine (Functor.whiskerLeft_comp _ _ _).symm.trans (congrArg (Functor.whiskerLeft forgetLast) ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Functor.uncurry.map_comp _ _).symm.trans
    (congrArg Functor.uncurry.map hg))).trans (rowsOf_map _ _))

end FusionFieldTheory.CircleValue
