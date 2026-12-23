/-
Morphisms of labels over squares carrying units and counits in the model.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CounitSplit
import Canon.FusionFieldTheory.Framed.Proofs.Converse.EdgeClasses
import Canon.FusionFieldTheory.Proofs.Extension.ModelTransfer
import Canon.TensorCat.TC.Presentation

/-!
# Morphisms of labels over unit and counit squares

The square of an arrow of labels of a circle is its image in the squares of the target.  When the
target has duals and the image of that square in the model is in the component of a square
carrying a counit, the morphism followed by an isomorphism to the identity is, whiskered by its
source, a split epimorphism of loops; dually for a unit and a split monomorphism.

## Main definitions

* `FusionFieldTheory.Handles.arrowSquare`: the square of an arrow between 1-morphisms.

## Main results

* `FusionFieldTheory.Handles.mapπ₀_pinnedι_arrFunctor_map`: the square under the cell of an arrow.
* `FusionFieldTheory.Handles.isSplitEpi_labelLoop_of_counitSquare`,
  `FusionFieldTheory.Handles.isSplitMono_labelLoop_of_unitSquare`: **the splittings.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherCat.Bridge (pinnedι levelPoint mapPoint cellsMap pinned pinnedMap_comp_pinnedι)
open CobordismLow.DimensionTwo.DualPart CobordismGeneral.Values
open FusionFieldTheory.Dualizable
open TensorCat.TCPresentation (homSpaceArrow)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

/-- A split epimorphism after a fully faithful pseudofunctor is one before it. -/
theorem isSplitEpi_of_map_whiskerRight {T T' : Type*} [Bicategory T] [Bicategory T']
    (F : Pseudofunctor T T') {a : T} [(F.mapFunctor a a).Full] [(F.mapFunctor a a).Faithful]
    {R I J : a ⟶ a} (φ : R ⟶ I) (η : I ≅ J) (k : J ≅ 𝟙 a)
    (h : IsSplitEpi ((F.map₂ φ ≫
      (F.map₂Iso (η ≪≫ k) ≪≫ F.mapId a).hom) ▷ F.map R)) :
    IsSplitEpi ((φ ≫ η.hom) ▷ R) := by
  have key : F.map₂ ((φ ≫ η.hom) ▷ R) = (F.mapComp R R).hom ≫
      ((F.map₂ φ ≫ (F.map₂Iso (η ≪≫ k) ≪≫ F.mapId a).hom) ▷ F.map R) ≫
        ((F.mapId a).inv ≫ F.map₂ k.inv) ▷ F.map R ≫ (F.mapComp J R).inv := by
    rw [F.map₂_whisker_right, ← Bicategory.comp_whiskerRight_assoc]
    refine congrArg (fun t => (F.mapComp R R).hom ≫ t ▷ F.map R ≫ (F.mapComp J R).inv) ?_
    rw [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc, ← F.map₂_comp, Iso.trans_hom, Category.assoc, k.hom_inv_id,
      Category.comp_id, ← F.map₂_comp]
  have : IsSplitEpi (F.map₂ ((φ ≫ η.hom) ▷ R)) := by
    rw [key]
    have : IsIso (F.map₂ k.inv) := (F.map₂Iso k).isIso_inv
    infer_instance
  obtain ⟨⟨r, hr⟩⟩ := this.exists_splitEpi
  exact IsSplitEpi.mk' ⟨(F.mapFunctor a a).preimage r, (F.mapFunctor a a).map_injective
    ((F.map₂_comp _ _).trans ((congrArg (fun t => t ≫ F.map₂ ((φ ≫ η.hom) ▷ R))
      ((F.mapFunctor a a).map_preimage r)).trans (hr.trans (F.map₂_id _).symm)))⟩

/-- A split monomorphism after a fully faithful pseudofunctor is one before it. -/
theorem isSplitMono_of_map_whiskerRight {T T' : Type*} [Bicategory T] [Bicategory T']
    (F : Pseudofunctor T T') {a : T} [(F.mapFunctor a a).Full] [(F.mapFunctor a a).Faithful]
    {R I J : a ⟶ a} (φ : I ⟶ R) (η : J ≅ I) (k : 𝟙 a ≅ J)
    (h : IsSplitMono ((((F.mapId a).symm ≪≫ F.map₂Iso (k ≪≫ η)).hom ≫
      F.map₂ φ) ▷ F.map R)) :
    IsSplitMono ((η.hom ≫ φ) ▷ R) := by
  have key : F.map₂ ((η.hom ≫ φ) ▷ R) = (F.mapComp J R).hom ≫
      (F.map₂ k.inv ≫ (F.mapId a).hom) ▷ F.map R ≫
      ((((F.mapId a).symm ≪≫ F.map₂Iso (k ≪≫ η)).hom ≫ F.map₂ φ) ▷ F.map R) ≫
        (F.mapComp R R).inv := by
    rw [F.map₂_whisker_right, ← Bicategory.comp_whiskerRight_assoc]
    refine congrArg (fun t => (F.mapComp J R).hom ≫ t ▷ F.map R ≫ (F.mapComp R R).inv) ?_
    rw [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc, ← F.map₂_comp_assoc, Iso.trans_hom, k.inv_hom_id_assoc,
      ← F.map₂_comp]
  have : IsSplitMono (F.map₂ ((η.hom ≫ φ) ▷ R)) := by
    rw [key]
    have : IsIso (F.map₂ k.inv) := (F.map₂Iso k).isIso_inv
    infer_instance
  obtain ⟨⟨r, hr⟩⟩ := this.exists_splitMono
  exact IsSplitMono.mk' ⟨(F.mapFunctor a a).preimage r, (F.mapFunctor a a).map_injective
    ((F.map₂_comp _ _).trans ((congrArg (fun t => F.map₂ ((η.hom ≫ φ) ▷ R) ≫ t)
      ((F.mapFunctor a a).map_preimage r)).trans (hr.trans (F.map₂_id _).symm)))⟩

section Square

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)}

/-- The square of an arrow between 1-morphisms. -/
def arrowSquare {a b : X.Obj} {x y : (X.homSpace a b).Obj}
    (f : ((X.homSpace a b).homSpace x y).Obj) :
    (((X.cells 1).obj (op ⦋1⦌)).obj (op ⦋1⦌)) _⦋0⦌ :=
  let f' : (mapSpace (X.homSpace a b).zeroSlice ((X.homSpace a b).objZero x)
    ((X.homSpace a b).objZero y)) _⦋0⦌ := f
  (hoPullback.fst _ _ ≫ (placeInv X (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
    ((hoPullback.fst _ _).app (op ⦋0⦌) f' :)

/-- The cell of an arrow lies over its square. -/
theorem mapπ₀_pinnedι_arrFunctor_map (hX : IsCompleteNFoldSegal X) {a b : X.Obj}
    {x y : (X.homSpace a b).Obj} (f : ((X.homSpace a b).homSpace x y).Obj) :
    SSet.mapπ₀ (((pinnedι (X.cells 1)).app (op ⦋1⦌)).app (op ⦋1⦌))
      (HoPoint.arrow (p := MarkedArr.point ((arrFunctor hX a b).obj (hoCat.mk x)))
        (q := MarkedArr.point ((arrFunctor hX a b).obj (hoCat.mk y)))
        ((arrFunctor hX a b).map (hoCat.homMk f))).edgeClass =
      SSet.π₀.mk (arrowSquare f) := by
  have h : HoPoint.arrow ((edgeFunctor hX a b).map (hoCat.homMk f)) =
      (zeroArrow f).map (pairPins X a b) :=
    (HoPoint.arrow_map (pairPins X a b) _).trans
      (congrArg (fun u => HoArrow.map (pairPins X a b) u) (arrow_zeroFunctor_map_homMk _ f))
  refine (congrArg (fun u => SSet.mapπ₀ _ (HoArrow.edgeClass u)) h).trans ?_
  rw [edgeClass_map]
  refine (congrArg (fun c => SSet.mapπ₀ _ (SSet.mapπ₀ _ c)) (SSet.mapπ₀_mk _ f)).trans ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  exact congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
    (pinnedι_pairPins X a b (op ⦋1⦌)) (op ⦋0⦌)) _)

end Square

section Model

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The cell of an image is over the image of the square. -/
theorem mapπ₀_pinnedι_targetCell (hC : IsSymmetricMonoidalComplete C)
    {C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC' : IsSymmetricMonoidalComplete C')
    (F : C ⟶ C') {m : SegalGamma} {a b : LabelBicat hC m} {p q : a ⟶ b} (φ : p ⟶ q)
    {U : (((C.obj m).cells 1).obj (op ⦋1⦌)).obj (op ⦋1⦌) _⦋0⦌}
    (h : SSet.mapπ₀ (((pinnedι ((C.obj m).cells 1)).app (op ⦋1⦌)).app (op ⦋1⦌))
      (HoPoint.arrow (p := p.point) (q := q.point) φ).edgeClass = SSet.π₀.mk U) :
    SSet.mapπ₀ (((pinnedι ((C'.obj m).cells 1)).app (op ⦋1⦌)).app (op ⦋1⦌))
      (HoPoint.arrow (p := ((Extension.targetMap hC hC' F m).map p).point)
        (q := ((Extension.targetMap hC hC' F m).map q).point)
        ((Extension.targetMap hC hC' F m).map₂ φ)).edgeClass =
      SSet.π₀.mk ((((cellsMap 1 (F.app m)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) U) := by
  let M := Extension.targetMarkMap hC hC' F m
  have e : HoPoint.arrow (p := (M.arr p).point) (q := (M.arr q).point) (M.cell φ) =
      (HoPoint.arrow (p := p.point) (q := q.point) φ).map (M.space.app (op ⦋1⦌)) :=
    (isMarked_label hC m).isPinned.arrow_mapCell _ _ φ
  refine (congrArg (fun u => SSet.mapπ₀ _ (HoArrow.edgeClass u)) e).trans ?_
  rw [edgeClass_map]
  obtain ⟨w, hw⟩ := SSet.π₀.mk_surjective (HoPoint.arrow (p := p.point) (q := q.point) φ).edgeClass
  rw [← hw, SSet.mapπ₀_mk] at h
  rw [← hw, SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine Eq.trans (congrArg SSet.π₀.mk ?_)
    ((SSet.mapπ₀_mk (((cellsMap 1 (F.app m)).app (op ⦋1⦌)).app (op ⦋1⦌)) _).symm.trans
      ((congrArg _ h).trans (SSet.mapπ₀_mk _ U)))
  exact congrArg (fun k => ((k.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) w)
    (pinnedMap_comp_pinnedι (cellsMap 1 (F.app m)))

end Model

/-- The comparison with the model on the cells of a circle. -/
abbrev toModelCells (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    (C.obj (1 : ℕ)).cells 1 ⟶ diagramCells (CobordismLow.Local.model C) :=
  cellsMap 1 ((Extension.toModel C).app (1 : ℕ))

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
  (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C) (e : (C.obj (0 : ℕ)).Obj)
  {x y : (homSpace (n := 0 + 1) (C.obj (1 : ℕ)) (gammaBase C e (1 : ℕ))
    (gammaBase C e (1 : ℕ))).Obj}
  (f : (homSpace (n := 0) (homSpace (n := 0 + 1) (C.obj (1 : ℕ)) (gammaBase C e (1 : ℕ))
    (gammaBase C e (1 : ℕ))) x y).Obj)

/-- The image in the model of the square of an arrow of labels. -/
abbrev modelSquareOfLabel :=
  (((toModelCells C).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
    (show (((C.obj (1 : ℕ)).cells 1).obj (op ⦋1⦌)).obj (op ⦋1⦌) _⦋0⦌ from arrowSquare f)

include hd in
/-- **A morphism of labels over a counit square, whiskered by its source, splits.** -/
theorem isSplitEpi_labelLoop_of_counitSquare
    (i : hoCat.mk y ≅ hoCat.mk ((C.obj (1 : ℕ)).idHom (gammaBase C e (1 : ℕ))))
    {U : (((diagramCells (CobordismLow.Local.model C)) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    {z : levelPoint (diagramCells (CobordismLow.Local.model C)) 2}
    (hU : IsCounitSquare
      (isSegalSpace_cells_row (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))
      (isSegalSpace_cells_column (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC)
        (1 : ℕ)) U z)
    (h : SSet.π₀.mk (modelSquareOfLabel e f) = SSet.π₀.mk U) :
    IsSplitEpi ((labelLoop (n := 0) e hC.2).map
        (X := hoCat.mk x) (Y := hoCat.mk ((C.obj (1 : ℕ)).idHom (gammaBase C e (1 : ℕ))))
        (hoCat.homMk f ≫ i.hom) ▷ (labelLoop (n := 0) e hC.2).obj (hoCat.mk x)) := by
  let hM := CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC
  let E := labelLoop (n := 0) e hC.2
  let T := Extension.targetMap hC hM (Extension.toModel C) (1 : ℕ)
  have := Extension.isEquivalence_mapFunctor_toModel (hC := hC) (hM := hM) (k := (1 : ℕ))
  let φ : E.obj (hoCat.mk x) ⟶ E.obj (hoCat.mk y) := E.map (hoCat.homMk f)
  let j : E.obj (hoCat.mk y) ≅ 𝟙 _ := E.mapIso i ≪≫ arrIdIso (n := 0) (hC.2 (1 : ℕ)) _
  have h₁ : SSet.mapπ₀ (((pinnedι (diagramCells (CobordismLow.Local.model C))).app
      (op ⦋1⦌)).app (op ⦋1⦌)) (HoPoint.arrow (p := (T.map (E.obj (hoCat.mk x))).point)
        (q := (T.map (E.obj (hoCat.mk y))).point) (T.map₂ φ)).edgeClass = SSet.π₀.mk U :=
    (mapπ₀_pinnedι_targetCell hC hM (Extension.toModel C) φ
      (mapπ₀_pinnedι_arrFunctor_map (n := 0) (hC.2 (1 : ℕ)) f)).trans h
  have hsplit := isSplitEpi_whiskerRight_of_counitSquare
    (fun l ↦ rlp_map_column (CobordismLow.Local.isInjectivelyFibrant_model
      (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC)) hM (m := 1) _
        fun s t _ ↦ Subsingleton.elim (α := Fin 1) s t)
    (CobordismLow.DimensionTwo.DualPart.isCompleteSegalSpace_cells_row hM (1 : ℕ) (op ⦋2⦌))
    (isAdjointable_model hC hd) hU (T.map₂ φ) (T.map₂Iso j ≪≫ T.mapId _) h₁
  rw [E.map_comp]
  exact isSplitEpi_of_map_whiskerRight T φ (E.mapIso i) (arrIdIso (n := 0) (hC.2 (1 : ℕ)) _) hsplit

include hd in
/-- **A morphism of labels over a unit square, whiskered by its target, splits.** -/
theorem isSplitMono_labelLoop_of_unitSquare
    (i : hoCat.mk ((C.obj (1 : ℕ)).idHom (gammaBase C e (1 : ℕ))) ≅ hoCat.mk x)
    {U : (((diagramCells (CobordismLow.Local.model C)) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    {z : levelPoint (diagramCells (CobordismLow.Local.model C)) 2}
    (hU : IsUnitSquare
      (isSegalSpace_cells_row (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))
      (isSegalSpace_cells_column (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC)
        (1 : ℕ)) U z)
    (h : SSet.π₀.mk (modelSquareOfLabel e f) = SSet.π₀.mk U) :
    IsSplitMono ((labelLoop (n := 0) e hC.2).map
        (X := hoCat.mk ((C.obj (1 : ℕ)).idHom (gammaBase C e (1 : ℕ)))) (Y := hoCat.mk y)
        (i.hom ≫ (hoCat.homMk f :)) ▷ (labelLoop (n := 0) e hC.2).obj (hoCat.mk y)) := by
  let hM := CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC
  let E := labelLoop (n := 0) e hC.2
  let T := Extension.targetMap hC hM (Extension.toModel C) (1 : ℕ)
  have := Extension.isEquivalence_mapFunctor_toModel (hC := hC) (hM := hM) (k := (1 : ℕ))
  let φ : E.obj (hoCat.mk x) ⟶ E.obj (hoCat.mk y) := E.map (hoCat.homMk f)
  let j : 𝟙 _ ≅ E.obj (hoCat.mk x) := (arrIdIso (n := 0) (hC.2 (1 : ℕ)) _).symm ≪≫ E.mapIso i
  have h₁ : SSet.mapπ₀ (((pinnedι (diagramCells (CobordismLow.Local.model C))).app
      (op ⦋1⦌)).app (op ⦋1⦌)) (HoPoint.arrow (p := (T.map (E.obj (hoCat.mk x))).point)
        (q := (T.map (E.obj (hoCat.mk y))).point) (T.map₂ φ)).edgeClass = SSet.π₀.mk U :=
    (mapπ₀_pinnedι_targetCell hC hM (Extension.toModel C) φ
      (mapπ₀_pinnedι_arrFunctor_map (n := 0) (hC.2 (1 : ℕ)) f)).trans h
  have hsplit := isSplitMono_whiskerRight_of_unitSquare
    (fun l ↦ rlp_map_column (CobordismLow.Local.isInjectivelyFibrant_model
      (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC)) hM (m := 1) _
        fun s t _ ↦ Subsingleton.elim (α := Fin 1) s t)
    (CobordismLow.DimensionTwo.DualPart.isCompleteSegalSpace_cells_row hM (1 : ℕ) (op ⦋1⦌))
    (CobordismLow.DimensionTwo.DualPart.isCompleteSegalSpace_cells_row hM (1 : ℕ) (op ⦋2⦌))
    (isAdjointable_model hC hd) hU (T.map₂ φ) ((T.mapId _).symm ≪≫ T.map₂Iso j) h₁
  rw [E.map_comp]
  exact isSplitMono_of_map_whiskerRight T φ (E.mapIso i)
    (arrIdIso (n := 0) (hC.2 (1 : ℕ)) _).symm hsplit

end FusionFieldTheory.Handles
