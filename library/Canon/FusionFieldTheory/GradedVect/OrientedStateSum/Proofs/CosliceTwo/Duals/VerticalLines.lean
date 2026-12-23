import Canon.CobordismGeneral.Values.Proofs.Hom.FibreAdjointable
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.GridCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.Lines
import Canon.Lemmas.HigherCat.HoPullbackComplete

/-!
# The vertical lines of the décalages over grids

The vertical lines of the décalages of the powers by the grids `(k, 0)` form homotopy fibre
products of the shifted cells over the pairs of the cells they forget to, and they map to the
undercategories over the grids. The second factor is constant along the vertical lines, so every
edge lies in a homotopy fibre of the shifted cells, and with adjoints it is adjointable.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.decalageLines`, `linesToUnder`: the lines and their map.
* `FusionFieldTheory.CosliceTwo.isAdjointable_decalageLines`: their edges are adjointable.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.CosliceTwo

open Codiagonal (lineAt shiftLevels rowLevels colLevels decalageLeg unitLeg pointIndex)

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- The unit objects of the powers by the grids `(k, 0)`, constant along the vertical line. -/
def unitColumns : SimplicialObject (SimplicialObject SSet.{0}) :=
  (Functor.const SimplexCategoryᵒᵖ).obj ((sliceFunctor (0 : Fin 2) (zeroIndex 2)).op ⋙
    gridPower Z ⋙ (evaluation _ _).obj ((0 : ℕ) : SegalGamma) ⋙
      (evaluation _ _).obj (op pointIndex))

/-- The cells forgotten to, in pairs. -/
abbrev pairColumns : SimplicialObject (SimplicialObject SSet.{0}) :=
  gridColumns Z m (𝟭 _) ⊗ gridColumns Z m colLevels

/-- The shifted cells to what they forget to. -/
def shiftLegs : gridColumns Z m shiftLevels ⟶ pairColumns Z m where
  app n :=
    { app := fun k ↦ (decalageLeg ((gridPower Z).obj ((sliceFunctor 0 (zeroIndex 2)).op.obj k))).app
        ((lineAt m (sliceFunctor (1 : Fin 2) (zeroIndex 2))).obj n)
      naturality := fun _ _ ψ ↦ (NatTrans.congr_app (Codiagonal.decalageLeg_cellsOf
        ((gridPower Z).map ((sliceFunctor 0 (zeroIndex 2)).op.map ψ))) _).symm }
  naturality _ _ θ := NatTrans.ext (funext fun k ↦
    (decalageLeg ((gridPower Z).obj ((sliceFunctor 0 (zeroIndex 2)).op.obj k))).naturality
      ((lineAt m (sliceFunctor (1 : Fin 2) (zeroIndex 2))).map θ))

/-- The degenerate cells and the units to what they forget to. -/
def unitLegs : gridColumns Z m rowLevels ⊗ unitColumns Z ⟶ pairColumns Z m where
  app n :=
    { app := fun k ↦ (unitLeg ((gridPower Z).obj ((sliceFunctor 0 (zeroIndex 2)).op.obj k))).app
        ((lineAt m (sliceFunctor (1 : Fin 2) (zeroIndex 2))).obj n)
      naturality := fun _ _ ψ ↦ (NatTrans.congr_app (Codiagonal.unitLeg_cellsOf
        ((gridPower Z).map ((sliceFunctor 0 (zeroIndex 2)).op.map ψ))) _).symm }
  naturality _ _ θ := NatTrans.ext (funext fun k ↦
    (unitLeg ((gridPower Z).obj ((sliceFunctor 0 (zeroIndex 2)).op.obj k))).naturality
      ((lineAt m (sliceFunctor (1 : Fin 2) (zeroIndex 2))).map θ))

/-- **The vertical lines of the décalages over the grids `(k, 0)`.** -/
abbrev decalageLines : SimplicialObject (SimplicialObject SSet.{0}) :=
  hoPullbackRows (shiftLegs Z m) (unitLegs Z m)

/-- The maps of the lines are those of the vertical lines of the décalages. -/
theorem decalageLines_map {n n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n') (k : SimplexCategoryᵒᵖ) :
    ((decalageLines Z m).map θ).app k =
      (((Codiagonal.decalage ((gridPower Z).obj ((sliceFunctor 0 (zeroIndex 2)).op.obj k))).obj
        (m : SegalGamma)).slice 1 (zeroIndex 2)).map θ :=
  rfl

/-- The maps of the undercategories over grids in their first index. -/
theorem underLevels_map {n n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n') (k : SimplexCategoryᵒᵖ) :
    ((lineCells (underLevels Z) (m : SegalGamma) 0).map θ).app k =
      (Codiagonal.total (Codiagonal.decalage
        ((gridPower Z).obj ((sliceFunctor 0 (zeroIndex 2)).op.obj k))) m).map θ :=
  rfl

/-- The vertical line of a décalage, on the pairs of its two factors. -/
def decalageLine (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (n : SimplexCategoryᵒᵖ) :
    HigherCat.hoPullback
        ((decalageLeg C).app ((lineAt m (sliceFunctor (1 : Fin 2) (zeroIndex 2))).obj n))
        ((unitLeg C).app ((lineAt m (sliceFunctor (1 : Fin 2) (zeroIndex 2))).obj n)) ⟶
      (Codiagonal.total (Codiagonal.decalage C) m).obj n :=
  (strictLine (Codiagonal.decalage C) m).app n

/-- The vertical line at one place and one grid. -/
def linesToUnderApp (n k : SimplexCategoryᵒᵖ) :
    ((decalageLines Z m).obj n).obj k ⟶
      ((lineCells (underLevels Z) (m : SegalGamma) 0).obj n).obj k :=
  decalageLine m ((gridPower Z).obj ((sliceFunctor 0 (zeroIndex 2)).op.obj k)) n

/-- The vertical lines are natural in the grid. -/
theorem linesToUnderApp_grid (n : SimplexCategoryᵒᵖ) {k k' : SimplexCategoryᵒᵖ} (ψ : k ⟶ k') :
    ((decalageLines Z m).obj n).map ψ ≫ linesToUnderApp Z m n k' = linesToUnderApp Z m n k ≫
      ((lineCells (underLevels Z) (m : SegalGamma) 0).obj n).map ψ :=
  strictLine_naturality (Codiagonal.decalageMap
    ((gridPower Z).map ((sliceFunctor 0 (zeroIndex 2)).op.map ψ))) m n.unop

/-- The vertical lines are natural in the place. -/
theorem linesToUnderApp_line {n n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n') (k : SimplexCategoryᵒᵖ) :
    ((decalageLines Z m).map θ).app k ≫ linesToUnderApp Z m n' k = linesToUnderApp Z m n k ≫
      ((lineCells (underLevels Z) (m : SegalGamma) 0).map θ).app k := by
  rw [decalageLines_map, underLevels_map]
  exact (strictLine _ m).naturality θ

/-- The vertical lines in the undercategories over the grids. -/
def linesToUnder : decalageLines Z m ⟶ lineCells (underLevels Z) (m : SegalGamma) 0 where
  app n := { app := linesToUnderApp Z m n, naturality := fun _ _ ψ ↦ linesToUnderApp_grid Z m n ψ }
  naturality _ _ θ := NatTrans.ext (funext fun k ↦ linesToUnderApp_line Z m θ k)

section Adjointable

variable {Z} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ hZ' in
/-- The rows of the moved cells are complete: they are lines of grids. -/
theorem isCompleteSegalSpace_gridColumns (K : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory))
    (n : SimplexCategoryᵒᵖ) : IsCompleteSegalSpace ((gridColumns Z m K).obj n) :=
  (isCompleteSegalSpace_gridLine m (K.obj ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj n.unop))
    hZ hZ' 0 (zeroIndex 2)).of_iso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
        (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The columns of the moved cells are lines of the powers by grids. -/
def gridColumnsIso (K : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory))
    (k : SimplexCategoryᵒᵖ) :
    lineAt m (sliceFunctor (1 : Fin 2) (zeroIndex 2)) ⋙
        Codiagonal.cellsAt ((gridPower Z).obj ((sliceFunctor 0 (zeroIndex 2)).op.obj k)) K ≅
      gridColumns Z m K ⋙ (evaluation _ _).obj k :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
    (Category.comp_id _).trans (Category.id_comp _).symm

include hZ hZ' in
/-- The columns of the shifted cells are Segal spaces. -/
theorem isSegalSpace_shiftColumns (k : SimplexCategoryᵒᵖ) :
    IsSegalSpace (gridColumns Z m shiftLevels ⋙ (evaluation _ _).obj k) :=
  (((isTarget_gridPower hZ hZ' _).segal m 1 _).of_iso
    (Codiagonal.cellsLineIso m _ (Codiagonal.shiftColIso (zeroIndex 2)))).of_iso
      (gridColumnsIso m shiftLevels k)

include hZ hZ' in
/-- The columns of the pairs are Segal spaces. -/
theorem isSegalSpace_pairColumns (k : SimplexCategoryᵒᵖ) :
    IsSegalSpace (pairColumns Z m ⋙ (evaluation _ _).obj k) := by
  have hC := isTarget_gridPower hZ hZ' ((sliceFunctor 0 (zeroIndex 2)).op.obj k)
  exact (HigherCat.Bridge.isSegalSpace_tensor
    (((hC.segal m 1 _).of_iso (Codiagonal.cellsLineIso m _ (Functor.rightUnitor _))).of_iso
      (gridColumnsIso m (𝟭 _) k))
    (((hC.segal m 1 _).of_iso (Codiagonal.cellsLineIso m _
      (Codiagonal.colColIso (zeroIndex 2)))).of_iso (gridColumnsIso m colLevels k))).of_iso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
        (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The second factor is constant along the vertical line at the first level. -/
theorem unitFactor_map (θ : (op ⦋1⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋1⦌) (k : SimplexCategoryᵒᵖ) :
    ((gridColumns Z m rowLevels ⊗ unitColumns Z).map θ).app k = 𝟙 _ := by
  have h : rowLevels.map ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).map θ.unop) = 𝟙 _ :=
    Codiagonal.entries_ext rfl (SimplexCategory.isTerminalZero.hom_ext _ _)
  change (((gridPower Z).obj _).map (𝟙 _)).app _ ≫ (((gridPower Z).obj _).obj _).map
    (rowLevels.map ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).map θ.unop)).op ⊗ₘ 𝟙 _ = _
  rw [h, op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp]
  exact MonoidalCategory.id_tensorHom_id _ _

/-- Degenerate points are natural. -/
theorem pointRows_comp {W W' : SimplicialObject (SimplicialObject SSet.{0})} (φ : W ⟶ W')
    (x : levelPoint W 0) : pointRows x ≫ φ = pointRows (mapPoint φ x) := by
  refine NatTrans.ext (funext fun a ↦ (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (φ.naturality _)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (NatTrans.ext (funext fun b ↦ ?_))))))
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((φ.app (op ⦋0⦌)).naturality _)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (SSet.const_comp _ _))))

include hZ hZ' in
/-- **With adjoints the edges of the vertical lines of the décalages are adjointable.** -/
theorem isAdjointable_decalageLines (hd : HasDuals (Bridge.ofGammaSpace Z))
    (g : levelPoint (decalageLines Z 1) 1) : IsAdjointable (decalageLines Z 1) g := by
  let P := gridColumns Z 1 rowLevels ⊗ unitColumns Z
  let F := ((shiftLegs Z 1).app (op ⦋1⦌)).app (op ⦋0⦌)
  let G := ((unitLegs Z 1).app (op ⦋1⦌)).app (op ⦋0⦌)
  let d : Δ[0] ⟶ hoPullback F G := SSet.const g
  let p : levelPoint P 1 := (hoPullback.snd F G).app (op ⦋0⦌) g
  let p₀ : levelPoint P 0 := levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) p
  let y := mapPoint (unitLegs Z 1) p₀
  have hp : levelMap (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) p₀ = p :=
    (IsPinned.levelMap_levelMap rfl p).trans (ConcreteCategory.congr_hom (NatTrans.congr_app
      (unitFactor_map 1 (Quiver.Hom.op
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) (op ⦋0⦌)) (op ⦋0⦌)) p)
  let ι : pairFibre (shiftLegs Z 1) y ⟶ decalageLines Z 1 :=
    hoPullbackRows.map (𝟙 _) (pointRows p₀) (𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans ((Category.comp_id _).trans (pointRows_comp _ p₀).symm))
  let T := ((pointRows y ≫ 𝟙 (pairColumns Z 1)).app (op ⦋1⦌)).app (op ⦋0⦌)
  let pt := ((pointRows p₀).app (op ⦋1⦌)).app (op ⦋0⦌)
  have hpt : pt = SSet.const p := SSet.yonedaEquiv.injective
    ((basePoint_app_zero p₀ 1 _).trans (hp.trans (SSet.yonedaEquiv_const p).symm))
  have hT : T = pt ≫ G :=
    NatTrans.congr_app (NatTrans.congr_app ((Category.comp_id _).trans
      (pointRows_comp (unitLegs Z 1) p₀).symm) (op ⦋1⦌)) (op ⦋0⦌)
  have hq : d ≫ hoPullback.snd F G = pt := (SSet.const_comp _ _).trans hpt.symm
  let g' : Δ[0] ⟶ hoPullback F T := hoPullback.mk (d ≫ hoPullback.fst F G) (𝟙 _)
    (d ≫ hoPullback.path F G)
    (by rw [Category.assoc, hoPullback.condition₀, Category.assoc])
    (by rw [Category.id_comp, hT, ← hq, Category.assoc, hoPullback.condition₁, Category.assoc])
  let e := SSet.yonedaEquiv g'
  have hY := fun a ↦ isCompleteSegalSpace_gridColumns 1 hZ hZ' shiftLevels a
  have hX := fun a ↦ HigherCat.isCompleteSegalSpace_tensor
    (isCompleteSegalSpace_gridColumns 1 hZ hZ' (𝟭 _) a)
    (isCompleteSegalSpace_gridColumns 1 hZ hZ' colLevels a)
  have h₁ : F ≫ 𝟙 _ = 𝟙 _ ≫ F := (Category.comp_id _).trans (Category.id_comp _).symm
  have h₂ : T ≫ 𝟙 _ = pt ≫ G := (Category.comp_id _).trans hT
  have hι : (ι.app (op ⦋1⦌)).app (op ⦋0⦌) =
      hoPullback.map (f := F) (g := T) (f' := F) (g' := G) (𝟙 _) pt (𝟙 _) h₁ h₂ := rfl
  have he : mapPoint ι e = g := by
    have h : g' ≫ hoPullback.map (f := F) (g := T) (f' := F) (g' := G) (𝟙 _) pt (𝟙 _) h₁ h₂ =
        d := by
      refine hoPullback.hom_ext ?_ ?_ ?_
      · rw [Category.assoc, hoPullback.map_fst, Category.comp_id, hoPullback.mk_fst]
      · rw [Category.assoc, hoPullback.map_snd, ← Category.assoc, hoPullback.mk_snd,
          Category.id_comp, hq]
      · rw [Category.assoc, hoPullback.map_path, CategoryTheory.Functor.map_id, Category.comp_id,
          hoPullback.mk_path]
    rw [← hι] at h
    exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv h).trans
      (SSet.yonedaEquiv_const _))
  rw [← he]
  exact (CobordismGeneral.Values.isAdjointable_pairFibre y hX (isSegalSpace_pairColumns 1 hZ hZ')
    hY (isSegalSpace_shiftColumns 1 hZ hZ')
    (fun f ↦ isAdjointable_gridColumns hZ hd f) e).map ι

end Adjointable

end FusionFieldTheory.CosliceTwo
