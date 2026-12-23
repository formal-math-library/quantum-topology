import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Tensor
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.EdgePaths
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.HomBridge
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.UnderComplete
import Canon.Lemmas.CobordismLow.DimensionOne.BarArrows
import Canon.FusionFieldTheory.Proofs.LaxCoslice.PinnedDecalage

/-!
# The category under the unit in the undercategory

For a functor `C` from Segal's category to bisimplicial spaces and a point of the cells of the
zero label, the décalage of the pinned cells at each label maps to the cells of the décalage at
the unit, naturally in the label, and its diagonal to the total simplicial space.

## Main definitions and results

* `FusionFieldTheory.Codiagonal.unitPoint e r`: the unit point at a label, natural in the label.
* `FusionFieldTheory.Codiagonal.coneCells e r`: the map to the cells of the décalage.
* `FusionFieldTheory.Codiagonal.diagonalTotal`: the diagonal in the total simplicial space.
* `FusionFieldTheory.Codiagonal.realiseUnder`: the category under the unit at a label in the
  homotopy category of the undercategory, with `realiseUnder_natural`.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.Bridge CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (Index IsTarget)

noncomputable section

namespace FusionFieldTheory.Codiagonal

open MarkedDecalage PinnedDecalage
open Dualizable (levelsMap zeroFunctor zeroArrow zeroArrow_objMap arrow_zeroFunctor_map_homMk)
open CobordismLow.DualLink (bijective_objZero)

/-- The index of the cells `(a, q)`. -/
abbrev cellPlace (a q : SimplexCategory) : Fin 2 → SimplexCategory :=
  (cellIndexFunctor 1 2).obj (a, q)

/-- A map of indices of cells from its two entries. -/
def entriesHom {k k' : Fin 2 → SimplexCategory} (f : k 0 ⟶ k' 0) (g : k 1 ⟶ k' 1) :
    k ⟶ k' :=
  Fin.cases (motive := fun j => k j ⟶ k' j) f (Fin.cases g fun j => j.elim0)

/-- Maps of indices of cells with equal entries are equal. -/
theorem entries_ext {k k' : Fin 2 → SimplexCategory} {f g : k ⟶ k'} (h₀ : f 0 = g 0)
    (h₁ : f 1 = g 1) : f = g :=
  funext (Fin.cases h₀ (Fin.cases h₁ fun j => j.elim0))

/-- A commuting square of indices gives one of levels. -/
theorem levels_sq {X : NUpleSimplicialSpace.{0} 2} {k k₁ k₂ k' : Fin 2 → SimplexCategory}
    {f : k₁ ⟶ k} {g : k' ⟶ k₁} {h : k₂ ⟶ k} {i : k' ⟶ k₂} (e₀ : g 0 ≫ f 0 = i 0 ≫ h 0)
    (e₁ : g 1 ≫ f 1 = i 1 ≫ h 1) : X.map f.op ≫ X.map g.op = X.map h.op ≫ X.map i.op := by
  rw [← X.map_comp, ← X.map_comp]
  exact congrArg X.map (Quiver.Hom.unop_inj (entries_ext e₀ e₁))

/-- A map of bisimplicial spaces from its levels. -/
def ofLevels {X Y : SimplicialObject (SimplicialObject SSet.{0})}
    (φ : ∀ a q : SimplexCategory, (X.obj (op a)).obj (op q) ⟶ (Y.obj (op a)).obj (op q))
    (h₁ : ∀ {a a' q : SimplexCategory} (θ : a' ⟶ a),
      (X.map θ.op).app (op q) ≫ φ a' q = φ a q ≫ (Y.map θ.op).app (op q))
    (h₂ : ∀ {a q q' : SimplexCategory} (ψ : q' ⟶ q),
      (X.obj (op a)).map ψ.op ≫ φ a q' = φ a q ≫ (Y.obj (op a)).map ψ.op) : X ⟶ Y where
  app a :=
    { app := fun q => φ a.unop q.unop
      naturality := fun _ _ ψ => h₂ ψ.unop }
  naturality _ _ θ := NatTrans.ext (funext fun _ => h₁ θ.unop)

/-- Maps given by levels commute with maps of bisimplicial spaces when their levels do. -/
theorem ofLevels_comm {X Y X' Y' : SimplicialObject (SimplicialObject SSet.{0})}
    {φ : ∀ a q : SimplexCategory, (X.obj (op a)).obj (op q) ⟶ (Y.obj (op a)).obj (op q)}
    {φ' : ∀ a q : SimplexCategory, (X'.obj (op a)).obj (op q) ⟶ (Y'.obj (op a)).obj (op q)}
    {h₁ h₂} {h₁' h₂'} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : ∀ a q : SimplexCategory, (f.app (op a)).app (op q) ≫ φ' a q =
      φ a q ≫ (g.app (op a)).app (op q)) :
    f ≫ ofLevels φ' h₁' h₂' = ofLevels φ h₁ h₂ ≫ g :=
  NatTrans.ext (funext fun a => NatTrans.ext (funext fun q => h a.unop q.unop))

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)

/-- The maps of moved cells in a fixed label. -/
theorem cellsAt_map_levels (K : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory))
    (r : SegalGamma) {k k' : Fin 2 → SimplexCategory} (f : k' ⟶ k) :
    (cellsAt C K).map (X := (r, op k)) (Y := (r, op k')) (𝟙 r, f.op) =
      (C.obj r).map (K.map f).op := by
  change (C.map (𝟙 r)).app _ ≫ _ = _
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  rfl

/-- The maps of moved cells of a map of labels. -/
theorem cellsAt_map_label (K : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory))
    {r r' : SegalGamma} (g : r ⟶ r') (k : Fin 2 → SimplexCategory) :
    (cellsAt C K).map (X := (r, op k)) (Y := (r', op k)) (g, 𝟙 _) =
      (C.map g).app (op (K.obj k)) := by
  change (C.map g).app _ ≫ (C.obj r').map (K.map (𝟙 k)).op = _
  rw [K.map_id, op_id, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- The unit point at a label, of a point of the cells of the zero label. -/
def unitPoint (e : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌) (r : SegalGamma) :
    levelPoint ((C.obj r).cells 1) 0 :=
  ((C.map (SegalGamma.unitHom r)).app (op pointIndex) ≫ (C.obj r).map
    (entriesHom (k := cellPlace ⦋0⦌ ⦋0⦌) (k' := pointIndex) (𝟙 _) (𝟙 _)).op).app (op ⦋0⦌) e

variable {C} (e : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌)

/-- The unit points are natural. -/
theorem mapPoint_unitPoint {r r' : SegalGamma} (g : r ⟶ r') :
    mapPoint (HigherCat.Bridge.cellsMap 1 (C.map g)) (unitPoint C e r) = unitPoint C e r' := by
  have h : ((C.map (SegalGamma.unitHom r)).app (op pointIndex) ≫ (C.obj r).map
      (entriesHom (k := cellPlace ⦋0⦌ ⦋0⦌) (k' := pointIndex) (𝟙 _) (𝟙 _)).op) ≫
        (C.map g).app (op (cellPlace ⦋0⦌ ⦋0⦌)) =
      (C.map (SegalGamma.unitHom r')).app (op pointIndex) ≫ (C.obj r').map
        (entriesHom (k := cellPlace ⦋0⦌ ⦋0⦌) (k' := pointIndex) (𝟙 _) (𝟙 _)).op := by
    rw [Category.assoc, (C.map g).naturality, ← Category.assoc, ← NatTrans.comp_app, ← C.map_comp,
      SegalGamma.hom_zero_ext (SegalGamma.unitHom r ≫ g) (SegalGamma.unitHom r')]
  exact congrArg (fun t => t.app (op ⦋0⦌) e) h

variable (C) (r : SegalGamma) (a q : SimplexCategory)

/-- The shifted cells are the moved cells. -/
def shiftCell :
    (C.obj r).obj (op (cellPlace ⦋a.len + 1⦌ q)) ⟶
      (cellsAt C shiftLevels).obj (r, op (cellPlace a q)) :=
  (C.obj r).map (entriesHom (k := shiftLevels.obj (cellPlace a q))
    (k' := cellPlace ⦋a.len + 1⦌ q) (𝟙 _) (𝟙 _)).op

/-- The degenerate cells are the cells of the first row. -/
def rowCell :
    (C.obj r).obj (op (cellPlace a ⦋0⦌)) ⟶ (cellsAt C rowLevels).obj (r, op (cellPlace a q)) :=
  (C.obj r).map (entriesHom (k := rowLevels.obj (cellPlace a q))
    (k' := cellPlace a ⦋0⦌) (𝟙 _) (𝟙 _)).op

/-- The first columns. -/
def colCell :
    (C.obj r).obj (op (cellPlace ⦋0⦌ q)) ⟶ (cellsAt C colLevels).obj (r, op (cellPlace a q)) :=
  (C.obj r).map (entriesHom (k := colLevels.obj (cellPlace a q))
    (k' := cellPlace ⦋0⦌ q) (𝟙 _) (𝟙 _)).op

variable {C}

/-- The value of a map of moved cells. -/
theorem cellsMap_levels {K K' : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory)}
    (τ : K ⟶ K') (k : Fin 2 → SimplexCategory) :
    (cellsMap C τ).app (r, op k) = (C.obj r).map (τ.app k).op := by
  change (C.map (𝟙 r)).app _ ≫ _ = _
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  rfl

/-- The outer face is the tail of the moved cells. -/
theorem shiftCell_tail :
    shiftCell C r a q ≫ (cellsMap C shiftTail).app (r, op (cellPlace a q)) =
      ((outerFace ((C.obj r).cells 1)).app (op a)).app (op q) := by
  rw [cellsMap_levels, shiftCell]
  refine ((C.obj r).map_comp _ _).symm.trans (congrArg (C.obj r).map
    (Quiver.Hom.unop_inj (entries_ext ?_ ?_)))
  · exact Category.comp_id (obj := SimplexCategory) _
  · exact Category.comp_id (obj := SimplexCategory) _

/-- The first column is the head of the moved cells. -/
theorem shiftCell_head :
    shiftCell C r a q ≫ (cellsMap C shiftHead).app (r, op (cellPlace a q)) =
      ((firstVertex ((C.obj r).cells 1)).app (op a)).app (op q) ≫ colCell C r a q := by
  rw [cellsMap_levels, shiftCell, colCell]
  refine ((C.obj r).map_comp _ _).symm.trans (Eq.trans (congrArg (C.obj r).map
    (Quiver.Hom.unop_inj (entries_ext ?_ ?_))) ((C.obj r).map_comp _ _))
  · exact (Category.comp_id (obj := SimplexCategory) _).trans
      (Category.id_comp (obj := SimplexCategory) _).symm
  · rfl

/-- The degenerate cells are collapsed cells. -/
theorem rowCell_collapse :
    rowCell C r a q ≫ (cellsMap C rowCollapse).app (r, op (cellPlace a q)) =
      ((lowerMap ((C.obj r).cells 1)).app (op a)).app (op q) := by
  rw [cellsMap_levels, rowCell]
  refine ((C.obj r).map_comp _ _).symm.trans (congrArg (C.obj r).map
    (Quiver.Hom.unop_inj (entries_ext ?_ ?_)))
  · exact Category.comp_id (obj := SimplexCategory) _
  · exact Category.comp_id (obj := SimplexCategory) _

/-- The unit column is the first column at the unit point. -/
theorem vertexPoint_colCell :
    (vertexPoint ((C.obj r).cells 1) (unitPoint C e r)).app (op q) ≫ colCell C r a q =
      SSet.const e ≫ (unitColumn C).app (r, op (cellPlace a q)) := by
  have hv : (discreteVertexMap (X := ((C.obj r).cells 1 _⦋0⦌) _⦋0⦌) id).app (op ⦋0⦌)
      (unitPoint C e r) = unitPoint C e r := by
    change (((C.obj r).cells 1 _⦋0⦌) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _ = _
    rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
    rfl
  have hl : (C.map (SegalGamma.unitHom r)).app (op pointIndex) ≫ (C.obj r).map
        (entriesHom (k := cellPlace ⦋0⦌ ⦋0⦌) (k' := pointIndex) (𝟙 _) (𝟙 _)).op ≫
        (((C.obj r).cells 1) _⦋0⦌).map (SimplexCategory.const q ⦋0⦌ 0).op ≫ colCell C r a q =
      (unitColumn C).app (r, op (cellPlace a q)) := by
    refine congrArg ((C.map (SegalGamma.unitHom r)).app (op pointIndex) ≫ ·) ?_
    refine ((congrArg (_ ≫ ·) ((C.obj r).map_comp _ _).symm).trans
      ((C.obj r).map_comp _ _).symm).trans (congrArg (C.obj r).map
        (Quiver.Hom.unop_inj (entries_ext ?_ ?_)))
    all_goals exact SimplexCategory.isTerminalZero.hom_ext _ _
  have hc : (vertexPoint ((C.obj r).cells 1) (unitPoint C e r)).app (op q) =
      SSet.const (((((C.obj r).cells 1) _⦋0⦌).map (SimplexCategory.const q ⦋0⦌ 0).op).app (op ⦋0⦌)
        (unitPoint C e r)) :=
    (SSet.const_comp (X := Δ[0]) (Y := discrete.obj (levelPoint ((C.obj r).cells 1) 0))
      (unitPoint C e r) _).trans (congrArg SSet.const (congrArg
        (((((C.obj r).cells 1) _⦋0⦌).map (SimplexCategory.const q ⦋0⦌ 0).op).app (op ⦋0⦌)) hv))
  refine (congrArg (· ≫ colCell C r a q) hc).trans ((SSet.const_comp _ _).trans (Eq.trans ?_
    (SSet.const_comp _ _).symm))
  exact congrArg SSet.const (congrArg (fun t => t.app (op ⦋0⦌) e) hl)

/-- The cell and the first column of the cone go to those of the décalage. -/
theorem coneSource_cells :
    ((coneSource ((C.obj r).cells 1)).app (op a)).app (op q) ≫ (𝟙 _ ⊗ₘ colCell C r a q) =
      shiftCell C r a q ≫ (decalageLeg C).app (r, op (cellPlace a q)) :=
  (lift_map (((outerFace ((C.obj r).cells 1)).app (op a)).app (op q))
      (((firstVertex ((C.obj r).cells 1)).app (op a)).app (op q)) (𝟙 _) (colCell C r a q)).trans
    ((congrArg₂ lift ((Category.comp_id _).trans (shiftCell_tail r a q).symm)
      (shiftCell_head r a q).symm).trans (comp_lift (shiftCell C r a q)
        ((cellsMap C shiftTail).app (r, op (cellPlace a q)))
        ((cellsMap C shiftHead).app (r, op (cellPlace a q)))).symm)

/-- The degenerate cells and the unit point of the cone go to those of the décalage. -/
theorem coneTarget_cells :
    ((coneTarget ((C.obj r).cells 1) (unitPoint C e r)).app (op a)).app (op q) ≫
        (𝟙 _ ⊗ₘ colCell C r a q) =
      (rowCell C r a q ⊗ₘ SSet.const e) ≫ (unitLeg C).app (r, op (cellPlace a q)) :=
  (tensorHom_comp_tensorHom (((lowerMap ((C.obj r).cells 1)).app (op a)).app (op q))
      ((vertexPoint ((C.obj r).cells 1) (unitPoint C e r)).app (op q)) (𝟙 _)
      (colCell C r a q)).trans
    ((congrArg₂ (· ⊗ₘ ·) ((Category.comp_id _).trans (rowCell_collapse r a q).symm)
      (vertexPoint_colCell e r a q)).trans (tensorHom_comp_tensorHom (rowCell C r a q)
        (SSet.const e) ((cellsMap C rowCollapse).app (r, op (cellPlace a q)))
        ((unitColumn C).app (r, op (cellPlace a q)))).symm)

/-- The cells of the cone in a level of the décalage. -/
def coneCellsApp :
    ((cone ((C.obj r).cells 1) (unitPoint C e r)).obj (op a)).obj (op q) ⟶
      ((((decalage C).obj r).cells 1).obj (op a)).obj (op q) :=
  hoPullback.map (shiftCell C r a q) (rowCell C r a q ⊗ₘ SSet.const e) (𝟙 _ ⊗ₘ colCell C r a q)
    (coneSource_cells r a q) (coneTarget_cells e r a q)

/-- Adjoining a first vertex agrees with the shift. -/
theorem shiftUp_map {n m : SimplexCategory} (θ : n ⟶ m) : shiftUp.map θ = shiftHom θ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  obtain ⟨_ | i, hi⟩ := i <;> rfl

/-- Commuting squares of components give a commuting square of homotopy fibre products. -/
theorem map_sq {X₁ Y₁ Z₁ X₂ Y₂ Z₂ X₃ Y₃ Z₃ X₄ Y₄ Z₄ : SSet.{0}} {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁}
    {f₂ : X₂ ⟶ Z₂} {g₂ : Y₂ ⟶ Z₂} {f₃ : X₃ ⟶ Z₃} {g₃ : Y₃ ⟶ Z₃} {f₄ : X₄ ⟶ Z₄} {g₄ : Y₄ ⟶ Z₄}
    {α : X₁ ⟶ X₂} {β : Y₁ ⟶ Y₂} {γ : Z₁ ⟶ Z₂} {α' : X₂ ⟶ X₄} {β' : Y₂ ⟶ Y₄} {γ' : Z₂ ⟶ Z₄}
    {δ : X₁ ⟶ X₃} {ε : Y₁ ⟶ Y₃} {η : Z₁ ⟶ Z₃} {δ' : X₃ ⟶ X₄} {ε' : Y₃ ⟶ Y₄} {η' : Z₃ ⟶ Z₄}
    (h₁ : f₁ ≫ γ = α ≫ f₂) (h₂ : g₁ ≫ γ = β ≫ g₂) (h₁' : f₂ ≫ γ' = α' ≫ f₄)
    (h₂' : g₂ ≫ γ' = β' ≫ g₄) (k₁ : f₁ ≫ η = δ ≫ f₃) (k₂ : g₁ ≫ η = ε ≫ g₃)
    (k₁' : f₃ ≫ η' = δ' ≫ f₄) (k₂' : g₃ ≫ η' = ε' ≫ g₄) (eα : α ≫ α' = δ ≫ δ')
    (eβ : β ≫ β' = ε ≫ ε') (eγ : γ ≫ γ' = η ≫ η') :
    hoPullback.map α β γ h₁ h₂ ≫ hoPullback.map α' β' γ' h₁' h₂' =
      hoPullback.map δ ε η k₁ k₂ ≫ hoPullback.map δ' ε' η' k₁' k₂' := by
  rw [hoPullback.map_comp, hoPullback.map_comp]
  exact hoPullback.map_congr _ _ eα eβ eγ

variable {r a q} {a' q' : SimplexCategory}

/-- The cells of the cone are natural in the first entry. -/
theorem coneCellsApp_first (θ : a' ⟶ a) :
    ((cone ((C.obj r).cells 1) (unitPoint C e r)).map θ.op).app (op q) ≫ coneCellsApp e r a' q =
      coneCellsApp e r a q ≫
        ((((decalage C).obj r).cells 1).map θ.op).app (op q) := by
  let k : cellPlace a' q ⟶ cellPlace a q := (cellIndexFunctor 1 2).map (θ, 𝟙 q)
  refine map_sq (f₁ := ((coneSource ((C.obj r).cells 1)).app (op a)).app (op q))
    (g₁ := ((coneTarget ((C.obj r).cells 1) (unitPoint C e r)).app (op a)).app (op q))
    (δ' := (cellsAt C shiftLevels).map (X := (r, op (cellPlace a q)))
      (Y := (r, op (cellPlace a' q))) (𝟙 r, k.op))
    (ε' := (cellsAt C rowLevels).map (X := (r, op (cellPlace a q)))
      (Y := (r, op (cellPlace a' q))) (𝟙 r, k.op) ⊗ₘ 𝟙 _)
    (η' := (cellsAt C (𝟭 _)).map (X := (r, op (cellPlace a q)))
      (Y := (r, op (cellPlace a' q))) (𝟙 r, k.op) ⊗ₘ (cellsAt C colLevels).map
      (X := (r, op (cellPlace a q))) (Y := (r, op (cellPlace a' q))) (𝟙 r, k.op))
    (congrArg (fun t => t.app (op q))
      ((coneSource ((C.obj r).cells 1)).naturality θ.op)).symm
    (congrArg (fun t => t.app (op q))
      ((coneTarget ((C.obj r).cells 1) (unitPoint C e r)).naturality θ.op)).symm
    _ _ _ _ ((decalageLeg C).naturality _).symm ((unitLeg C).naturality _).symm ?_ ?_ ?_
  · rw [cellsAt_map_levels]
    refine levels_sq ?_ rfl
    exact (Category.id_comp (obj := SimplexCategory) _).trans
      ((shiftUp_map θ).symm.trans (Category.comp_id (obj := SimplexCategory) _).symm)
  · rw [cellsAt_map_levels]
    refine (tensorHom_comp_tensorHom
      ((((lowerRows ((C.obj r).cells 1)).map θ.op)).app (op q)) (𝟙 _) (rowCell C r a' q)
      (SSet.const e)).trans ((congrArg₂ (· ⊗ₘ ·) ?_
        ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
      (tensorHom_comp_tensorHom _ _ _ _).symm)
    exact levels_sq rfl rfl
  · rw [cellsAt_map_levels, cellsAt_map_levels]
    refine (tensorHom_comp_tensorHom ((((C.obj r).cells 1).map θ.op).app (op q)) (𝟙 _) (𝟙 _)
      (colCell C r a' q)).trans ((congrArg₂ (· ⊗ₘ ·)
        ((Category.comp_id _).trans (Category.id_comp _).symm) ?_).trans
      (tensorHom_comp_tensorHom _ _ _ _).symm)
    refine (Category.id_comp _).trans ?_
    refine Eq.trans (congrArg (C.obj r).map (Quiver.Hom.unop_inj (entries_ext ?_ ?_)))
      ((C.obj r).map_comp (entriesHom (k := colLevels.obj (cellPlace a q))
        (k' := cellPlace ⦋0⦌ q) (𝟙 _) (𝟙 _)).op (colLevels.map k).op)
    · exact SimplexCategory.isTerminalZero.hom_ext _ _
    · exact (Category.comp_id (obj := SimplexCategory) _).symm

/-- The cells of the cone are natural in the second entry. -/
theorem coneCellsApp_second (ψ : q' ⟶ q) :
    ((cone ((C.obj r).cells 1) (unitPoint C e r)).obj (op a)).map ψ.op ≫ coneCellsApp e r a q' =
      coneCellsApp e r a q ≫ ((((decalage C).obj r).cells 1).obj (op a)).map ψ.op := by
  let k : cellPlace a q' ⟶ cellPlace a q := (cellIndexFunctor 1 2).map (𝟙 a, ψ)
  refine map_sq (f₁ := ((coneSource ((C.obj r).cells 1)).app (op a)).app (op q))
    (g₁ := ((coneTarget ((C.obj r).cells 1) (unitPoint C e r)).app (op a)).app (op q))
    (δ' := (cellsAt C shiftLevels).map (X := (r, op (cellPlace a q)))
      (Y := (r, op (cellPlace a q'))) (𝟙 r, k.op))
    (ε' := (cellsAt C rowLevels).map (X := (r, op (cellPlace a q)))
      (Y := (r, op (cellPlace a q'))) (𝟙 r, k.op) ⊗ₘ 𝟙 _)
    (η' := (cellsAt C (𝟭 _)).map (X := (r, op (cellPlace a q)))
      (Y := (r, op (cellPlace a q'))) (𝟙 r, k.op) ⊗ₘ (cellsAt C colLevels).map
      (X := (r, op (cellPlace a q))) (Y := (r, op (cellPlace a q'))) (𝟙 r, k.op))
    (((coneSource ((C.obj r).cells 1)).app (op a)).naturality ψ.op).symm
    (((coneTarget ((C.obj r).cells 1) (unitPoint C e r)).app (op a)).naturality ψ.op).symm
    _ _ _ _ ((decalageLeg C).naturality _).symm ((unitLeg C).naturality _).symm ?_ ?_ ?_
  · rw [cellsAt_map_levels]
    refine levels_sq ?_ ?_
    · exact (Category.id_comp (obj := SimplexCategory) _).trans
        ((shiftUp.map_id a).symm.trans (Category.comp_id (obj := SimplexCategory) _).symm)
    · exact (Category.id_comp (obj := SimplexCategory) _).trans
        (Category.comp_id (obj := SimplexCategory) _).symm
  · rw [cellsAt_map_levels]
    refine (tensorHom_comp_tensorHom (((lowerRows ((C.obj r).cells 1)).obj (op a)).map ψ.op)
      (𝟙 _) (rowCell C r a q') (SSet.const e)).trans ((congrArg₂ (· ⊗ₘ ·) ?_
        ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
      (tensorHom_comp_tensorHom _ _ _ _).symm)
    refine (Category.id_comp _).trans ?_
    refine Eq.trans (congrArg (C.obj r).map (Quiver.Hom.unop_inj (entries_ext ?_ ?_)))
      ((C.obj r).map_comp (entriesHom (k := rowLevels.obj (cellPlace a q))
        (k' := cellPlace a ⦋0⦌) (𝟙 _) (𝟙 _)).op (rowLevels.map k).op)
    · exact (Category.comp_id (obj := SimplexCategory) _).symm
    · exact SimplexCategory.isTerminalZero.hom_ext _ _
  · rw [cellsAt_map_levels, cellsAt_map_levels]
    refine (tensorHom_comp_tensorHom ((((C.obj r).cells 1).obj (op a)).map ψ.op)
      ((((C.obj r).cells 1) _⦋0⦌).map ψ.op) (𝟙 _) (colCell C r a q')).trans
        ((congrArg₂ (· ⊗ₘ ·) ((Category.comp_id _).trans (Category.id_comp _).symm) ?_).trans
      (tensorHom_comp_tensorHom _ _ _ _).symm)
    exact levels_sq rfl rfl

variable (r)

/-- **The cells of the cone in the cells of the décalage.** -/
def coneCells :
    cone ((C.obj r).cells 1) (unitPoint C e r) ⟶ ((decalage C).obj r).cells 1 :=
  ofLevels (coneCellsApp e r) (fun θ => coneCellsApp_first e θ) fun ψ => coneCellsApp_second e ψ

variable {r} {r' : SegalGamma} (g : r ⟶ r')

/-- The levels of the cells of the cone are natural in the label. -/
theorem coneCellsApp_label (a q : SimplexCategory) :
    ((coneMap (HigherCat.Bridge.cellsMap 1 (C.map g)) (mapPoint_unitPoint e g)).app (op a)).app
        (op q) ≫ coneCellsApp e r' a q =
      coneCellsApp e r a q ≫
        ((HigherCat.Bridge.cellsMap 1 ((decalage C).map g)).app (op a)).app (op q) := by
  let k := cellPlace a q
  refine map_sq (f₁ := ((coneSource ((C.obj r).cells 1)).app (op a)).app (op q))
    (g₁ := ((coneTarget ((C.obj r).cells 1) (unitPoint C e r)).app (op a)).app (op q))
    (δ' := (cellsAt C shiftLevels).map (X := (r, op k)) (Y := (r', op k)) (g, 𝟙 _))
    (ε' := (cellsAt C rowLevels).map (X := (r, op k)) (Y := (r', op k)) (g, 𝟙 _) ⊗ₘ 𝟙 _)
    (η' := (cellsAt C (𝟭 _)).map (X := (r, op k)) (Y := (r', op k)) (g, 𝟙 _) ⊗ₘ
      (cellsAt C colLevels).map (X := (r, op k)) (Y := (r', op k)) (g, 𝟙 _))
    (congrArg (fun t => (t.app (op a)).app (op q))
      (coneSource_naturality (HigherCat.Bridge.cellsMap 1 (C.map g))))
    (congrArg (fun t => (t.app (op a)).app (op q))
      (coneTarget_naturality (HigherCat.Bridge.cellsMap 1 (C.map g)) (mapPoint_unitPoint e g)))
    _ _ _ _ ((decalageLeg C).naturality _).symm ((unitLeg C).naturality _).symm ?_ ?_ ?_
  · rw [cellsAt_map_label]
    exact ((C.map g).naturality _).symm
  · rw [cellsAt_map_label]
    refine (tensorHom_comp_tensorHom _ _ (rowCell C r' a q)
      (SSet.const e)).trans ((congrArg₂ (· ⊗ₘ ·) ?_
        ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
      (tensorHom_comp_tensorHom _ _ _ _).symm)
    exact ((C.map g).naturality _).symm
  · rw [cellsAt_map_label, cellsAt_map_label]
    refine (tensorHom_comp_tensorHom _ _ (𝟙 _) (colCell C r' a q)).trans
      ((congrArg₂ (· ⊗ₘ ·) ((Category.comp_id _).trans (Category.id_comp _).symm) ?_).trans
      (tensorHom_comp_tensorHom _ _ _ _).symm)
    exact ((C.map g).naturality _).symm

/-- The cells of the cone are natural in the label. -/
theorem coneCells_map :
    coneMap (HigherCat.Bridge.cellsMap 1 (C.map g)) (mapPoint_unitPoint e g) ≫ coneCells e r' =
      coneCells e r ≫ HigherCat.Bridge.cellsMap 1 ((decalage C).map g) :=
  ofLevels_comm _ _ (coneCellsApp_label e g)

variable (C)

/-- The diagonal of the cells at a label as the simplicial space of squares. -/
def diagonalSquares (r : SegalGamma) :
    diagonalSpace ((C.obj r).cells 1) ⟶ lineFunctor.op ⋙ (squares C).obj r where
  app n := (C.obj r).map (entriesHom (k := plane n.unop) (k' := cellPlace n.unop n.unop)
    (𝟙 _) (𝟙 _)).op
  naturality := by
    rintro ⟨n⟩ ⟨m⟩ ⟨θ⟩
    change ((C.obj r).map _ ≫ (C.obj r).map _) ≫ (C.obj r).map _ =
      (C.obj r).map _ ≫ (C.map (𝟙 r)).app _ ≫ (C.obj r).map _
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    refine ((congrArg (· ≫ _) ((C.obj r).map_comp _ _).symm).trans
      ((C.obj r).map_comp _ _).symm).trans ((congrArg (C.obj r).map
        (Quiver.Hom.unop_inj (entries_ext ?_ ?_))).trans ((C.obj r).map_comp _ _))
    · exact (Category.id_comp (obj := SimplexCategory) _).trans
        ((Category.id_comp (obj := SimplexCategory) θ).trans
          (Category.comp_id (obj := SimplexCategory) θ).symm)
    · exact (Category.id_comp (obj := SimplexCategory) _).trans
        ((Category.comp_id (obj := SimplexCategory) θ).trans
          (Category.comp_id (obj := SimplexCategory) θ).symm)

/-- The diagonal as squares is natural in the label. -/
theorem diagonalSquares_map {r r' : SegalGamma} (g : r ⟶ r') :
    diagonalSpaceMap (HigherCat.Bridge.cellsMap 1 (C.map g)) ≫ diagonalSquares C r' =
      diagonalSquares C r ≫ Functor.whiskerLeft lineFunctor.op ((squares C).map g) := by
  refine NatTrans.ext (funext ?_)
  rintro ⟨n⟩
  change (C.map g).app _ ≫ (C.obj r').map _ =
    (C.obj r).map _ ≫ (C.map g).app _ ≫ (C.obj r').map (𝟙 _)
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  exact ((C.map g).naturality _).symm

/-- The diagonal of the décalage of the pinned cells in the total simplicial space. -/
def diagonalTotal (r : SegalGamma) :
    diagonalSpace (space (pinnedMark ((C.obj r).cells 1)) (unitPoint C e r)) ⟶
      lineFunctor.op ⋙ (obj (decalage C)).obj r :=
  diagonalSpaceMap (toCone (unitPoint C e r) ≫ coneCells e r) ≫ diagonalSquares (decalage C) r ≫
    Functor.whiskerLeft lineFunctor.op ((ofSquares (decalage C)).app r)

/-- The maps of diagonals compose. -/
theorem diagonalSpaceMap_comp {X Y Z : SimplicialObject (SimplicialObject SSet.{0})} (f : X ⟶ Y)
    (g : Y ⟶ Z) : diagonalSpaceMap (f ≫ g) = diagonalSpaceMap f ≫ diagonalSpaceMap g := by
  rw [diagonalSpaceMap, Functor.map_comp, Functor.whiskerLeft_comp]
  rfl

variable {C}

/-- The maps of labels carry the diagonals to one another. -/
theorem diagonalTotal_map (hC : IsSymmetricMonoidalComplete C) {r r' : SegalGamma} (g : r ⟶ r') :
    diagonalSpaceMap (spaceMap (labelMarkMap hC g) (mapPoint_unitPoint e g)) ≫
        diagonalTotal C e r' =
      diagonalTotal C e r ≫ Functor.whiskerLeft lineFunctor.op ((obj (decalage C)).map g) := by
  have h := toCone_map (u := unitPoint C e r) (HigherCat.Bridge.cellsMap 1 (C.map g))
    (labelMarkMap hC g) rfl (mapPoint_unitPoint e g) (mapPoint_unitPoint e g)
  have hn : (squares (decalage C)).map g ≫ (ofSquares (decalage C)).app r' =
      (ofSquares (decalage C)).app r ≫ (obj (decalage C)).map g :=
    (ofSquares (decalage C)).naturality g
  have hd : diagonalSpaceMap (spaceMap (labelMarkMap hC g) (mapPoint_unitPoint e g)) ≫
        diagonalSpaceMap (toCone (unitPoint C e r') ≫ coneCells e r') =
      diagonalSpaceMap (toCone (unitPoint C e r) ≫ coneCells e r) ≫
        diagonalSpaceMap (HigherCat.Bridge.cellsMap 1 ((decalage C).map g)) :=
    ((diagonalSpaceMap_comp _ _).symm.trans (congrArg diagonalSpaceMap
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ coneCells e r') h).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (coneCells_map e g)).trans
          (Category.assoc _ _ _).symm)))))).trans (diagonalSpaceMap_comp _ _)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hd).trans ?_)
  rw [diagonalTotal, Category.assoc, Category.assoc,
    reassoc_of% (diagonalSquares_map (decalage C) g), Category.assoc,
    ← Functor.whiskerLeft_comp, ← Functor.whiskerLeft_comp, hn]

/-- The levels of one entry in the levels `(m)` of the first direction. -/
def lineZero (X : NUpleSimplicialSpace.{0} 1) : lineFunctor.op ⋙ X ⟶ X.zeroSlice where
  app a := X.map (Quiver.Hom.op (X := (consFunctor 0).obj (a.unop, zeroIndex 0))
    (Y := lineFunctor.obj a.unop)
    (Fin.cases (motive := fun i => (consFunctor 0).obj (a.unop, zeroIndex 0) i ⟶
      lineFunctor.obj a.unop i) (𝟙 a.unop) fun i => i.elim0))
  naturality := by
    rintro ⟨a⟩ ⟨b⟩ ⟨θ⟩
    refine ((X.map_comp _ _).symm.trans (congrArg X.map (Quiver.Hom.unop_inj
      (funext (Fin.cases ?_ fun i => i.elim0))))).trans (X.map_comp _ _)
    exact (Category.id_comp (obj := SimplexCategory) θ).trans
      (Category.comp_id (obj := SimplexCategory) θ).symm

/-- The levels of one entry are natural. -/
theorem lineZero_map {X Y : NUpleSimplicialSpace.{0} 1} (f : X ⟶ Y) :
    Functor.whiskerLeft lineFunctor.op f ≫ lineZero Y = lineZero X ≫ levelsMap f :=
  NatTrans.ext (funext fun _ ↦ (f.naturality _).symm)

/-- The preimage of an object under a functor bijective on objects. -/
theorem obj_symm {A B : Type} [Category A] [Category B] (F : A ⥤ B)
    (hF : Function.Bijective F.obj) (b : B) :
    F.obj ((Equiv.ofBijective F.obj hF).symm b) = b :=
  (Equiv.ofBijective F.obj hF).apply_symm_apply b

/-- A fully faithful functor bijective on objects has an inverse. -/
def strictInverse {A B : Type} [Category A] [Category B] (F : A ⥤ B) [F.Full] [F.Faithful]
    (hF : Function.Bijective F.obj) : B ⥤ A where
  obj b := (Equiv.ofBijective F.obj hF).symm b
  map {b b'} f := F.preimage (eqToHom (obj_symm F hF b) ≫ f ≫ eqToHom (obj_symm F hF b').symm)
  map_id b := F.map_injective (by simp)
  map_comp f g := F.map_injective (by simp)

/-- The inverses commute with what the functors commute with. -/
theorem strictInverse_natural {A B A' B' : Type} [Category A] [Category B] [Category A']
    [Category B'] (F : A ⥤ B) [F.Full] [F.Faithful] (hF : Function.Bijective F.obj) (F' : A' ⥤ B')
    [F'.Full] [F'.Faithful] (hF' : Function.Bijective F'.obj) (G : A ⥤ A') (H : B ⥤ B')
    (e : G ⋙ F' = F ⋙ H) : H ⋙ strictInverse F' hF' = strictInverse F hF ⋙ G := by
  have hA : ∀ b, (strictInverse F' hF').obj (H.obj b) = G.obj ((strictInverse F hF).obj b) :=
    fun b => hF'.1 ((obj_symm F' hF' _).trans
      ((Functor.congr_obj e _).trans (congrArg H.obj (obj_symm F hF b))).symm)
  refine CategoryTheory.Functor.ext hA fun b b' f => F'.map_injective ?_
  simp only [Functor.comp_map, Functor.map_comp, eqToHom_map]
  have h := Functor.congr_hom e ((strictInverse F hF).map f)
  simp only [Functor.comp_map] at h
  rw [h]
  simp [strictInverse, eqToHom_map]
  erw [eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_trans]

/-- The functors to points commute with maps. -/
theorem zeroFunctor_natural {X Y : NUpleSimplicialSpace.{0} 1} (hX : IsCompleteNFoldSegal X)
    (hY : IsCompleteNFoldSegal Y) (f : X ⟶ Y) :
    hoCat.map f ⋙ zeroFunctor hY = zeroFunctor hX ⋙ HoPoint.map (levelsMap f) := by
  refine CategoryTheory.Functor.ext (fun p => ?_) fun p q c => ?_
  · exact congrArg HoPoint.mk (objZero_objMap f p.as)
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice hX).1 c
    refine HoPoint.arrow_injective ?_
    refine ((congrArg (fun t => HoPoint.arrow ((zeroFunctor hY).map t))
      (hoCat.map_map_homMk f a)).trans ((arrow_zeroFunctor_map_homMk hY _).trans
        (zeroArrow_objMap f a))).trans (Eq.trans ?_
          (HoPoint.arrow_eqToHom_comp_comp_eqToHom _ _ _).symm)
    exact ((HoPoint.arrow_map _ _).trans
      (congrArg (HoArrow.map _) (arrow_zeroFunctor_map_homMk hX a))).symm

/-- The functor to points is bijective on objects. -/
theorem bijective_zeroFunctor_obj {X : NUpleSimplicialSpace.{0} 1} (hX : IsCompleteNFoldSegal X) :
    Function.Bijective (zeroFunctor hX).obj :=
  ⟨fun p q e => hoCat.mk_bijective.2 p |>.elim fun x hx => hoCat.mk_bijective.2 q |>.elim
      fun y hy => by
        subst hx hy
        exact congrArg hoCat.mk ((bijective_objZero X).1 (congrArg HoPoint.point e)),
    fun z => by
      obtain ⟨x, hx⟩ := (bijective_objZero X).2 z.point
      exact ⟨hoCat.mk x, congrArg HoPoint.mk hx⟩⟩

variable (hC : IsSymmetricMonoidalComplete C)

/-- The maps of labels carry the unit objects to one another. -/
theorem labelMap_unitPoint {r r' : SegalGamma} (g : r ⟶ r') :
    (labelMap hC g).obj ⟨unitPoint C e r⟩ = ⟨unitPoint C e r'⟩ :=
  congrArg MarkedBicat.mk (mapPoint_unitPoint e g)

include hC in
/-- The invertible cells between edges at a label are paths. -/
theorem isPath_label {r : SegalGamma} {x y : levelPoint (pinned ((C.obj r).cells 1)) 1}
    (c : (isMarked_label hC r).isPinned.Cell x y) [IsIso c] : HoPoint.IsPath c :=
  isPath_of_isIso (isCompleteSegalSpace_pinned_row (Y := (C.obj r).cells 1)
    (isCompleteSegalSpace_cells_row hC r) (op ⦋1⦌)) c

include hC in
/-- The undercategory is complete at each label. -/
theorem isCompleteNFoldSegal_under (r : SegalGamma) :
    IsCompleteNFoldSegal ((obj (decalage C)).obj r) :=
  (isSymmetricMonoidalComplete_under hC).2 r

include hC in
/-- The line of the undercategory is a Segal space at each label. -/
theorem isSegalSpace_under (r : SegalGamma) :
    IsSegalSpace (lineFunctor.op ⋙ (obj (decalage C)).obj r) :=
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  isSegalSpace_total (isTarget_decalage hT) (isCartesian_decalage hT)

/-- **The category under the unit in the homotopy category of the undercategory.** -/
def realiseUnder (r : SegalGamma) :
    BicatCoslice (⟨unitPoint C e r⟩ : LabelBicat hC r) ⥤ hoCat ((obj (decalage C)).obj r) :=
  MarkedDecalage.realise (isMarked_label hC r) (isSegalSpace_under hC r) (diagonalTotal C e r)
      (fun c _ => isPath_label hC c) rfl ⋙
    HoPoint.map (hZ' := (isCompleteSegalSpace_zeroSlice (isCompleteNFoldSegal_under hC r)).1)
      (lineZero _) ⋙
    strictInverse (zeroFunctor (isCompleteNFoldSegal_under hC r))
      (bijective_zeroFunctor_obj (isCompleteNFoldSegal_under hC r))

/-- **The functors are natural in the label, strictly.** -/
theorem realiseUnder_natural {r r' : SegalGamma} (g : r ⟶ r')
    (hg : (labelMap hC g).obj ⟨unitPoint C e r⟩ = ⟨unitPoint C e r'⟩) :
    BicatCoslice.map (labelMap hC g) hg ⋙ realiseUnder e hC r' =
      realiseUnder e hC r ⋙ hoCat.map ((obj (decalage C)).map g) := by
  have h₁ := realise_natural (labelMarkMap hC g) (mapPoint_unitPoint e g) (isSegalSpace_under hC r)
    (isSegalSpace_under hC r') (Functor.whiskerLeft lineFunctor.op ((obj (decalage C)).map g))
    (diagonalTotal_map e hC g) (fun c _ => isPath_label hC c) (fun c _ => isPath_label hC c)
    (o := ⟨unitPoint C e r⟩) rfl hg rfl
  have h₃ := strictInverse_natural _ (bijective_zeroFunctor_obj (isCompleteNFoldSegal_under hC r))
    _ (bijective_zeroFunctor_obj (isCompleteNFoldSegal_under hC r')) _ _
    (zeroFunctor_natural (isCompleteNFoldSegal_under hC r) (isCompleteNFoldSegal_under hC r')
      ((obj (decalage C)).map g))
  have h₂ : HoPoint.map (hZ := isSegalSpace_under hC r) (hZ' := isSegalSpace_under hC r')
        (Functor.whiskerLeft lineFunctor.op ((obj (decalage C)).map g)) ⋙
      HoPoint.map (hZ' := (isCompleteSegalSpace_zeroSlice (isCompleteNFoldSegal_under hC r')).1)
        (lineZero _) =
      HoPoint.map (hZ' := (isCompleteSegalSpace_zeroSlice (isCompleteNFoldSegal_under hC r)).1)
        (lineZero _) ⋙ HoPoint.map (levelsMap ((obj (decalage C)).map g)) := by
    rw [← HoPoint.map_comp, ← HoPoint.map_comp, lineZero_map]
  rw [realiseUnder, realiseUnder, ← Functor.assoc]
  refine (congrArg (· ⋙ _) h₁).trans ?_
  rw [Functor.assoc, ← Functor.assoc (HoPoint.map _), h₂, Functor.assoc, h₃]
  rfl

end FusionFieldTheory.Codiagonal

