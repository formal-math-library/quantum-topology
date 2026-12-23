import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.GridValue
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda

/-!
# The rows of the grid powers as cells of the target

At a place of the first row the power of the target by a grid `(r, s)` is the level of the target
with the same steps in the first direction, `s` in the second and `r` in the third: the place and
the grid have no common direction, so their product of representables is a representable.  The
identification evaluates at the generic cell and is natural in the grid, the label and the place.
It extends the evaluation of the rows of the grid powers with no top direction.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.stepRows Z`: the levels of the target as rows over the grids.
* `FusionFieldTheory.CosliceTwo.rowEval Z`: **the rows of the grid powers as these levels.**
* `FusionFieldTheory.CosliceTwo.isIso_rowEval`, `rowEval_colLevels`.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HigherCat
open FusionFieldTheory.Codiagonal (colLevels lastEntry rowPlace)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable (Z : Canon.GammaSpace.{0} 3) {q p : Fin 2 → SimplexCategory}
  {l : Fin 3 → SimplexCategory}

/-- Values commute with the maps of labels. -/
theorem label_gridCellValue {m m' : SegalGamma} (f : m ⟶ m')
    (u : l ⟶ (appendZeroFunctor 2 1).obj p) (w : l ⟶ gridIndex.obj q) :
    ((((gridPower Z).obj (op q)).map f)).app (op p) ≫ gridCellValue Z m' u w =
      gridCellValue Z m u w ≫
        Z.map (X := placeIndex m l) (Y := placeIndex m' l)
          (HigherCat.Bridge.toCanonGamma.map f, 𝟙 _) := by
  let P := CobordismLow.Powers.cotensor Z (representables.obj (gridIndex.obj q))
  let X : placeIndex m ((appendZeroFunctor 2 1).obj p) ⟶
      placeIndex m' ((appendZeroFunctor 2 1).obj p) :=
    (HigherCat.Bridge.toCanonGamma.map f, 𝟙 _)
  let Y : placeIndex m l ⟶ placeIndex m' l := (HigherCat.Bridge.toCanonGamma.map f, 𝟙 _)
  have h : P.map X ≫ P.map (placeMap m' u) = P.map (placeMap m u) ≫ P.map Y := by
    rw [← P.map_comp, ← P.map_comp]
    exact congrArg P.map (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  have he := CobordismLow.Powers.map_comp_evalPow Z
    (W := representables.obj (gridIndex.obj q)) Y (w := w) (w' := w) (Category.id_comp w)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) he).trans (Category.assoc _ _ _).symm)))

/-- A cone of indices as a map to the product of its two representables. -/
def coneMap (m : ℕ) (u : l ⟶ (appendZeroFunctor 2 1).obj p) (w : l ⟶ gridIndex.obj q) :
    Canon.mapSpace.corep (placeIndex m l) ⟶
      Canon.GammaSpace.constantLevels (representables.obj (gridIndex.obj q)) ⊗
        Canon.mapSpace.corep (placeIndex m ((appendZeroFunctor 2 1).obj p)) where
  app d :=
    { app := fun n => ↾fun x => (x.2.unop ≫ w, (x.1, u.op ≫ x.2))
      naturality := fun _ _ _ => rfl }
  naturality d d' g := by
    refine SSet.hom_ext fun n => ?_
    ext x
    exact Prod.ext (Category.assoc _ _ _) (Prod.ext rfl (Category.assoc _ _ _).symm)

/-- A value is the evaluation at the cone of the place. -/
theorem gridCellValue_eq (m : ℕ) (u : l ⟶ (appendZeroFunctor 2 1).obj p)
    (w : l ⟶ gridIndex.obj q) :
    gridCellValue Z m u w =
      (Canon.mapSpace.evalCorep (placeIndex m ((appendZeroFunctor 2 1).obj p))
          (CobordismLow.Powers.cotensor Z (representables.obj (gridIndex.obj q)))).inv ≫
        (Canon.mapSpace.diagramExpIso _ _ Z).hom ≫ Canon.mapSpace.precomp (coneMap m u w) Z ≫
          (Canon.mapSpace.evalCorep (placeIndex m l) Z).hom := by
  let P := CobordismLow.Powers.cotensor Z (representables.obj (gridIndex.obj q))
  let j := placeIndex m ((appendZeroFunctor 2 1).obj p)
  let c : P.obj j ⟶ Z.obj (placeIndex m l) :=
    (Canon.mapSpace.evalCorep j P).inv ≫ (Canon.mapSpace.diagramExpIso _ _ Z).hom ≫
      Canon.mapSpace.precomp (coneMap m u w) Z ≫
        (Canon.mapSpace.evalCorep (placeIndex m l) Z).hom
  change _ = c
  refine SSet.hom_ext fun n => ?_
  ext y
  let ev (a : l ⟶ gridIndex.obj q) (b : j ⟶ placeIndex m l) (z : (P.obj j).obj n) :
      (Z.obj (placeIndex m l)).obj n :=
    (((ihom.ev (Canon.GammaSpace.constantLevels
        (representables.obj (gridIndex.obj q)))).app Z).app (placeIndex m l)).app n
      (a, (P.map b).app n z)
  let z := (P.obj j).map
    (SSet.stdSimplex.objEquiv.{0} (Canon.mapSpace.idSimplex n)).op y
  have hz : z = y := by
    dsimp only [z]
    rw [show SSet.stdSimplex.objEquiv.{0} (Canon.mapSpace.idSimplex n) = 𝟙 _ from
      Equiv.apply_symm_apply _ _, op_id]
    exact ConcreteCategory.congr_hom ((P.obj j).map_id _) y
  have hr : c.app n y = ev (𝟙 l ≫ w) (𝟙 _, u.op ≫ 𝟙 _) z := rfl
  have hl : (gridCellValue Z m u w).app n y = ev w (placeMap m u) y := rfl
  rw [hz, Category.id_comp, Category.comp_id] at hr
  exact hl.trans hr.symm

/-- The value at a cone which is a product is an isomorphism. -/
theorem isIso_gridCellValue (m : ℕ) (u : l ⟶ (appendZeroFunctor 2 1).obj p)
    (w : l ⟶ gridIndex.obj q)
    (h : ∀ k, Function.Bijective fun v : k ⟶ l ↦ (v ≫ u, v ≫ w)) :
    IsIso (gridCellValue Z m u w) := by
  have hc : IsIso (coneMap m u w) := by
    have : ∀ d, IsIso ((coneMap m u w).app d) := fun d => by
      have : ∀ n, IsIso (((coneMap m u w).app d).app n) := fun n => by
        refine (isIso_iff_bijective _).2 ⟨fun x y e => ?_, fun x => ?_⟩
        · refine Prod.ext (congrArg (fun t => t.2.1) e) (Quiver.Hom.unop_inj ((h _).1 ?_))
          exact Prod.ext (congrArg Quiver.Hom.unop (congrArg (fun t => t.2.2) e))
            (congrArg (fun t => t.1) e)
        · obtain ⟨v, hv⟩ := (h _).2 (x.2.2.unop, x.1)
          exact ⟨(x.2.1, v.op), Prod.ext (congrArg Prod.snd hv)
            (Prod.ext rfl (Quiver.Hom.unop_inj (congrArg Prod.fst hv)))⟩
      exact NatIso.isIso_of_isIso_app _
    exact NatIso.isIso_of_isIso_app _
  have : IsIso (Canon.mapSpace.precomp (coneMap m u w) Z) :=
    Iso.isIso_hom (Canon.mapSpace.isoOfIso (asIso (coneMap m u w)).symm Z)
  rw [gridCellValue_eq]
  exact IsIso.comp_isIso' (Iso.isIso_inv _) (IsIso.comp_isIso' (Iso.isIso_hom _)
    (IsIso.comp_isIso' this (Iso.isIso_hom _)))

/-- The places of the target over a grid and a place of the row. -/
def stepIndex : (Fin 2 → SimplexCategory) × (Fin 1 → SimplexCategory) ⥤
    (Fin 3 → SimplexCategory) where
  obj x := (stepPlace (x.2 0)).obj x.1
  map f := fun i ↦ match i with
    | 0 => f.2 0
    | 1 => f.1 1
    | 2 => f.1 0
  map_id x := by funext i; fin_cases i <;> rfl
  map_comp f g := by funext i; fin_cases i <;> rfl

/-- The indices of the target over a grid, a label and a place of the row. -/
def stepEntries : (Fin 2 → SimplexCategory)ᵒᵖ × (SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ) ⥤
    Canon.SegalGamma × (Canon.MultiSimplex 3)ᵒᵖ :=
  Functor.prod' (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.fst _ _ ⋙
      HigherCat.Bridge.toCanonGamma)
    (Functor.prod' (CategoryTheory.Prod.fst _ _)
      (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd _ _) ⋙
        (prodOpEquiv _).inverse ⋙ stepIndex.op)

/-- **The levels of the target as rows over the grids**: at a grid `(r, s)` and a place `a` the
cells with `a`, `s` and `r` steps in the three directions. -/
def stepRows : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) :=
  Functor.curry.obj (stepEntries ⋙ Z) ⋙ Functor.curry

/-- Forgetting the steps of the grid. -/
def rowCollapse (q : Fin 2 → SimplexCategory) (a : Fin 1 → SimplexCategory) :
    (stepPlace (a 0)).obj q ⟶ (appendZeroFunctor 2 1).obj (rowPlace.obj a) := fun i ↦ match i with
  | 0 => 𝟙 (a 0)
  | 1 => SimplexCategory.const (q 1) ⦋0⦌ 0
  | 2 => SimplexCategory.const (q 0) ⦋0⦌ 0

/-- Forgetting the steps of the row. -/
def rowGeneric (q : Fin 2 → SimplexCategory) (a : Fin 1 → SimplexCategory) :
    (stepPlace (a 0)).obj q ⟶ gridIndex.obj q := fun i ↦ match i with
  | 0 => SimplexCategory.const (a 0) ⦋0⦌ 0
  | 1 => 𝟙 (q 1)
  | 2 => 𝟙 (q 0)

/-- The place over a grid is the product of the place of the row and the grid. -/
theorem bijective_rowCone (q : Fin 2 → SimplexCategory) (a : Fin 1 → SimplexCategory)
    (k : Fin 3 → SimplexCategory) :
    Function.Bijective fun v : k ⟶ (stepPlace (a 0)).obj q ↦
      (v ≫ rowCollapse q a, v ≫ rowGeneric q a) := by
  have hsub : ∀ {x : SimplexCategory} (f g : x ⟶ ⦋0⦌), f = g := fun f g =>
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
      Subsingleton.elim (α := Fin 1) _ _))
  refine ⟨fun v v' e => funext fun i => ?_, fun x => ⟨fun i ↦ match i with
    | 0 => x.1 0
    | 1 => x.2 1
    | 2 => x.2 2, ?_⟩⟩
  · fin_cases i
    · exact (Category.comp_id (v 0)).symm.trans
        ((congrFun (congrArg Prod.fst e) 0).trans (Category.comp_id (v' 0)))
    · exact (Category.comp_id (v 1)).symm.trans
        ((congrFun (congrArg Prod.snd e) 1).trans (Category.comp_id (v' 1)))
    · exact (Category.comp_id (v 2)).symm.trans
        ((congrFun (congrArg Prod.snd e) 2).trans (Category.comp_id (v' 2)))
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i
    · exact Category.comp_id (x.1 0)
    · exact hsub _ _
    · exact hsub _ _
    · exact hsub _ _
    · exact Category.comp_id (x.2 1)
    · exact Category.comp_id (x.2 2)

/-- **The rows of the grid powers as levels of the target**: the evaluation at the generic
cell. -/
def rowEval : gridPower Z ⋙ Codiagonal.rowCellsFunctor ⟶ stepRows Z where
  app q :=
    { app := fun m ↦
        { app := fun a ↦ gridCellValue Z m (rowCollapse q.unop a.unop) (rowGeneric q.unop a.unop)
          naturality := fun a b g ↦ by
            refine ((map_gridCellValue Z m (rowPlace.map g.unop) _ _).trans
              (Eq.trans ?_ (gridCellValue_map Z m _ _
                (stepIndex.map (X := (q.unop, b.unop)) (Y := (q.unop, a.unop))
                  (𝟙 _, g.unop))).symm)).trans
                (congrArg (fun t ↦ gridCellValue Z m _ _ ≫ Z.map t)
                  (Prod.ext (HigherCat.Bridge.toCanonGamma.map_id m).symm rfl))
            congr 1 <;> funext i <;> fin_cases i <;>
              exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl) }
      naturality := fun m m' f ↦ NatTrans.ext (funext fun a ↦
        (label_gridCellValue Z f _ _).trans (congrArg (fun t ↦ gridCellValue Z m _ _ ≫ Z.map t)
          (Prod.ext rfl (congrArg Quiver.Hom.op
            (stepIndex.map_id (q.unop, a.unop)).symm)))) }
  naturality q q' g := by
    refine NatTrans.ext (funext fun m ↦ NatTrans.ext (funext fun a ↦ ?_))
    refine ((gridPower_map_gridCellValue Z m g.unop _ _).trans
      (Eq.trans ?_ (gridCellValue_map Z m _ _
        (stepIndex.map (X := (q'.unop, a.unop)) (Y := (q.unop, a.unop))
          (g.unop, 𝟙 _))).symm)).trans
        (congrArg (fun t ↦ gridCellValue Z m _ _ ≫ Z.map t)
          (Prod.ext (HigherCat.Bridge.toCanonGamma.map_id m).symm rfl))
    congr 1 <;> funext i <;> fin_cases i <;>
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- Each component of the evaluation is an isomorphism. -/
theorem isIso_rowEval (q : (Fin 2 → SimplexCategory)ᵒᵖ) (m : SegalGamma)
    (a : (Fin 1 → SimplexCategory)ᵒᵖ) : IsIso ((((rowEval Z).app q).app m).app a) :=
  isIso_gridCellValue Z m _ _ (bijective_rowCone q.unop a.unop)

/-- Each component of the evaluation is a weak equivalence. -/
theorem isWeakEquivalence_rowEval (q : (Fin 2 → SimplexCategory)ᵒᵖ) (m : SegalGamma)
    (a : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((((rowEval Z).app q).app m).app a) :=
  @isWeakEquivalence_of_isIso _ _ _ (isIso_rowEval Z q m a)

/-- With no top direction the place over a grid is the place of the evaluation of the rows. -/
def evalToStep (q : Fin 2 → SimplexCategory) (a : Fin 1 → SimplexCategory) :
    evalPlace q a ⟶ (stepPlace (a 0)).obj (colLevels.obj q) := fun i ↦ match i with
  | 0 => 𝟙 (a 0)
  | 1 => 𝟙 (q 1)
  | 2 => 𝟙 ⦋0⦌

/-- With no top direction the evaluation is the evaluation of the rows. -/
theorem rowEval_colLevels (q : (Fin 2 → SimplexCategory)ᵒᵖ) (m : SegalGamma)
    (a : (Fin 1 → SimplexCategory)ᵒᵖ) :
    (((rowEval Z).app (colLevels.op.obj q)).app m).app a ≫
        Z.map (placeMap m (evalToStep q.unop a.unop)) =
      gridEvalAt Z q m a := by
  refine (gridCellValue_map Z m _ _ (evalToStep q.unop a.unop)).trans ?_
  refine congrArg₂ (fun u w ↦ gridCellValue Z m u w) ?_ ?_ <;> funext i <;> fin_cases i
  all_goals first
    | exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
    | exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
        Subsingleton.elim (α := Fin 1) _ _))

end FusionFieldTheory.CosliceTwo
