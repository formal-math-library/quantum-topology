import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Base

/-!
# The projection of the two-level lax coslice to the base

A cell of the two-level lax coslice lies over a grid of the target with no top direction. The
evaluation of the grid powers at their generic cells reads that grid as a cell of the first two
directions, so the lax coslice maps to the base taken in two stages.

## Main definitions

* `FusionFieldTheory.CosliceTwo.gridEval Z`: the rows of the grid powers as rows of the target.
* `FusionFieldTheory.CosliceTwo.forget Z`: the projection to the base.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HigherCat
open FusionFieldTheory.Codiagonal (colLevels lastEntry rowPlace)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable (Z : Canon.GammaSpace.{0} 3)

/-- Evaluations of powers commute with the maps of shapes. -/
theorem pre_comp_evalPow {W W' : Canon.MultiSimplicialSpace.{0} 3}
    (f : W' ⟶ W) (p : Canon.SegalGamma × (Canon.MultiSimplex 3)ᵒᵖ) (w : (W'.obj p.2) _⦋0⦌) :
    ((MonoidalClosed.pre (Functor.whiskerLeft (CategoryTheory.Prod.snd _ _) f :
        Canon.GammaSpace.constantLevels W' ⟶ Canon.GammaSpace.constantLevels W)).app Z).app p ≫
      CobordismLow.Powers.evalPow Z W' p w =
      CobordismLow.Powers.evalPow Z W p ((f.app p.2).app _ w) := by
  let f' : Canon.GammaSpace.constantLevels W' ⟶ Canon.GammaSpace.constantLevels W :=
    Functor.whiskerLeft (CategoryTheory.Prod.snd _ _) f
  have h := NatTrans.congr_app (MonoidalClosed.id_tensor_pre_app_comp_ev f' Z) p
  have e₁ : ((MonoidalClosed.pre f').app Z).app p ≫
      CartesianMonoidalCategory.lift (SSet.const w) (𝟙 _) =
      CartesianMonoidalCategory.lift (SSet.const w) (𝟙 _) ≫
        ((Canon.GammaSpace.constantLevels W') ◁ (MonoidalClosed.pre f').app Z).app p := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [SSet.comp_const]
    · simp
  have e₂ : CartesianMonoidalCategory.lift (SSet.const w) (𝟙 _) ≫
      (f' ▷ (CobordismLow.Powers.cotensor Z W)).app p =
      CartesianMonoidalCategory.lift (SSet.const ((f.app p.2).app _ w)) (𝟙 _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [f', SSet.const_comp]
    · simp
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e₂)))))

/-- A place of the first row, with the height of a pair. -/
abbrev evalPlace (q : Fin 2 → SimplexCategory) (a : Fin 1 → SimplexCategory) :
    Fin 3 → SimplexCategory :=
  (appendZeroFunctor 2 1).obj
    (rowEntries.obj (op (lastEntry.obj q), (((1 : ℕ) : SegalGamma), op a))).2.unop

/-- Forgetting the height. -/
def evalCollapse (q : Fin 2 → SimplexCategory) (a : Fin 1 → SimplexCategory) :
    evalPlace q a ⟶ (appendZeroFunctor 2 1).obj (rowPlace.obj a) :=
  (appendZeroFunctor 2 1).map fun i ↦ match i with
    | 0 => 𝟙 (a 0)
    | 1 => SimplexCategory.const (q 1) ⦋0⦌ 0

/-- The height read in the grid with no top direction. -/
def evalGeneric (q : Fin 2 → SimplexCategory) (a : Fin 1 → SimplexCategory) :
    evalPlace q a ⟶ gridIndex.obj (colLevels.obj q) := fun i ↦ match i with
  | 0 => SimplexCategory.const (a 0) ⦋0⦌ 0
  | 1 => 𝟙 (q 1)
  | 2 => SimplexCategory.const ⦋0⦌ ⦋0⦌ 0

/-- The rows of the grid powers with no top direction. -/
abbrev gridRows :
    (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) :=
  colLevels.op ⋙ gridPower Z ⋙ Codiagonal.rowCellsFunctor

/-- The evaluation at one place. -/
def gridEvalAt (q : (Fin 2 → SimplexCategory)ᵒᵖ) (m : SegalGamma)
    (a : (Fin 1 → SimplexCategory)ᵒᵖ) :
    (((gridRows Z).obj q).obj m).obj a ⟶
      ((((lastEntry.op ⋙ rowsAt (firstTwo.obj Z)).obj q)).obj m).obj a :=
  (CobordismLow.Powers.cotensor Z
      (representables.obj (gridIndex.obj (colLevels.obj q.unop)))).map
    (X := (HigherCat.Bridge.toCanonGamma.obj m,
      op ((appendZeroFunctor 2 1).obj (rowPlace.obj a.unop))))
    (Y := (HigherCat.Bridge.toCanonGamma.obj m, op (evalPlace q.unop a.unop)))
    (𝟙 _, (evalCollapse q.unop a.unop).op) ≫
  CobordismLow.Powers.evalPow Z _
    (HigherCat.Bridge.toCanonGamma.obj m, op (evalPlace q.unop a.unop))
    (evalGeneric q.unop a.unop)

/-- The maps of the first two directions are those of the target at the appended indices. -/
theorem uncurry_firstTwo_map (P : Canon.GammaSpace.{0} 3) {d d' : CobordismLow.Local.Index 2}
    (u : d ⟶ d') :
    (Functor.uncurry.obj (firstTwo.obj P)).map u =
      P.map (X := (HigherCat.Bridge.toCanonGamma.obj d.1,
          (appendZeroFunctor 2 1).op.obj d.2))
        (Y := (HigherCat.Bridge.toCanonGamma.obj d'.1, (appendZeroFunctor 2 1).op.obj d'.2))
        (HigherCat.Bridge.toCanonGamma.map u.1, (appendZeroFunctor 2 1).op.map u.2) := by
  change P.map _ ≫ P.map _ = _
  rw [← P.map_comp]
  exact congrArg P.map (Prod.ext (Category.comp_id _) (Category.id_comp _))

/-- The evaluation commutes with a map of places which keeps the height. -/
theorem gridEvalAt_map (q : (Fin 2 → SimplexCategory)ᵒᵖ) {m m' : SegalGamma}
    {a a' : (Fin 1 → SimplexCategory)ᵒᵖ} (x : (m, a) ⟶ (m', a')) :
    (Functor.uncurry.obj ((gridRows Z).obj q)).map x ≫ gridEvalAt Z q m' a' =
      gridEvalAt Z q m a ≫
        (Functor.uncurry.obj ((lastEntry.op ⋙ rowsAt (firstTwo.obj Z)).obj q)).map x := by
  let P := CobordismLow.Powers.cotensor Z
    (representables.obj (gridIndex.obj (colLevels.obj q.unop)))
  let G := Functor.uncurry.obj (firstTwo.obj Z)
  let s₀ := lastEntry.op.obj q
  have hs : (Functor.uncurry.obj ((gridRows Z).obj q)).map x =
      (Functor.uncurry.obj (firstTwo.obj P)).map
        (X := (m, op (rowPlace.obj a.unop))) (Y := (m', op (rowPlace.obj a'.unop)))
        (x.1, rowPlace.op.map x.2) := rfl
  have ht : (Functor.uncurry.obj ((lastEntry.op ⋙ rowsAt (firstTwo.obj Z)).obj q)).map x =
      G.map (rowEntries.map (X := (s₀, (m, a))) (Y := (s₀, (m', a'))) (𝟙 s₀, x)) := by
    change G.map _ ≫ G.map _ = _
    rw [← G.map_comp, ← Functor.map_comp]
    exact congrArg (fun t ↦ G.map (rowEntries.map t)) (Prod.ext (Category.comp_id _)
      (Prod.ext (Category.comp_id _) (Category.id_comp _)))
  rw [hs, ht, uncurry_firstTwo_map, uncurry_firstTwo_map]
  let j : (m : SegalGamma) → (Fin 3 → SimplexCategory) →
      Canon.SegalGamma × (Canon.MultiSimplex 3)ᵒᵖ :=
    fun m k ↦ (HigherCat.Bridge.toCanonGamma.obj m, op k)
  let X : j m ((appendZeroFunctor 2 1).obj (rowPlace.obj a.unop)) ⟶
      j m' ((appendZeroFunctor 2 1).obj (rowPlace.obj a'.unop)) :=
    (HigherCat.Bridge.toCanonGamma.map x.1,
      (appendZeroFunctor 2 1).op.map (rowPlace.op.map x.2))
  let Y : j m (evalPlace q.unop a.unop) ⟶ j m' (evalPlace q.unop a'.unop) :=
    (HigherCat.Bridge.toCanonGamma.map
        (rowEntries.map (X := (s₀, (m, a))) (Y := (s₀, (m', a'))) (𝟙 s₀, x)).1,
      (appendZeroFunctor 2 1).op.map
        (rowEntries.map (X := (s₀, (m, a))) (Y := (s₀, (m', a'))) (𝟙 s₀, x)).2)
  let c : j m ((appendZeroFunctor 2 1).obj (rowPlace.obj a.unop)) ⟶
      j m (evalPlace q.unop a.unop) := (𝟙 _, (evalCollapse q.unop a.unop).op)
  let c' : j m' ((appendZeroFunctor 2 1).obj (rowPlace.obj a'.unop)) ⟶
      j m' (evalPlace q.unop a'.unop) := (𝟙 _, (evalCollapse q.unop a'.unop).op)
  have h : P.map X ≫ P.map c' = P.map c ≫ P.map Y := by
    rw [← P.map_comp, ← P.map_comp]
    refine congrArg P.map (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) ?_)
    refine Quiver.Hom.unop_inj (funext fun i ↦ ?_)
    fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
  have he := CobordismLow.Powers.map_comp_evalPow Z
    (W := representables.obj (gridIndex.obj (colLevels.obj q.unop))) Y
    (w := evalGeneric q.unop a.unop) (w' := evalGeneric q.unop a'.unop)
    (funext fun i ↦ by fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
    ((Category.assoc _ _ _).trans ((congrArg (P.map c ≫ ·) he).trans (Category.assoc _ _ _).symm)))

/-- The evaluation is natural in the label and the place. -/
def gridEvalRow (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (gridRows Z).obj q ⟶ (lastEntry.op ⋙ rowsAt (firstTwo.obj Z)).obj q where
  app m :=
    { app := gridEvalAt Z q m
      naturality := fun a b u ↦ by
        have h := gridEvalAt_map Z q (m := m) (m' := m) (a := a) (a' := b) (𝟙 m, u)
        simp only [Functor.uncurry_obj_map, CategoryTheory.Functor.map_id, NatTrans.id_app,
          Category.id_comp] at h
        exact h }
  naturality m m' f := by
    refine NatTrans.ext (funext fun a ↦ ?_)
    have h := gridEvalAt_map Z q (m := m) (m' := m') (a := a) (a' := a) (f, 𝟙 a)
    simp only [Functor.uncurry_obj_map, CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact h

/-- **The evaluation of the rows of the grid powers.** -/
def gridEval : gridRows Z ⟶ lastEntry.op ⋙ rowsAt (firstTwo.obj Z) where
  app := gridEvalRow Z
  naturality q q' u := by
    refine NatTrans.ext (funext fun m ↦ NatTrans.ext (funext fun a ↦ ?_))
    let G := Functor.uncurry.obj (firstTwo.obj Z)
    let g := gridIndex.map (colLevels.map u.unop)
    let v := rowEntries.map (X := (lastEntry.op.obj q, (m, a))) (Y := (lastEntry.op.obj q', (m, a)))
      (lastEntry.op.map u, 𝟙 (m, a))
    have ht : (((lastEntry.op ⋙ rowsAt (firstTwo.obj Z)).map u).app m).app a = G.map v := rfl
    let j : (Fin 3 → SimplexCategory) → Canon.SegalGamma × (Canon.MultiSimplex 3)ᵒᵖ :=
      fun k ↦ (HigherCat.Bridge.toCanonGamma.obj m, op k)
    let P := CobordismLow.Powers.cotensor Z
      (representables.obj (gridIndex.obj (colLevels.obj q.unop)))
    let π := (MonoidalClosed.pre (Functor.whiskerLeft (CategoryTheory.Prod.snd _ _)
      (representables.map g) : Canon.GammaSpace.constantLevels
        (representables.obj (gridIndex.obj (colLevels.obj q'.unop))) ⟶
          Canon.GammaSpace.constantLevels
            (representables.obj (gridIndex.obj (colLevels.obj q.unop))))).app Z
    let c : j ((appendZeroFunctor 2 1).obj (rowPlace.obj a.unop)) ⟶
        j (evalPlace q.unop a.unop) := (𝟙 _, (evalCollapse q.unop a.unop).op)
    let c' : j ((appendZeroFunctor 2 1).obj (rowPlace.obj a.unop)) ⟶
        j (evalPlace q'.unop a.unop) := (𝟙 _, (evalCollapse q'.unop a.unop).op)
    let Y : j (evalPlace q.unop a.unop) ⟶ j (evalPlace q'.unop a.unop) :=
      (HigherCat.Bridge.toCanonGamma.map v.1, (appendZeroFunctor 2 1).op.map v.2)
    have hY : G.map v = Z.map Y := uncurry_firstTwo_map Z v
    have hc : c ≫ Y = c' := by
      refine Prod.ext ?_ (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
      · exact (Category.id_comp _).trans (HigherCat.Bridge.toCanonGamma.map_id _)
      · fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
    have he := CobordismLow.Powers.map_comp_evalPow Z
      (W := representables.obj (gridIndex.obj (colLevels.obj q.unop))) Y
      (w := evalGeneric q.unop a.unop)
      (w' := evalGeneric q'.unop a.unop ≫ g)
      (funext fun i ↦ by fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))
    have hp := pre_comp_evalPow Z (representables.map g) (j (evalPlace q'.unop a.unop))
      (evalGeneric q'.unop a.unop)
    refine Eq.trans ?_ (congrArg (gridEvalAt Z q m a ≫ ·) (ht.trans hY)).symm
    refine Eq.trans ?_ (Category.assoc (P.map c) _ (Z.map Y)).symm
    refine Eq.trans ?_ ((congrArg (P.map c ≫ ·) he.symm).trans rfl).symm
    refine Eq.trans ?_ ((congrArg (· ≫ _) (P.map_comp c Y)).trans (Category.assoc _ _ _))
    rw [hc]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (π.naturality c').symm).trans
      ((Category.assoc _ _ _).trans (congrArg (P.map c' ≫ ·) hp)))

/-- The bases over the strict grids, in the total spaces of the rows of the target. -/
def baseEval : colLevels.op ⋙ gridBase Z ⟶
    lastEntry.op ⋙ rowsAt (firstTwo.obj Z) ⋙ Codiagonal.constantColumnsFunctor ⋙
      Codiagonal.totalFunctor :=
  Functor.whiskerRight (gridEval Z) (Codiagonal.constantColumnsFunctor ⋙ Codiagonal.totalFunctor)

/-- The levels with the base pinned lie over the bases over the strict grids. -/
def basePinnedBase : basePinned Z ⟶ byLength.obj (colLevels.op ⋙ gridBase Z) :=
  Functor.curry.map (Functor.curry.map (hoPullbackFunctor.snd _ _) ≫
      (Functor.currying.unitIso.app _).inv) ≫
    (Functor.currying.unitIso.app _).inv

/-- The map of total spaces of an identity disappears from a composite. -/
theorem diagramMap_id_app_comp (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
    (x : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ) {W : SSet.{0}}
    (g : (Codiagonal.diagram C).obj x ⟶ W) :
    (Codiagonal.diagramMap (𝟙 C)).app x ≫ g = g :=
  (congrArg (· ≫ g) (NatTrans.congr_app (diagramFunctor.map_id C) x)).trans (Category.id_comp g)

/-- The total spaces of the rows, by the length of the chains, form the base family. -/
def baseRelabel (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    (byLength.obj (lastEntry.op ⋙ rowsAt C ⋙ Codiagonal.constantColumnsFunctor ⋙
      Codiagonal.totalFunctor)).flip ⟶ baseFamily C where
  app n :=
    { app := fun r ↦
        { app := fun q ↦ 𝟙 _
          naturality := fun q q' u ↦ by
            refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
            simp [byLength, baseColumns, swapEntries, Codiagonal.totalFunctor, Codiagonal.map,
              diagramFunctor]
            rfl }
      naturality := fun r r' f ↦ by
        refine NatTrans.ext (funext fun q ↦ (Category.comp_id _).trans
          (Eq.trans ?_ (Category.id_comp _).symm))
        simp [byLength, baseColumns, swapEntries, Codiagonal.totalFunctor, Codiagonal.obj,
          diagramFunctor]
        exact (diagramMap_id_app_comp _ _ _).symm }
  naturality n n' φ := by
    refine NatTrans.ext (funext fun r ↦ NatTrans.ext (funext fun q ↦ (Category.comp_id _).trans
      (Eq.trans ?_ (Category.id_comp _).symm)))
    simp [byLength, baseColumns, swapEntries, Codiagonal.totalFunctor, Codiagonal.obj,
      diagramFunctor]
    exact (diagramMap_id_app_comp _ _ _).symm

/-- The levels project to the base family. -/
def levelsBase : levels Z ⟶ baseFamily (firstTwo.obj Z) :=
  (flipFunctor _ _ _).map (Functor.whiskerLeft (basePinned Z) (restrictObjectsι 2) ≫
      (Functor.rightUnitor _).hom ≫ basePinnedBase Z ≫ byLength.map (baseEval Z)) ≫
    baseRelabel (firstTwo.obj Z)

/-- **The projection of the two-level lax coslice to the base.** -/
def forget : familyObj (levels Z) ⟶ doubleBase (firstTwo.obj Z) :=
  Functor.curry.map (Functor.whiskerLeft entries
    (Functor.uncurry.map (Functor.whiskerRight (levelsBase Z) diagramFunctor)))

end FusionFieldTheory.CosliceTwo
