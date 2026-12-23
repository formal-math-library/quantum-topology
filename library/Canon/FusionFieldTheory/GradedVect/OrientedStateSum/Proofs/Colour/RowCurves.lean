/-
Theories of curves from theories of the first row.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.StrictLift
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.FibreLoops
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.FirstRowForget
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.Curves
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.CurveEvaluation

/-!
# Theories of curves from theories of the first row

A theory of curves with values in the first row of a target is read in two directions along the
degeneracy in the second direction. A map of simplicial spaces to the first row, lying over a map
of targets, thus carries the lifts of a theory to the theories of curves of the target over the
image of that theory, each lift with its path. When the image of the base is the row of a theory
of curves, it is in the component of that theory.

## Main definitions

* `FusionFieldTheory.Colour.rowTheories g`: theories of the first row as theories of curves.
* `FusionFieldTheory.Colour.rowCurves`: **lifts as theories of curves over the image.**
* `FusionFieldTheory.Colour.firstRowCurves`: the lifts of the truncation as theories of curves of
  the two-level lax coslice over the base.

## Main results

* `FusionFieldTheory.Colour.rowTheories_evalAt`: their values at the cells of curves.
* `FusionFieldTheory.Colour.π₀_mk_rowTheories_rowsTheory`: **the image of the base.**
* `FusionFieldTheory.Colour.π₀_mk_firstRowCurves_base`: the base of `firstRowCurves`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism
open CobordismLow (objectIndex)
open CobordismLow.Local (Index)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.CircleValue (curves rowLevel rowUnit toRowLevel rowsTheory)
open FusionFieldTheory.Codiagonal (rowCells rowCellsFunctor cellsMap rowCollapse lifts)

noncomputable section

namespace FusionFieldTheory.Colour

/-- A first row read in two directions, degenerate in the second one. -/
def rowDegeneracy (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    forgetLast ⋙ Functor.uncurry.obj (rowCells B) ⟶ Functor.uncurry.obj B :=
  cellsMap B rowCollapse

/-- The degeneracies are natural in the target. -/
theorem rowDegeneracy_naturality {C B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (η : C ⟶ B) :
    Functor.whiskerLeft forgetLast (Functor.uncurry.map (rowCellsFunctor.map η)) ≫
        rowDegeneracy B =
      rowDegeneracy C ≫ Functor.uncurry.map η :=
  NatTrans.ext (funext fun d ↦ ((Functor.uncurry.map η).naturality
    (X := (Codiagonal.onLevels Codiagonal.rowLevels).obj d) (Y := d)
    (𝟙 d.1, (rowCollapse.app d.2.unop).op)).symm)

/-- **Theories of the first row as theories of curves.** -/
def rowTheories {X : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (g : X ⟶ rowCells B) :
    coherentNat curves (Functor.uncurry.obj X) ⟶
      coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj B) :=
  coherentNat.reindex forgetLast curves (Functor.uncurry.obj X) ≫
    coherentNat.postcomp _ (Functor.whiskerLeft forgetLast (Functor.uncurry.map g) ≫
      rowDegeneracy B)

/-- The theory of a map to the row has at a cell of curves the value of the given theory under
that cell, degenerate in the second direction. -/
theorem rowTheories_evalAt {X : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (g : X ⟶ rowCells B) (d : Index 2)
    (y : curves.obj (forgetLast.obj d) _⦋0⦌) :
    rowTheories g ≫ coherentNat.evalAt (F := forgetLast ⋙ curves) d y =
      coherentNat.evalAt (forgetLast.obj d) y ≫
        (Functor.uncurry.map g).app (forgetLast.obj d) ≫ (rowDegeneracy B).app d :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (coherentNat.postcomp_evalAt _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (coherentNat.reindex_evalAt forgetLast curves (Functor.uncurry.obj X) d y)).trans
        (congrArg (coherentNat.evalAt _ y ≫ ·) (NatTrans.comp_app _ _ _)))))

variable {L B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {Ψ : L ⟶ B}
  {X Y : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1} {p : X ⟶ Y} {f : X ⟶ rowCells L}
  {g : Y ⟶ rowCells B}

/-- Maps to the rows over a map of targets give theories of curves over it. -/
theorem postcomp_rowTheories (h : f ≫ rowCellsFunctor.map Ψ = p ≫ g) :
    coherentNat.postcomp curves (Functor.uncurry.map p) ≫ rowTheories g =
      rowTheories f ≫ coherentNat.postcomp _ (Functor.uncurry.map Ψ) := by
  have e : Functor.whiskerLeft forgetLast (Functor.uncurry.map p) ≫
      Functor.whiskerLeft forgetLast (Functor.uncurry.map g) =
      Functor.whiskerLeft forgetLast (Functor.uncurry.map f) ≫
        Functor.whiskerLeft forgetLast (Functor.uncurry.map (rowCellsFunctor.map Ψ)) :=
    (Functor.whiskerLeft_comp _ _ _).symm.trans ((congrArg (Functor.whiskerLeft forgetLast)
      ((Functor.map_comp _ p g).symm.trans ((congrArg Functor.uncurry.map h).symm.trans
        (Functor.map_comp _ f _)))).trans (Functor.whiskerLeft_comp _ _ _))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (coherentNat.postcomp_reindex _ _ _)).trans ((Category.assoc _ _ _).trans (Eq.trans ?_
      (Category.assoc _ _ _).symm)))
  refine congrArg (coherentNat.reindex forgetLast curves _ ≫ ·)
    (((coherentNat.postcomp_comp _ _ _).symm.trans (congrArg (coherentNat.postcomp _) ?_)).trans
      (coherentNat.postcomp_comp _ _ _))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ rowDegeneracy B) e).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (rowDegeneracy_naturality Ψ)).trans
      (Category.assoc _ _ _).symm)))

/-- **Lifts as theories of curves over the image of their base**: a lift is read in two directions
through `f`, and its path through `g`. -/
def rowCurves (h : f ≫ rowCellsFunctor.map Ψ = p ≫ g)
    (w : (coherentNat curves (Functor.uncurry.obj Y)) _⦋0⦌) :
    lifts p w ⟶ hoFiber (coherentNat.postcomp (forgetLast ⋙ curves) (Functor.uncurry.map Ψ))
      ((rowTheories g).app (op ⦋0⦌) w) :=
  hoFiber.map (rowTheories f) (rowTheories g) (postcomp_rowTheories h) w

/-- The theory of curves of a lift is that of its underlying theory. -/
theorem rowCurves_ι (h : f ≫ rowCellsFunctor.map Ψ = p ≫ g)
    (w : (coherentNat curves (Functor.uncurry.obj Y)) _⦋0⦌) :
    rowCurves h w ≫ hoFiber.ι _ _ = hoFiber.ι _ _ ≫ rowTheories f :=
  hoFiber.map_ι _ _ _ _

/-- The theory of curves of a lift has at a cell of curves the value of the lift under that cell,
degenerate in the second direction. -/
theorem rowCurves_evalAt (h : f ≫ rowCellsFunctor.map Ψ = p ≫ g)
    (w : (coherentNat curves (Functor.uncurry.obj Y)) _⦋0⦌) (d : Index 2)
    (y : curves.obj (forgetLast.obj d) _⦋0⦌) :
    rowCurves h w ≫ hoFiber.ι _ _ ≫ coherentNat.evalAt (F := forgetLast ⋙ curves) d y =
      hoFiber.ι _ _ ≫ coherentNat.evalAt (forgetLast.obj d) y ≫
        (Functor.uncurry.map f).app (forgetLast.obj d) ≫ (rowDegeneracy L).app d :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (rowCurves_ι h w)).trans
    ((Category.assoc _ _ _).trans (congrArg (hoFiber.ι _ _ ≫ ·) (rowTheories_evalAt f d y))))

/-- Lifts with constant paths give theories of curves with constant paths. -/
theorem lift_comp_rowCurves (h : f ≫ rowCellsFunctor.map Ψ = p ≫ g)
    (w : (coherentNat curves (Functor.uncurry.obj Y)) _⦋0⦌) {K : SSet.{0}}
    {a : K ⟶ coherentNat curves (Functor.uncurry.obj X)} {t : K ⟶ Δ[0]}
    (ha : a ≫ coherentNat.postcomp curves (Functor.uncurry.map p) = t ≫ SSet.const w) :
    hoPullback.lift ha ≫ rowCurves h w =
      hoPullback.lift (a := a ≫ rowTheories f) (b := t)
        (show (a ≫ rowTheories f) ≫ coherentNat.postcomp _ (Functor.uncurry.map Ψ) =
            t ≫ SSet.const ((rowTheories g).app (op ⦋0⦌) w) by
          rw [Category.assoc, ← postcomp_rowTheories h, ← Category.assoc, ha, Category.assoc,
            SSet.const_comp]) :=
  (hoPullback.lift_map ha (rowTheories f) (𝟙 _) (rowTheories g) (postcomp_rowTheories h)
    (by simp [SSet.const_comp])).trans (hoPullback.hom_ext (by simp) (by simp) (by simp))

/-- Evaluation at equal indices. -/
theorem evalAt_comp_map_eqToHom {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{0}} {d' d : D}
    (e : d' = d) (y : F.obj d _⦋0⦌) :
    coherentNat.evalAt (G := G) d' ((F.map (eqToHom e.symm)).app (op ⦋0⦌) y) ≫
        G.map (eqToHom e) = coherentNat.evalAt d y := by
  subst e
  simp

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The rows of a theory, read back in two directions, have its value at the cells over the
point. -/
theorem rowTheories_rowsTheory_evalAt
    (u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌)
    (y : curves.obj (forgetLast.obj (objectIndex 2)) _⦋0⦌) :
    (coherentNat.evalAt (F := forgetLast ⋙ curves) (objectIndex 2) y).app (op ⦋0⦌)
        ((rowTheories (𝟙 (rowCells C))).app (op ⦋0⦌) (rowsTheory u)) =
      (coherentNat.evalAt (F := forgetLast ⋙ curves) (objectIndex 2) y).app (op ⦋0⦌) u := by
  have e : rowLevel.obj (forgetLast.obj (objectIndex 2)) = objectIndex 2 := by
    refine Prod.ext rfl (congrArg op (funext fun i ↦ ?_))
    fin_cases i <;> rfl
  have hx : (toRowLevel.app (forgetLast.obj (objectIndex 2))).app (op ⦋0⦌) y =
      ((forgetLast ⋙ curves).map (eqToHom e.symm)).app (op ⦋0⦌) y := by
    have he : rowUnit.app (forgetLast.obj (objectIndex 2)) = forgetLast.map (eqToHom e.symm) :=
      Prod.ext (eqToHom_fst e.symm).symm (Quiver.Hom.unop_inj (funext fun i ↦ by
        fin_cases i
        exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))))
    exact congrArg (fun t ↦ (curves.map t).app (op ⦋0⦌) y) he
  have hm : (rowDegeneracy C).app (objectIndex 2) =
      (Functor.uncurry.obj C).map (eqToHom e) :=
    congrArg (Functor.uncurry.obj C).map (Prod.ext (eqToHom_fst e).symm
      (Quiver.Hom.unop_inj (funext fun i ↦ by
        fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)))))
  refine (congrArg (fun t ↦ t.app (op ⦋0⦌) (rowsTheory u))
    (rowTheories_evalAt (𝟙 (rowCells C)) (objectIndex 2) y)).trans ?_
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, hm]
  refine (congrArg (((Functor.uncurry.obj C).map (eqToHom e)).app (op ⦋0⦌))
    ((CircleValue.evalAt_rowsTheory u _ y).trans (congrArg
      (fun x ↦ (coherentNat.evalAt (F := forgetLast ⋙ curves) (rowLevel.obj _) x).app (op ⦋0⦌) u)
      hx))).trans ?_
  exact congrArg (fun t ↦ t.app (op ⦋0⦌) u)
    (evalAt_comp_map_eqToHom (F := forgetLast ⋙ curves) e y)

/-- **The image of the base.** For a target with duals for objects, a map to the row of a target
that extends the row of a map of targets `η` sends the image of the rows of a theory of curves to
the component of the image of that theory. -/
theorem π₀_mk_rowTheories_rowsTheory (hC : IsSymmetricMonoidalComplete C)
    (hD : AdmitsAdjoints 1 (deloopingSpace C)) {b : rowCells C ⟶ Y} (η : C ⟶ B)
    (hb : b ≫ g = rowCellsFunctor.map η)
    (u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌) :
    SSet.π₀.mk ((rowTheories g).app (op ⦋0⦌)
        ((coherentNat.postcomp curves (Functor.uncurry.map b)).app (op ⦋0⦌) (rowsTheory u))) =
      SSet.π₀.mk ((coherentNat.postcomp _ (Functor.uncurry.map η)).app (op ⦋0⦌) u) := by
  have hb' : 𝟙 _ ≫ rowCellsFunctor.map η = b ≫ g := (Category.id_comp _).trans hb.symm
  refine (congrArg (fun t ↦ SSet.π₀.mk (t.app (op ⦋0⦌) (rowsTheory u)))
    (postcomp_rowTheories hb')).trans (Bridge.π₀_mk_app_eq
      (coherentNat.postcomp _ (Functor.uncurry.map η)) ?_)
  refine ((RotationSphere.isWeakEquivalence_smoothTheory hC).comp
    (TwoDim.isWeakEquivalence_evalAt_curves hC hD)).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  have hp := coherentNat.precomp_evalAt (G := Functor.uncurry.obj C)
    RotationSphere.continuousCurves (objectIndex 2) (PBordFrGamma.point 1)
  exact congrArg SSet.π₀.mk ((congrArg (fun t ↦ t.app (op ⦋0⦌)
    ((rowTheories (𝟙 (rowCells C))).app (op ⦋0⦌) (rowsTheory u))) hp).trans
      ((rowTheories_rowsTheory_evalAt u _).trans (congrArg (fun t ↦ t.app (op ⦋0⦌) u) hp).symm))

variable (Z : Canon.GammaSpace.{0} 3) (r : CosliceTwo.doubleBase (CosliceTwo.firstTwo.obj Z) ⟶ B)

/-- The first row of the two-level lax coslice lies over that of a target under the base. -/
theorem firstRow_forget_comp :
    CosliceTwo.firstRow Z ≫ rowCellsFunctor.map (CosliceTwo.forget Z ≫ r) =
      Codiagonal.proj (CosliceTwo.firstTwo.obj Z) ≫
        CosliceTwo.zeroRowUnit (CosliceTwo.firstTwo.obj Z) ≫ rowCellsFunctor.map r :=
  (congrArg (CosliceTwo.firstRow Z ≫ ·) (rowCellsFunctor.map_comp _ _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ rowCellsFunctor.map r)
      (CosliceTwo.firstRow_forget Z)).trans (Category.assoc _ _ _)))

/-- **Lifts of the truncation as theories of curves of the two-level lax coslice**, over a target
under its base. -/
abbrev firstRowCurves
    (w : (coherentNat curves (Functor.uncurry.obj
      (Codiagonal.obj (Codiagonal.constantColumns (rowCells (CosliceTwo.firstTwo.obj Z)))))) _⦋0⦌) :
    lifts (Codiagonal.proj (CosliceTwo.firstTwo.obj Z)) w ⟶
      hoFiber (coherentNat.postcomp (forgetLast ⋙ curves)
          (Functor.uncurry.map (CosliceTwo.forget Z ≫ r)))
        ((rowTheories (CosliceTwo.zeroRowUnit _ ≫ rowCellsFunctor.map r)).app (op ⦋0⦌) w) :=
  rowCurves (firstRow_forget_comp Z r) w

/-- The base of `firstRowCurves` at the rows of a theory of curves is in the component of that
theory under the base. -/
theorem π₀_mk_firstRowCurves_base
    (hC : IsSymmetricMonoidalComplete (CosliceTwo.firstTwo.obj Z))
    (hD : AdmitsAdjoints 1 (deloopingSpace (CosliceTwo.firstTwo.obj Z)))
    (u : (coherentNat (forgetLast ⋙ curves)
      (Functor.uncurry.obj (CosliceTwo.firstTwo.obj Z))) _⦋0⦌) :
    SSet.π₀.mk ((rowTheories (CosliceTwo.zeroRowUnit _ ≫ rowCellsFunctor.map r)).app (op ⦋0⦌)
        ((coherentNat.postcomp curves (Functor.uncurry.map
          (Codiagonal.baseUnit (rowCells (CosliceTwo.firstTwo.obj Z))))).app (op ⦋0⦌)
            (rowsTheory u))) =
      SSet.π₀.mk ((coherentNat.postcomp _ (Functor.uncurry.map
        (CosliceTwo.doubleUnit _ ≫ r))).app (op ⦋0⦌) u) :=
  π₀_mk_rowTheories_rowsTheory hC hD _ ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ rowCellsFunctor.map r) (CosliceTwo.baseUnit_zeroRowUnit _)).trans
      (rowCellsFunctor.map_comp _ _).symm)) u

end FusionFieldTheory.Colour
