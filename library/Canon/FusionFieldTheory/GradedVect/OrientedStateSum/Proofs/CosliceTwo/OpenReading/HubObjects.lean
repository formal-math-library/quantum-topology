/-
The object of a strict point in the hub of a model.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.StrictBaseValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedTheta
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.UnitCircle
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.HubLabels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ExactArrows
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.EdgePins
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SurfaceReading


/-!
# The object of a point in a hub

Values which are the base at a point give it the mark of the base.  The hub of a model carries
that mark to an object on the empty leg, and the circle of the point is an equivalence.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_markObj_closedStepsPoint`: the closed point lies on the
  empty leg.
* `FusionFieldTheory.CosliceTwo.SquareValues.exists_hubObject`: **the object of the point.**
* `FusionFieldTheory.CosliceTwo.SquareValues.isInvertible_pointCircle_of_strict`: **its circle.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open CartesianMonoidalCategory (toUnit toUnit_unique)
open CobordismGeneral.Algebras (markObj markIndexHom)
open FusionFieldTheory.Dualizable (objMark pt isMarked_cells)
open FusionFieldTheory.Handles (markMapToHub modelHub surfaceEmptyLeg)
open FusionFieldTheory.Codiagonal (IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- **The mark of a point, read in a hub**, is that of the image of the point. -/
theorem exists_markObj_hubReading {C : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    {X : NUpleSimplicialSpace.{0} 2} (ψ : C ⟶ hubPlace.op ⋙ X) (a : (C.obj (op (zeroIndex 2))) _⦋0⦌) :
    ∃ θ : zeroIndex 2 ⟶ hubPlace.obj (zeroIndex 2),
      markObj X (mapPoint (hubReading ψ)
        (show levelPoint (stepSpace C) 0 from
          (C.map (toZero (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌)).op).app (op ⦋0⦌) a)) =
      (X.map θ.op).app (op ⦋0⦌) ((ψ.app (op (zeroIndex 2))).app (op ⦋0⦌) a) := by
  refine ⟨markIndexHom 0 ≫ (hubShift ⦋0⦌ ⦋0⦌).hom ≫ hubPlace.map (toZero (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌)), ?_⟩
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (ψ.naturality (toZero (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌)).op) (op ⦋0⦌)) a
  rw [op_comp, op_comp, X.map_comp, X.map_comp]
  exact congrArg (fun t => (X.map (markIndexHom 0).op).app (op ⦋0⦌)
    ((X.map (hubShift ⦋0⦌ ⦋0⦌).hom.op).app (op ⦋0⦌) t)) h

/-- Objects of marks follow maps. -/
theorem markObj_mapPoint_cellsMap {X X' : NUpleSimplicialSpace.{0} 2} (φ : X ⟶ X')
    (μ : levelPoint (X.cells 1) 0) :
    markObj X' (mapPoint (HigherCat.Bridge.cellsMap 1 φ) μ) = objMap φ (markObj X μ) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app
    (φ.naturality (markIndexHom 0).op) (op ⦋0⦌)) μ).symm

/-- Equal composites agree at a point. -/
theorem apply_eq_of_eq_comp {W A B B' : SSet.{0}} {f : W ⟶ A} {g : A ⟶ B} {f' : W ⟶ B'}
    {g' : B' ⟶ B} (h : f ≫ g = f' ≫ g') (x : W _⦋0⦌) :
    g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x) = g'.app (op ⦋0⦌) (f'.app (op ⦋0⦌) x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) x

/-- A point which reads on the unit leg is carried to an object of the unit leg. -/
theorem exists_markObj_point {U X U' X' : NUpleSimplicialSpace.{0} 3} {u : U ⟶ X} {u' : U' ⟶ X'}
    (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u')
    {C : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (ψ : C ⟶ hubPlace.op ⋙ relHom u)
    {W : SSet.{0}} (c : W ⟶ C.obj (op (zeroIndex 2))) (t : W _⦋0⦌)
    {w₀ : W ⟶ (U.curry _⦋1⦌).obj (hubPlace.op.obj (op (zeroIndex 2)))}
    (hc : c ≫ ψ.app (op (zeroIndex 2)) =
      w₀ ≫ (relUnit u).app (hubPlace.op.obj (op (zeroIndex 2)))) :
    ∃ θ : zeroIndex 2 ⟶ hubPlace.obj (zeroIndex 2),
      markObj (relHom u') (mapPoint (hubReading ψ ≫ HigherCat.Bridge.cellsMap 1 (relHomMap a b h))
        (show levelPoint (stepSpace C) 0 from
          (C.map (toZero (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌)).op).app (op ⦋0⦌) (c.app (op ⦋0⦌) t))) =
      objMap (relUnit u') (objMap ((curryMap a).app (op ⦋1⦌))
        (((U.curry _⦋1⦌).map θ.op).app (op ⦋0⦌) (w₀.app (op ⦋0⦌) t))) := by
  obtain ⟨θ, hθ⟩ := exists_markObj_hubReading ψ (c.app (op ⦋0⦌) t)
  let w₁ : (U.curry _⦋1⦌).Obj := ((U.curry _⦋1⦌).map θ.op).app (op ⦋0⦌) (w₀.app (op ⦋0⦌) t)
  refine ⟨θ, ?_⟩
  have h₂ : ((relHom u).map θ.op).app (op ⦋0⦌)
      (((relUnit u).app (hubPlace.op.obj (op (zeroIndex 2)))).app (op ⦋0⦌) (w₀.app (op ⦋0⦌) t)) =
      objMap (relUnit u) w₁ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app ((relUnit u).naturality θ.op) (op ⦋0⦌))
      (w₀.app (op ⦋0⦌) t)).symm
  refine (markObj_mapPoint_cellsMap (relHomMap a b h) (mapPoint (hubReading ψ) _)).trans ?_
  refine (congrArg (objMap (relHomMap a b h))
    (hθ.trans ((congrArg _ (apply_eq_of_eq_comp hc t)).trans h₂))).trans ?_
  exact congrArg (fun t => objMap t w₁) (relUnit_comp_relHomMap a b h)

/-- The cell of the empty leg at which a model reads the closed point. -/
abbrev closedHubCell {Z : Canon.GammaSpace.{0} 3} {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (ω : HigherCat.Bridge.ofGammaSpace Z ⟶ F)
    (y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌) :
    (((F.obj (0 : ℕ)).curry _⦋1⦌).obj (hubPlace.op.obj (op (zeroIndex 2)))) _⦋0⦌ :=
  (((curryMap (ω.app (0 : ℕ))).app (op ⦋1⦌)).app (hubPlace.op.obj (op (zeroIndex 2)))).app (op ⦋0⦌)
    (((hubIso Z 0 ⦋1⦌).hom.app (op (zeroIndex 2))).app (op ⦋0⦌) y)

/-- **The closed point lies on the empty leg of the model.** -/
theorem exists_markObj_closedStepsPoint {Z : Canon.GammaSpace.{0} 3}
    {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ω : HigherCat.Bridge.ofGammaSpace Z ⟶ F)
    (y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌) :
    ∃ θ : zeroIndex 2 ⟶ hubPlace.obj (zeroIndex 2),
      markObj (Handles.modelHub F) (mapPoint (hubLabel 1 y ≫ HigherCat.Bridge.cellsMap 1
          (relHomMap (ω.app (0 : ℕ)) (ω.app (1 : ℕ)) (ω.naturality _)))
        (show levelPoint (stepSpace (closedSteps (Z := Z) 1 (unitStep y 1))) 0 from
          ((closedSteps (Z := Z) 1 (unitStep y 1)).map (toZero (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌)).op).app (op ⦋0⦌)
            (((closedStepsPoint 1 (unitStep y 1)).app (op (zeroIndex 2))).app (op ⦋0⦌) PUnit.unit))) =
      objMap (relUnit (F.map (SegalGamma.unitHom (1 : ℕ))))
        ((((F.obj (0 : ℕ)).curry _⦋1⦌).map θ.op).app (op ⦋0⦌) (closedHubCell ω y)) := by
  obtain ⟨θ, hθ⟩ := exists_markObj_point (W := 𝟙_ SSet.{0}) (ω.app (0 : ℕ)) (ω.app (1 : ℕ))
    (ω.naturality _) _ _ PUnit.unit (closedStepsPoint_hubLabel y)
  let z := ((hubIso Z 0 ⦋1⦌).hom.app (op (zeroIndex 2))).app (op ⦋0⦌) y
  refine ⟨θ, hθ.trans (congrArg (objMap (relUnit (F.map (SegalGamma.unitHom (1 : ℕ))))) ?_)⟩
  have hn := ConcreteCategory.congr_hom (NatTrans.congr_app
    (((curryMap (ω.app (0 : ℕ))).app (op ⦋1⦌)).naturality θ.op) (op ⦋0⦌)) z
  have hc : ((SSet.const y : 𝟙_ SSet.{0} ⟶ _) ≫
      (hubIso Z 0 ⦋1⦌).hom.app (op (zeroIndex 2))).app (op ⦋0⦌) PUnit.unit =
      z := by
    rw [SSet.const_comp]
    simp [SSet.const_app, z]
  rw [hc]
  exact hn

namespace SquareValues

variable {Z : Canon.GammaSpace.{0} 3} {z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌}
  (V : SquareValues (endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀)))
    (closedSteps (Z := Z) 1 (unitStep y 1)))
  {p : ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋0⦌)) _⦋0⦌}
  (hstrict : chainsInto ◁ surfacePointOf p ≫ V.value = toUnit _ ≫ pointMapOf _ V.base)

include hstrict in
/-- The object of a strict point has the mark of the base. -/
theorem mark_pointObj_of_strict {hW : IsMarked (pinnedMark (stepSpace
    (closedSteps (Z := Z) 1 (unitStep y 1))))} :
    (V.pointObj (hW := hW) p).mark =
      ((closedSteps (Z := Z) 1 (unitStep y 1)).map
        (toZero (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌)).op).app (op ⦋0⦌) V.base := by
  let T := 𝟙_ ((Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0})
  let x : T ⟶ endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀)) := surfacePointOf p
  have h : x ≫ atChain 0 _ ≫ V.value = pointMapOf _ V.base := by
    rw [← Category.assoc, ← atChain_naturality, Category.assoc, hstrict, ← Category.assoc,
      toUnit_unique (atChain 0 T ≫ toUnit _) (𝟙 T), Category.id_comp]
  refine (V.pointMark_eq).symm.trans ((V.markOfMap_value
    (markOfMap_pointMapOf_vertex _)).symm.trans ((congrArg markOfMap h).trans ?_))
  exact congrArg _ (const_app_vertex _ _)

variable {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (ω : HigherCat.Bridge.ofGammaSpace Z ⟶ F) (hH : IsCompleteNFoldSegal (modelHub F))

include hstrict in
/-- **The object of a strict point in the hub**, on the empty leg. -/
theorem exists_hubObject
    (hr : ∀ a, IsSegalSpace ((stepSpace (closedSteps (Z := Z) 1 (unitStep y 1))).obj a))
    (hc : ∀ b, IsSegalSpace
      (stepSpace (closedSteps (Z := Z) 1 (unitStep y 1)) ⋙ (evaluation _ _).obj b))
    (hb : V.base = ((closedStepsPoint 1 (unitStep y 1)).app (op (zeroIndex 2))).app (op ⦋0⦌)
      PUnit.unit) :
    ∃ (u : (modelHub F).Obj)
      (c : (Functor.const _).obj Δ[0] ⟶ ((F.obj (0 : ℕ)).curry _⦋1⦌).curry _⦋0⦌),
      c ≫ surfaceEmptyLeg F = (modelHub F).objPoint u ≫
          (curryMap (𝟙 (modelHub F))).app (op ⦋0⦌) ∧
        (markMapToHub hH hr hc (hubLabel 1 y ≫ HigherCat.Bridge.cellsMap 1
          (relHomMap (ω.app (0 : ℕ)) (ω.app (1 : ℕ)) (ω.naturality _)))).pseudofunctor.obj
            (V.pointObj p) = pt hH u ∧
        ∀ q : (consFunctor 1).obj (⦋0⦌, zeroIndex 1) ⟶ hubPlace.obj (zeroIndex 2),
          c.app (op (zeroIndex 1)) = SSet.const
            (((((F.obj (0 : ℕ)).curry.obj (op ⦋1⦌))).map q.op).app (op ⦋0⦌) (closedHubCell ω y)) := by
  obtain ⟨θ, hw⟩ := exists_markObj_closedStepsPoint ω y
  let w : ((F.obj (0 : ℕ)).curry _⦋1⦌).Obj :=
    (((F.obj (0 : ℕ)).curry _⦋1⦌).map θ.op).app (op ⦋0⦌) (closedHubCell ω y)
  refine ⟨objMap (relUnit (F.map (SegalGamma.unitHom (1 : ℕ)))) w,
    ((F.obj (0 : ℕ)).curry _⦋1⦌).objPoint w, ?_, ?_, fun q ↦ ?_⟩
  · rw [objPoint_comp_curryMap, objPoint_comp_curryMap]
    rfl
  · refine congrArg MarkedBicat.mk ?_
    rw [← hw]
    refine Eq.trans ?_ (Colour.objMark_markObj _).symm
    rw [← hb, ← V.mark_pointObj_of_strict hstrict (hW := isMarked_pinned hr hc)]
    rfl
  · change SSet.const ((((F.obj (0 : ℕ)).curry _⦋1⦌).map (toZero _).op).app (op ⦋0⦌) w) = _
    refine congrArg SSet.const ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (((F.obj (0 : ℕ)).curry _⦋1⦌).map_comp θ.op (toZero _).op).symm (op ⦋0⦌)) _).trans ?_)
    refine congrArg (fun t ↦ (((F.obj (0 : ℕ)).curry _⦋1⦌).map t).app (op ⦋0⦌) (closedHubCell ω y))
      (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    fin_cases i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _

include hstrict in
/-- **The circle of a strict point is an equivalence.** -/
theorem isInvertible_pointCircle_of_strict (hZ' : Canon.IsInjectivelyFibrant Z)
    {hr : ∀ a, IsSegalSpace ((stepSpace (closedSteps (Z := Z) 1 (unitStep y 1))).obj a)}
    {hc : ∀ b, IsSegalSpace
      (stepSpace (closedSteps (Z := Z) 1 (unitStep y 1)) ⋙ (evaluation _ _).obj b)} :
    CobordismLow.DimensionTwo.DualPart.IsInvertible
      (V.pointCircle (hW := isMarked_pinned hr hc) p) :=
  SquareValues.isInvertible_pointCircle (hr := hr) (hc := hc) hZ' V
    (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t)) hstrict) p PUnit.unit
    (congrArg SSet.π₀.mk (((surfaceData p).point_congr (SimplexCategory.isTerminalZero.hom_ext _ _)
      (SimplexCategory.isTerminalZero.hom_ext _ _) _ _).trans
        (markOfMap_pointMapOf_vertex ((surfaceData p).point (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _))).symm))

end SquareValues

end FusionFieldTheory.CosliceTwo
