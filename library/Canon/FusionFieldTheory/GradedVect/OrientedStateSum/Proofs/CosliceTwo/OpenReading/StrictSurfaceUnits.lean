/-
The inputs of the homotopy of natural surfaces to rows: the point, classes of rows and ends on legs.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SurfaceRowsHomotopy

/-!
# The point of surfaces in a hub

Values strict at the point of a surface whose base is the closed point read that point, in a hub
under the base, as the unit of a cell.  A homotopy of lines gives one class of rows, and arrows at
objects compared with edges on legs have the points of those objects as their ends there.  These
are the inputs of `exists_surfaceRowsHomotopy`.

## Main results

* `FusionFieldTheory.CosliceTwo.surfacePoint_value_unit`: **the point is a unit.**
* `FusionFieldTheory.CosliceTwo.sameClass_rows_of_homotopy`: **classes of rows.**
* `FusionFieldTheory.CosliceTwo.toLegsHom_snd`: **the ends on the legs.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (toUnit toUnit_unique)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {Z : Canon.GammaSpace.{0} 3} {z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {p : ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋0⦌)) _⦋0⦌}
  {y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌}
  {U X : NUpleSimplicialSpace.{0} 3} {u : U ⟶ X}

/-- **The point of a surface is a unit**: strict values with the closed point as base read it in a
hub as the unit of the image of the unit step. -/
theorem surfacePoint_value_unit
    (V : SquareValues (endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀)))
      (closedSteps (Z := Z) 1 (unitStep y 1)))
    (hbase : V.base = ((closedStepsPoint 1 (unitStep y 1)).app (op (zeroIndex 2))).app (op ⦋0⦌)
      PUnit.unit)
    (hV : chainsInto ◁ surfacePointOf p ≫ V.value = toUnit _ ≫ pointMapOf _ V.base)
    (α : (HigherCat.Bridge.ofGammaSpace Z).obj ((0 : ℕ) : SegalGamma) ⟶ U)
    (β : (HigherCat.Bridge.ofGammaSpace Z).obj ((1 : ℕ) : SegalGamma) ⟶ X)
    (hαβ : (HigherCat.Bridge.ofGammaSpace Z).map (SegalGamma.unitHom (1 : ℕ)) ≫ β = α ≫ u) :
    ((surfacePointOf p ≫ atChain 0 _ ≫ V.value) ≫
        closedHubMap (m := 1) (y := y) (p := endsPoint 1 (unitStep y 1)) rfl ≫
          Functor.whiskerLeft hubPlace.op (relHomMap α β hαβ)).app (op (zeroIndex 2)) =
      SSet.const (((relUnit u).app (hubPlace.op.obj (op (zeroIndex 2)))).app (op ⦋0⦌)
        ((((curryMap α).app (op ⦋1⦌)).app (hubPlace.op.obj (op (zeroIndex 2)))).app (op ⦋0⦌)
          (((hubIso Z 0 ⦋1⦌).hom.app (op (zeroIndex 2))).app (op ⦋0⦌) y))) := by
  let k := hubPlace.op.obj (op (zeroIndex 2))
  have e₁ : surfacePointOf p ≫ atChain 0 _ ≫ V.value = pointMapOf _ V.base := by
    rw [← Category.assoc, ← atChain_naturality, Category.assoc, hV, ← Category.assoc,
      toUnit_unique (atChain 0 _ ≫ toUnit _) (𝟙 _), Category.id_comp]
  have e₂ : (closedStepsPoint 1 (unitStep y 1)).app (op (zeroIndex 2)) =
      SSet.const V.base := by
    rw [hbase]
    exact NatTrans.congr_app (eq_pointMapOf _) (op (zeroIndex 2)) |>.trans (pointMapOf_zero _)
  have h := closedStepsPoint_hubLabel (Z := Z) (m := 1) (y := y)
  rw [e₁]
  change (pointMapOf _ V.base).app _ ≫
    (closedHubMap (m := 1) (y := y) (p := endsPoint 1 (unitStep y 1)) rfl).app _ ≫
      (relHomMap α β hαβ).app k = _
  rw [pointMapOf_zero, ← e₂]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (relHomMap α β hαβ).app k) h).trans ?_
  have e₃ := NatTrans.congr_app (relUnit_comp_relHomMap α β hαβ) k
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₃).trans ?_)
  refine (congrArg (· ≫ _) (SSet.const_comp _ _)).trans ?_
  exact SSet.const_comp _ _

variable {Up Xp : NUpleSimplicialSpace.{0} 2} {uP : Up ⟶ Xp}

/-- **Classes of rows**: lines joined by a homotopy have rows in one class. -/
theorem sameClass_rows_of_homotopy {A B : lineDiagram uP ⟶ lineDiagram (truncatedMap u)}
    (H : lineDiagram uP ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ lineDiagram (truncatedMap u))
    (h₀ : ∀ n, SSet.ι₀ ≫ H.app n = A.app n) (h₁ : ∀ n, SSet.ι₁ ≫ H.app n = B.app n) :
    SameClass (A ≫ hubRows u) (B ≫ hubRows u) :=
  Canon.mapSpace.π₀_mk_ofHom_comp_right
    (Canon.mapSpace.π₀_mk_ofHom_of_homotopy (u := A) (v := B) H h₀ h₁) (hubRows u)

/-- **The ends of arrows on legs** are the points of their objects there. -/
theorem toLegsHom_snd {X₂ : NUpleSimplicialSpace.{0} 2} {x x' : X₂.Obj}
    {F : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {l : F ⟶ X₂.curry _⦋0⦌}
    {cx cx' : (Functor.const _).obj Δ[0] ⟶ F}
    (hx : cx ≫ l = X₂.objPoint x ≫ (curryMap (𝟙 X₂)).app (op ⦋0⦌))
    (hx' : cx' ≫ l = X₂.objPoint x' ≫ (curryMap (𝟙 X₂)).app (op ⦋0⦌)) {W : SSet.{0}}
    (σ : W ⟶ (X₂.homSpace x x').obj (op (zeroIndex 1)))
    {z z' : (F.obj (op (zeroIndex 1))) _⦋0⦌} (hz : cx.app (op (zeroIndex 1)) = SSet.const z)
    (hz' : cx'.app (op (zeroIndex 1)) = SSet.const z') :
    (σ ≫ (Handles.toLegsHom (𝟙 X₂) hx hx').app (op (zeroIndex 1))) ≫ hoPullback.snd _ _ =
      CartesianMonoidalCategory.lift (SSet.const z) (SSet.const z') := by
  have e₁ : (Handles.toLegsHom (𝟙 X₂) hx hx').app (op (zeroIndex 1)) ≫ hoPullback.snd _ _ =
      hoPullback.snd _ _ ≫ (CartesianMonoidalCategory.lift cx cx').app (op (zeroIndex 1)) :=
    hoPullback.map_snd _ _ _ (NatTrans.congr_app (ends_comp_tensorHom (𝟙 X₂)) _)
      (NatTrans.congr_app (show CartesianMonoidalCategory.lift (X₂.objPoint x) (X₂.objPoint x') ≫
          ((curryMap (𝟙 X₂)).app (op ⦋0⦌) ⊗ₘ (curryMap (𝟙 X₂)).app (op ⦋0⦌)) =
            CartesianMonoidalCategory.lift cx cx' ≫ (l ⊗ₘ l) from by simp [hx, hx']) _)
  refine (Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) e₁).trans
    ((Category.assoc _ _ _).symm.trans ?_))
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [CartesianMonoidalCategory.lift_fst]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      ((CartesianMonoidalCategory.lift_fst _ _).trans hz)).trans (SSet.comp_const _ _))
  · rw [CartesianMonoidalCategory.lift_snd]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      ((CartesianMonoidalCategory.lift_snd _ _).trans hz')).trans (SSet.comp_const _ _))

end FusionFieldTheory.CosliceTwo
