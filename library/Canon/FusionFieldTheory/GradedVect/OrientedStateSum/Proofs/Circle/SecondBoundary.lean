/-
The edge of a downward point in the cells of curves of a selected point.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.JoinedPins
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Selected.Point

/-!
# The second boundary

The values of a family of lifts and the shifted cells of its curves lie in one component at each
curve.  So at a selected point a 1-morphism over the cells of curves at a downward point is,
between invertible 1-morphisms, the second boundary of the cap.

## Main results

* `FusionFieldTheory.LiftFamily.π₀_mk_familyAt_joinCells`: values and cells at a curve.
* `FusionFieldTheory.SelectedPointData.exists_iso_cap_v`: **the second boundary.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory CobordismLow
  HigherBord Canon.Bordism
open TensorCat hiding IsInvertible
open HigherCat hiding cellIndex pinned mapSpace decalage
open HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionOne (openBord toListBord)
open CobordismLow.DimensionOne.Lists (familyVertex singlePoint)
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast)
open CobordismLow.Opens (fieldBord)
open FusionFieldTheory.Dualizable (labelReading)
open FusionFieldTheory.TwoDim
open FusionFieldTheory.Codiagonal (lifts proj pointIndex onLevels shiftLevels)
open FusionFieldTheory.CircleValue (curves joinCurves openCurves pointAt familyAt)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.LiftFamily

open FusionFieldTheory.Extension (cylinderFamily uncurryFamily uncurryFamily_familyHom
  whiskerLeft_cylinderFamily)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {G : Type} [Mul G] (LF : LiftFamily u p G)

/-- At each curve the values and the cells of curves of the family lie in one component. -/
theorem π₀_mk_familyAt_joinCells (r : ℕ)
    (q : (joinCurves.obj (Local.Index.mk r (cellIndex 0 0))) _⦋0⦌)
    (s : (lifts (proj C) (rowsBase u)) _⦋0⦌) :
    SSet.π₀.mk ((familyAt LF.values r q).app (op ⦋0⦌) s) =
      SSet.π₀.mk ((familyAt LF.joinCells r q).app (op ⦋0⦌) s) := by
  let V : joinCurves ⋙ tensorRight (lifts (proj C) (rowsBase u) ⊗ (Δ[1] : SSet.{0})) ⟶
      onLevels shiftLevels ⋙ model C := cylinderFamily LF.collapsing
  have hend : ∀ (e : joinCurves ⟶ joinCurves ⋙ tensorRight (Δ[1] : SSet.{0})) (i : Fin 2)
      (W : joinCurves ⋙ tensorRight (lifts (proj C) (rowsBase u)) ⟶
        onLevels shiftLevels ⋙ model C),
      (∀ d, e.app d =
        lift (𝟙 (joinCurves.obj d)) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))) →
      uncurryFamily (Y := onLevels shiftLevels ⋙ model C) (e ≫ LF.collapsing) = W →
      lift (𝟙 (lifts (proj C) (rowsBase u))) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫
        familyAt V r q = familyAt W r q := by
    intro e i W he hW
    subst hW
    refine (Category.assoc _ _ _).symm.trans ?_
    change (_ ≫ V.app _ ≫ _) = (lift _ _ ≫ _ ≫ _)
    rw [comp_lift, SSet.comp_const, Category.comp_id,
      ← whiskerLeft_cylinderFamily (Y := onLevels shiftLevels ⋙ model C) LF.collapsing e i he]
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (Category.assoc _ _ _)).symm
    exact (congrArg (lift (SSet.const q) · ≫ _) (Category.id_comp _).symm).trans
      (lift_whiskerLeft_assoc _ _ _ _).symm
  rw [← hend (CircleValue.cylinderStart joinCurves) 0 LF.values (fun _ ↦ rfl)
      ((congrArg uncurryFamily LF.collapsing_start).trans (uncurryFamily_familyHom _)),
    ← hend (CircleValue.cylinderStop joinCurves) 1 LF.joinCells (fun _ ↦ rfl)
      (congrArg uncurryFamily LF.collapsing_stop)]
  exact π₀_mk_app_ι₀_eq_ι₁ (familyAt V r q) s

end FusionFieldTheory.LiftFamily

namespace FusionFieldTheory

variable {k : Type} [Field k] [CharZero k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {P : TCPresentation k A} {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)} {hD₃ : IsSymmetricMonoidalComplete D}
  {ι : D ⟶ A}
  {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
    (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  {π : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
  {G : Type} [Group G] [Finite G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {E : FinTensorCat.{0, 0, 1} k}
  {T : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E}
  {pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
  {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
  {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
  {f₁ : a ⟶ b} {f₂ : b ⟶ a}
  {h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1}
  {h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2}
  {c : FinBimodCat k (FinTensorCat.vect k) E}

/-- **The second boundary.** A 1-morphism over the cells of curves at a downward point is read,
between invertible 1-morphisms, as the second boundary of the cap. -/
theorem SelectedPointData.exists_iso_cap_v
    (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T pp L h₁ h₂ c)
    {n : DimensionOne.Lists.Name} {d : (openBord.obj (DimensionOne.Index.mk 1 0)) _⦋0⦌}
    (hd : (toListBord.app _).app (op ⦋0⦌) d = familyVertex (singlePoint false n))
    {x y : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel} {f : x ⟶ y}
    (hf : SSet.π₀.mk (mapPoint (pinnedι (labelCells (model (D ⋙ truncation 2 1)) 1)) f.edge) =
      SSet.π₀.mk ((familyAt S.lifting.joinCells 1
        (pointAt ((openCurves.app _).app (op ⦋0⦌) d))).app (op ⦋0⦌) S.lifting.base)) :
    ∃ (U : S.cap.x (FinTensorCat.vect k) ⟶ (partLabels hN hC ι).obj x)
      (V : (partLabels hN hC ι).obj y ⟶ S.cap.x (VecG.finTensorCat k ω).mop),
      IsInvertible U ∧ IsInvertible V ∧
        Nonempty (U ≫ (partLabels hN hC ι).map f ≫ V ≅ S.cap.v) := by
  refine S.second_regular hd ?_
  rw [CircleValue.familyAt_comp_whiskerLeft]
  refine Eq.trans (congrArg SSet.π₀.mk ?_) (HigherCat.Bridge.π₀_mk_app_eq
    ((Canon.InjectiveReplacement.map (Functor.uncurry.map (Functor.whiskerRight ι
      (truncation 2 1)))).app (Local.Index.mk 1 (cellIndex 1 0)))
    (hf.trans (S.lifting.π₀_mk_familyAt_joinCells _ _ _).symm))
  exact congrArg (fun t ↦ ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f.edge)
    (pinnedMap_comp_pinnedι (HigherCat.Bridge.cellsMap 1
      ((Extension.modelMap (Functor.whiskerRight ι (truncation 2 1))).app oneLabel)))

end FusionFieldTheory
