/-
Lifts with constant pins of a collapsed boundary and of the values at the middle of the circle.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.CircleEdgeLoops
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.MiddleEdge
import Canon.FusionFieldTheory.Proofs.Extension.RowRestrict

/-!
# The middle lift

The homotopy from a family to its collapsed family stands still at both ends, so a boundary of
the collapsed family with constant pins at the middle of the cut circle of the selected boundary
lifts, with the same pins, to a map of the parameters which is homotopic to a lift with constant
pins of the values of the family at the middle corner of the circle.

## Main results

* `FusionFieldTheory.Extension.familyAt_app_vertex`: values at a vertex of the parameters.
* `FusionFieldTheory.Extension.exists_middleLift`: **the lift of the middle.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open HigherCat hiding cellIndex pinned pinnedMap
open HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionOne (constPower)
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.CircleValue (shiftedValue familyAt cylinderStart cylinderStop cylinderProj
  headRestrict tailRestrict pointFrom joinCurves collapsedCurves)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels joinIndex)

noncomputable section

namespace FusionFieldTheory.Extension

/-- The values at a point of a family at a vertex of its parameters are those at the point of
the shifted cells there. -/
theorem familyAt_app_vertex {X N : Local.Diagram 2} {L : SSet.{0}}
    (H : X ⋙ tensorRight L ⟶ onLevels shiftLevels ⋙ N) {V : X ⟶ onLevels shiftLevels ⋙ N}
    (l : L _⦋0⦌) (e : ∀ d, lift (𝟙 _) (SSet.const l) ≫ H.app d = V.app d) (r : ℕ)
    (q : (X.obj (Local.Index.mk r (cellIndex 0 0))) _⦋0⦌) :
    (familyAt H r q).app (op ⦋0⦌) l = (shiftedValue V r 0 0).app (op ⦋0⦌) q := by
  let d := Local.Index.mk r (cellIndex 0 0)
  have hp : lift (SSet.const q) (SSet.const l) ≫ H.app d = (SSet.const q : Δ[0] ⟶ _) ≫ V.app d := by
    rw [← e d, ← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
  have h := congrArg (fun t ↦ SSet.yonedaEquiv (t ≫ N.map (CircleValue.shiftedCell r 0 0))) hp
  have key : ∀ {Z : SSet.{0}} (f : L ⟶ Z),
      f.app (op ⦋0⦌) l = SSet.yonedaEquiv ((SSet.const l : Δ[0] ⟶ _) ≫ f) := fun f ↦ by
    rw [SSet.const_comp, SSet.yonedaEquiv_const]
  rw [key, ← SSet.yonedaEquiv_const ((shiftedValue V r 0 0).app (op ⦋0⦌) q), ← SSet.const_comp]
  refine Eq.trans ?_ (h.trans (congrArg SSet.yonedaEquiv (Category.assoc _ _ _)))
  refine congrArg SSet.yonedaEquiv ?_
  change (SSet.const l : Δ[0] ⟶ L) ≫ lift (SSet.const q) (𝟙 L) ≫ H.app d ≫
    N.map (CircleValue.shiftedCell r 0 0) = _
  rw [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
  exact (Category.assoc _ _ _).symm

/-- Maps with one vertex in the space of maps are equal. -/
theorem eq_of_ihomVertex_eq {A B : SSet.{0}} {f g : A ⟶ B}
    (h : Canon.ihomVertex f = Canon.ihomVertex g) : f = g := by
  have h' := congrArg (fun t ↦ lift (𝟙 A) (SSet.stdSimplex.isTerminalObj₀.from A) ≫
    uncurry (SSet.yonedaEquiv.symm t)) h
  simpa [Canon.ihomVertex] using h'

variable {S : SSet.{0}} {M : Local.Diagram 2}
  (W : joinCurves ⋙ tensorRight S ⟶ onLevels shiftLevels ⋙ M)
  {z : (Functor.const _).obj (𝟙_ SSet.{0}) ⟶ onLevels colLevels ⋙ M}
  (hh : W ≫ headRestrict M = pointFrom _ ≫ z) {φ : joinCurves ⟶ M}
  (ht : W ≫ tailRestrict M = Canon.mapSpace.proj joinCurves S ≫ φ)
  {W₀ : joinIndex ⋙ collapsedCurves ⟶ onLevels shiftLevels ⋙ (M ⋙ ihom S)}
  {H : joinCurves ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ onLevels shiftLevels ⋙ (M ⋙ ihom S)}
  (h₀ : cylinderStart joinCurves ≫ H =
    familyHom (X := joinCurves) (Y := onLevels shiftLevels ⋙ M) W (𝟙 S))
  (h₁ : cylinderStop joinCurves ≫ H = Functor.whiskerLeft joinIndex CircleValue.collapse ≫ W₀)
  {zS : (Functor.const _).obj (𝟙_ SSet.{0}) ⟶ onLevels colLevels ⋙ (M ⋙ ihom S)}
  (hHh : H ≫ headRestrict (M ⋙ ihom S) = pointFrom _ ≫ zS)
  (hHt : H ≫ tailRestrict (M ⋙ ihom S) = cylinderProj joinCurves ≫
    familyHom (X := joinCurves) (Y := onLevels shiftLevels ⋙ M) W (𝟙 S) ≫
      tailRestrict (M ⋙ ihom S))

include hh ht h₀ h₁ hHh hHt in
/-- **The lift of the middle.** The boundary at the middle of the cut circle of the selected
boundary, with constant pins, has the value of a map of parameters with these pins, homotopic to a
lift with constant pins of the values of the family at the middle corner of the circle. -/
theorem exists_middleLift [SSet.KanComplex ((labelCells M 1 _⦋0⦌) _⦋0⦌)]
    (x : S _⦋0⦌) (s : Slices.directionSimplices _⦋0⦌)
    {q : Fin 2 → levelPoint (pinned (labelCells M 1)) 0}
    {E : levelPoint (pinned (labelCells (M ⋙ ihom S) 1)) 1}
    (hE : IsBoundary W₀ (targetPin (constPower M S) (m := 1) (q 0))
      (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
        (cutsAt (SimplexCategory.δ (2 : Fin 3)) (TwoDim.topCurve CircleValue.collapse s)))
      (targetPin (constPower M S) (m := 1) (q 1)) E) :
    ∃ (T T' : S ⟶ (pinned (labelCells M 1) _⦋1⦌) _⦋0⦌)
      (y : Fin 2 → levelPoint (pinned (labelCells M 1)) 0),
      mapPoint (pinnedι _) E = Canon.ihomVertex
          (T ≫ ((pinnedι (labelCells M 1)).app (op ⦋1⦌)).app (op ⦋0⦌)) ∧
        (∀ v : Fin 2,
          T ≫ vertexApp (pinned (labelCells M 1)) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (q v)) ∧
        T' ≫ ((pinnedι (labelCells M 1)).app (op ⦋1⦌)).app (op ⦋0⦌) =
          familyAt W 1 (CircleValue.pointAt ((CircleValue.curves.map (CircleValue.corner 1)).app
            (op ⦋0⦌) (((forgetColour Slices.Directions).app _).app (op ⦋0⦌)
              (Slices.circleVertex Slices.capColour)))) ∧
        (∀ v : Fin 2,
          T' ≫ vertexApp (pinned (labelCells M 1)) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (y v)) ∧
        Canon.IsHomotopic T T' := by
  let K := cutsAt (SimplexCategory.σ (0 : Fin 1)) (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
    (cutsAt (SimplexCategory.δ (2 : Fin 3)) (TwoDim.topCurve (𝟙 CircleValue.curves) s)))
  have hp : cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
      (cutsAt (SimplexCategory.δ (2 : Fin 3)) (TwoDim.topCurve CircleValue.collapse s)) =
      imageCurve CircleValue.collapse (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
        (cutsAt (SimplexCategory.δ (2 : Fin 3)) (TwoDim.topCurve (𝟙 CircleValue.curves) s))) := by
    rw [← cutsAt_imageCurve, ← cutsAt_imageCurve]
    rfl
  -- the path of values and the values at its ends
  let γ : Δ[1] ⟶ (ihom S).obj ((labelCells M 1 _⦋1⦌) _⦋0⦌) := familyAt H 1 K
  let G : S ⊗ Δ[1] ⟶ (labelCells M 1 _⦋1⦌) _⦋0⦌ := uncurry γ
  have hG : ∀ i : Fin 2, γ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) = Canon.ihomVertex
      (lift (𝟙 S) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ G) := fun i ↦ by
    rw [← curry_app_vertex, curry_uncurry]
  have hγ₀ : γ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) =
      Canon.ihomVertex (familyAt W 1 K) := by
    refine (familyAt_app_vertex H _ (fun d ↦ ?_) 1 K).trans (shiftedValue_familyHom W 1 K)
    exact congrArg (fun t : joinCurves ⟶ _ ↦ t.app d) h₀
  have hγ₁ : γ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = mapPoint (pinnedι _) E := by
    refine (familyAt_app_vertex H _ (fun d ↦ congrArg (fun t : joinCurves ⟶ _ ↦ t.app d) h₁)
      1 K).trans ?_
    rw [hp] at hE
    exact ((isBoundary_whiskerLeft_iff CircleValue.collapse W₀).2 hE).image.symm
  -- the ends stand still
  have hHt' : H ≫ tailRestrict (M ⋙ ihom S) = Canon.mapSpace.proj joinCurves Δ[1] ≫
      familyHom (X := joinCurves) (Y := onLevels shiftLevels ⋙ M) W (𝟙 S) ≫
        tailRestrict (M ⋙ ihom S) := hHt
  obtain ⟨c, hc⟩ := CircleValue.exists_ends_familyAt H hHh hHt' 1 K
  obtain ⟨d, hd⟩ := CircleValue.exists_ends_familyAt W hh ht 1 K
  have hE' := ((isBoundary_whiskerLeft_iff CircleValue.collapse W₀).2 (hp ▸ hE))
  have hcd : ∀ v : Fin 2, c v = Canon.ihomVertex (SSet.const (d v)) := fun v ↦ by
    have := congrArg (fun t ↦ t.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (hc v)
    refine ((this.trans (HigherCat.const_app_vertex _ _)).symm.trans
      (congrArg (fun t ↦ ((ihom S).map (vertexApp (labelCells M 1) (op ⦋1⦌) (op ⦋0⦌) v)).app
        (op ⦋0⦌) t) hγ₀)).trans ?_
    exact (CobordismLow.DimensionOne.ihom_map_ihomVertex _ _).trans
      (congrArg Canon.ihomVertex (hd v))
  have hq : ∀ v : Fin 2, d v = mapPoint (pinnedι (labelCells M 1)) (q v) := fun v ↦ by
    have e₁ : c v = Canon.ihomVertex (SSet.const (mapPoint (pinnedι (labelCells M 1)) (q v))) := by
      have := congrArg (fun t ↦ t.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (hc v)
      refine ((this.trans (HigherCat.const_app_vertex _ _)).symm.trans
        (congrArg (fun t ↦ ((ihom S).map (vertexApp (labelCells M 1) (op ⦋1⦌) (op ⦋0⦌) v)).app
          (op ⦋0⦌) t) hγ₁)).trans ?_
      refine (levelMap_mapPoint _ _ _).trans ((congrArg (mapPoint (pinnedι _))
        ((hE'.column v).trans (degenerateColumn_zero _))).trans ?_)
      have hpin : ∀ p : levelPoint (pinned (labelCells M 1)) 0,
          mapPoint (pinnedι _) (targetPin (constPower M S) (m := 1) p) =
            Canon.ihomVertex (SSet.const (mapPoint (pinnedι (labelCells M 1)) p)) := fun p ↦
        (imageAt_targetPin (constPower M S) p).trans
          (CobordismLow.DimensionOne.constantFamilyMaps_app_vertex _)
      exact (congrArg (mapPoint (pinnedι _)) (by fin_cases v <;> rfl)).trans (hpin (q v))
    have := eq_of_ihomVertex_eq ((hcd v).symm.trans e₁)
    exact (HigherCat.const_app_vertex (d v) x).symm.trans
      ((congrArg (fun t ↦ t.app (op ⦋0⦌) x) this).trans (HigherCat.const_app_vertex _ x))
  -- one lift of the whole path
  obtain ⟨T₀, hT₀, hTv⟩ := exists_pinned_lift (Y := labelCells M 1) (a := op ⦋1⦌) (b := op ⦋0⦌) G
    (fun v : Fin 2 ↦ (SSet.const (q v) : S ⊗ Δ[1] ⟶ _)) fun v ↦ by
      rw [SSet.const_comp]
      refine Eq.symm ((uncurry_natural_right _ _).symm.trans ((congrArg uncurry (hc v)).trans ?_))
      rw [hcd v]
      exact (uncurry_const_vertex (L := (Δ[1] : SSet.{0})) _).trans
        ((SSet.comp_const _ _).trans (congrArg SSet.const (hq v)))
  obtain ⟨T', y, hT', hy, -, hTT'⟩ := CircleValue.exists_isHomotopic_pinned_familyAt W hh ht 1 x
    (π₀_mk_middleCut s) (Φ := SSet.ι₀ ≫ T₀) (y := q) (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hT₀).trans ?_)
      exact eq_of_ihomVertex_eq ((hG 0).symm.trans hγ₀))
    fun v ↦ (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hTv v)).trans (SSet.comp_const _ _))
  refine ⟨SSet.ι₁ ≫ T₀, T', y, ?_, fun v ↦ ?_, hT', hy,
    (Canon.IsHomotopic.of_homotopy T₀ rfl rfl).symm.trans hTT'⟩
  · rw [Category.assoc, hT₀]
    exact hγ₁.symm.trans (hG 1)
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hTv v)).trans (SSet.comp_const _ _))

end FusionFieldTheory.Extension
