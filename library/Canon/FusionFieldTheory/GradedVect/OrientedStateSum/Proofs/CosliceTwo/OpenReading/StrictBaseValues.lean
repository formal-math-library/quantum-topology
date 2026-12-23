/-
Base values which are strict at the point of closed surfaces.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.BaseValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedPoint
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.StartValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.StrictPoint

/-!
# Base values strict at a surface over a unit

The point under a surface over a unit is a unit among the edges of the levels, so base values are
constant there up to homotopy.  They move within their class to values which are the base at that
point, and all that was known of base values depends on the class only.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_endsEdges_point`: **the point is a unit of the levels.**
* `FusionFieldTheory.CosliceTwo.exists_strictValuesAt`: **values strict at the point.**
* `FusionFieldTheory.CosliceTwo.exists_strictBaseValues`: **base values strict at the point.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace HigherCat.Bridge
open CartesianMonoidalCategory (toUnit toUnit_unique fst)
open FusionFieldTheory.Codiagonal (pairIndex IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- A map from the point is the point under its mark. -/
theorem eq_pointMapOf_markOfMap {E : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (x : 𝟙_ _ ⟶ E) :
    x = pointMapOf E ((E.map zeroToPair.op).app (op ⦋0⦌) (markOfMap x)) :=
  (eq_pointMapOf x).trans (congrArg (pointMapOf E)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (x.naturality zeroToPair.op) (op ⦋0⦌))
      PUnit.unit))

/-- Values in the class of values which move at the start move at the start. -/
theorem MovesAtStart.congr {Z : Canon.GammaSpace.{0} 3} {m : ℕ}
    {o : ((stepCells Z m ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌}
    {F : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (hC : Canon.IsInjectivelyFibrant (stepCells Z m ⦋1⦌))
    {V V' : SquareValues F (closedSteps (Z := Z) m o)} (hV : MovesAtStart V)
    (h : SameClass V.value V'.value) : MovesAtStart V' := by
  intro q q' u _ a
  obtain ⟨w, hw⟩ := hV u a
  refine ⟨w, Eq.trans ?_ hw⟩
  exact π₀_mk_app_eq_of_sameClass hC
    (Canon.mapSpace.π₀_mk_ofHom_comp_right h.symm
      (hoPullbackFunctor.fst (stepEnds Z m) (pointMapOf _ (endsPoint m o)))) _

/-- The two composites of a commutative square at a vertex. -/
theorem apply_eq_of_comp_eq {S A B C : SSet.{0}} {r : S ⟶ A} {e : A ⟶ C} {l : S ⟶ B} {d : B ⟶ C}
    (h : r ≫ e = l ≫ d) (p : S _⦋0⦌) :
    e.app (op ⦋0⦌) (r.app (op ⦋0⦌) p) = d.app (op ⦋0⦌) (l.app (op ⦋0⦌) p) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) p

/-- A line which is a unit is a unit among the edges of a family. -/
theorem exists_pointRestrict_unit {T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}
    {l : ((relHom (familyObjUnit T)).obj (op (lineLevel ⦋0⦌))) _⦋0⦌}
    {w : ((((familyObj T).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌}
    (h : l = ((relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) w) :
    ∃ u, (pointRestrict T).app (op ⦋0⦌) l =
      ((familyUnit (modelFamily T)).app (op (pairIndex ⦋0⦌ ⦋0⦌))).app (op ⦋0⦌) u :=
  ⟨((restrictPoint 0).app (T.obj (op ⦋1⦌))).app (op ⦋0⦌) w,
    (congrArg ((pointRestrict T).app (op ⦋0⦌)) h).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app relUnit_pointRestrict (op ⦋0⦌)) w)⟩

variable {Z : Canon.GammaSpace.{0} 3} {z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {p : ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋0⦌)) _⦋0⦌}
  {w : ((((familyObj (levels Z)).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌}
  (hpw : (lineOfSurface z₀ ⦋0⦌).app (op ⦋0⦌) p =
    ((relUnit (familyObjUnit (levels Z))).app (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) w)

include hpw in
/-- **The point of closed surfaces over a unit is a unit among the edges of the levels.** -/
theorem exists_endsEdges_point :
    ∃ (x : 𝟙_ _ ⟶ endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀))) (z : 𝟙_ _ ⟶ _),
      markOfMap x = (surfaceData p).point (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _) ∧
        x ≫ endsEdges z₀ = z ≫ familyUnit (modelFamily (levels Z)) := by
  obtain ⟨u, hu⟩ := exists_pointRestrict_unit hpw
  refine exists_pair_points (endsEdges z₀) _ (u := u) ?_
  exact (apply_eq_of_comp_eq (r := surfaceRestrict Z 1 (totalUnitPoint z₀) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
    (isBelow_self _)) (l := lineOfSurface z₀ ⦋0⦌)
    (surfaceRestrict_endsEdges z₀ (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _)) p).trans hu

variable (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

/-- The point under the vertex of a surface. -/
abbrev surfacePointOf {m : ℕ} {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
    (q : ((surfaces Z m z).obj (op ⦋0⦌)) _⦋0⦌) : 𝟙_ _ ⟶ endsDomain Z m (totalPoint Z m z) :=
  pointMapOf _ (((endsDomain Z m (totalPoint Z m z)).map zeroToPair.op).app (op ⦋0⦌)
    ((surfaceData q).point (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _)))

include hpw hZ' in
/-- **Values strict at the point.** Values whose unit values are the closed point move within
their class to values with the same base and head which are the base at the point of a surface
over a unit, and still move at the start if they did; paths join the two, constant at the last
chain. -/
theorem exists_strictValuesAt {y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌}
    (V : SquareValues (endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀)))
      (closedSteps (Z := Z) 1 (unitStep y 1)))
    (hbase : V.base = ((closedStepsPoint 1 (unitStep y 1)).app (op (zeroIndex 2))).app (op ⦋0⦌)
      PUnit.unit)
    (hunit : ∀ {W : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
      (x : W ⟶ endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀)))
      (z : W ⟶ ((modelFamily (levels Z)).obj (op ⦋1⦌)).obj ((0 : ℕ) : SegalGamma)),
      x ≫ endsEdges z₀ = z ≫ familyUnit (modelFamily (levels Z)) →
      SameClass (chainsInto ◁ x ≫ V.value) (toUnit _ ≫ closedStepsPoint 1 (unitStep y 1))) :
    ∃ V' : SquareValues (endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀)))
        (closedSteps (Z := Z) 1 (unitStep y 1)),
      V'.base = V.base ∧ V'.head = V.head ∧ SameClass V.value V'.value ∧
        (MovesAtStart V → MovesAtStart V') ∧
        chainsInto ◁ surfacePointOf p ≫ V'.value = toUnit _ ≫ pointMapOf _ V'.base ∧
      ∃ G : chainsTimes (endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀))) ⟶
          Canon.pathDiagram (closedSteps (Z := Z) 1 (unitStep y 1)),
        G ≫ Canon.pathDiagram.eval _ 0 = V.value ∧ G ≫ Canon.pathDiagram.eval _ 1 = V'.value ∧
          atChain 1 _ ≫ G = toUnit _ ≫ pointMapOf _ V.base ≫ constPaths _ := by
  obtain ⟨x, z, hxp, hxz⟩ := exists_endsEdges_point hpw
  have hb : pointMapOf _ V.base = closedStepsPoint 1 (unitStep y 1) := by
    rw [hbase]
    exact (eq_pointMapOf _).symm
  obtain ⟨V', hb', hh', hx', hsame, hG⟩ :=
    V.exists_strictPoint (isInjectivelyFibrant_closedSteps 1 _ hZ') x (by
      rw [hb]
      exact hunit x z hxz)
  have hp : surfacePointOf p = x := by
    rw [surfacePointOf, ← hxp]
    exact (eq_pointMapOf_markOfMap x).symm
  refine ⟨V', hb', hh', hsame,
    fun hm ↦ hm.congr (isInjectivelyFibrant_stepCells 1 hZ' ⦋1⦌) hsame, ?_, hG⟩
  rw [hp, hb']
  exact hx'

include hpw hZ hZ' in
/-- **Base values strict at the point.** The values of `exists_baseValues` at a unit step, moved
within their class to be the base at the point of a surface over a unit. -/
theorem exists_strictBaseValues (E : UnitExtensions Z)
    (y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌) :
    ∃ (V : SquareValues (endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀)))
        (closedSteps (Z := Z) 1 (unitStep y 1))),
      MovesAtStart V ∧
      (∀ a : SimplexCategoryᵒᵖ, (firstLine.op ⋙ closedSteps 1 (unitStep y 1)).map
            (SimplexCategory.const (shiftUp.obj a.unop) ⦋0⦌ 0).op ▷ Δ[1] ≫ V.head.app a =
          fst _ _ ≫ (firstLine.op ⋙ closedSteps 1 (unitStep y 1)).map
            (SimplexCategory.const a.unop ⦋0⦌ 0).op) ∧
      V.base = ((closedStepsPoint 1 (unitStep y 1)).app (op (zeroIndex 2))).app (op ⦋0⦌)
        PUnit.unit ∧
      (∀ g : familyEdges (modelFamily (baseFamily (firstTwo.obj Z))) ⟶ hubCells Z 1,
        SameClass
          (baseClosedUnit Z ≫ familyEdgesMap (modelFamilyUnit (baseFamily (firstTwo.obj Z))) ≫ g)
          (baseClosedHub Z) →
        SameClass ((atChain 0 _ ≫ V.value) ≫
            closedHubMap (m := 1) (y := y) (p := endsPoint 1 (unitStep y 1)) rfl)
          (endsBase z₀ ≫ g)) ∧
      (∀ {W : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
        (x : W ⟶ endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀)))
        (z : W ⟶ ((modelFamily (levels Z)).obj (op ⦋1⦌)).obj ((0 : ℕ) : SegalGamma)),
        x ≫ endsEdges z₀ = z ≫ familyUnit (modelFamily (levels Z)) →
        SameClass (chainsInto ◁ x ≫ V.value)
          (toUnit _ ≫ closedStepsPoint 1 (unitStep y 1))) ∧
      (∀ Ψ : chainsTimes (levelsModel Z 1 ⦋1⦌) ⟶ stepCells Z 1 ⦋1⦌,
        SameClass (E.levelsSquareAt 1 ≫ hoPullbackFunctor.fst (stepEnds Z 1) (unitPair Z 1))
          (chainsInto ◁ Codiagonal.toLevels ((levels Z).obj (op ⦋1⦌)) 1 ≫ Ψ) →
        SameClass (V.value ≫ hoPullbackFunctor.fst (stepEnds Z 1)
            (pointMapOf _ (endsPoint 1 (unitStep y 1))))
          (chainsInto ◁ endsArrow Z 1 (totalPoint Z 1 (totalUnitPoint z₀)) ≫ Ψ)) ∧
      chainsInto ◁ surfacePointOf p ≫ V.value = toUnit _ ≫ pointMapOf _ V.base := by
  obtain ⟨V, hm, hhead, hbase, hhub, hunit, hcell⟩ := exists_baseValues hZ hZ' E z₀ y
  obtain ⟨V', hb', hh', hsame, hmove, hpt, -⟩ := exists_strictValuesAt hpw hZ' V hbase hunit
  refine ⟨V', hmove hm, fun a ↦ ?_,
    hb'.trans hbase, fun g hg ↦ ?_, fun {W} x' z' h ↦ ?_, fun Ψ hΨ ↦ ?_, hpt⟩
  · rw [hh']
    exact hhead a
  · exact (Canon.mapSpace.π₀_mk_ofHom_comp_right
      (Canon.mapSpace.π₀_mk_ofHom_comp_left (atChain 0 _) hsame.symm) _).trans (hhub g hg)
  · exact (Canon.mapSpace.π₀_mk_ofHom_comp_left _ hsame.symm).trans (hunit x' z' h)
  · exact (Canon.mapSpace.π₀_mk_ofHom_comp_right hsame.symm _).trans (hcell Ψ hΨ)

end FusionFieldTheory.CosliceTwo
