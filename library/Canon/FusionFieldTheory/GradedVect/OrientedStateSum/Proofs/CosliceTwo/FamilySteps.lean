/-
Closed cells of dimension two of a family, cut into a horizontal and a vertical step.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.ClosedEdges
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.CartesianReduction

/-!
# Closed cells of a family as two steps

A closed cell of dimension two of the total spaces of a family is a horizontal step of closed
edges starting at a unit, followed by a vertical step ending at a unit.

## Main definitions

* `FusionFieldTheory.CosliceTwo.familyEdges`, `familyUnit`: the closed edges of a family.
* `FusionFieldTheory.CosliceTwo.familyStart`, `familySteps`: the two steps.
* `FusionFieldTheory.CosliceTwo.familyStepsMap`: their naturality.
-/

open CategoryTheory Simplicial Opposite HigherCat
open FusionFieldTheory.Codiagonal (pairIndex pairHom)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- A vertex of a step of the grid in the first direction. -/
abbrev rowStep (j : Fin 2) : op (pairIndex ⦋1⦌ ⦋0⦌) ⟶ op (pairIndex ⦋0⦌ ⦋0⦌) :=
  (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (𝟙 ⦋0⦌)).op

variable {T T' T'' : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}

/-- An end of the edges of a family, at one label. -/
abbrev familyEnd (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)) (m : ℕ)
    (j : Fin 2) :
    (T.obj (op ⦋1⦌)).obj (m : SegalGamma) ⟶ (T.obj (op ⦋0⦌)).obj (m : SegalGamma) :=
  (T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (m : SegalGamma)

/-- The unit label in a family. -/
abbrev familyLabel (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
    (a : SimplexCategory) :
    (T.obj (op a)).obj ((0 : ℕ) : SegalGamma) ⟶ (T.obj (op a)).obj ((1 : ℕ) : SegalGamma) :=
  (T.obj (op a)).map (SegalGamma.unitHom (1 : ℕ))

/-- **The edges of a family with both ends at the unit.** -/
abbrev familyEdges (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)) :
    NUpleSimplicialSpace.{0} 2 :=
  closedPoints (familyEnd T 1 0) (familyEnd T 1 1) (familyLabel T ⦋0⦌)

/-- The edges at the unit label as closed edges. -/
abbrev familyUnit (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)) :
    (T.obj (op ⦋1⦌)).obj ((0 : ℕ) : SegalGamma) ⟶ familyEdges T :=
  closedPointsLift (familyLabel T ⦋1⦌) (familyEnd T 0 0) (familyEnd T 0 1)
    ((T.map _).naturality _) ((T.map _).naturality _)

/-- A map of families on the closed edges. -/
abbrev familyEdgesMap (φ : T ⟶ T') : familyEdges T ⟶ familyEdges T' :=
  closedPointsMap ((φ.app (op ⦋1⦌)).app _) ((φ.app (op ⦋0⦌)).app _) ((φ.app (op ⦋0⦌)).app _)
    (NatTrans.congr_app (φ.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) _)
    (NatTrans.congr_app (φ.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) _)
    ((φ.app (op ⦋0⦌)).naturality _)

/-- Maps of families carry units to units. -/
theorem familyUnit_map (φ : T ⟶ T') :
    familyUnit T ≫ familyEdgesMap φ = (φ.app (op ⦋1⦌)).app _ ≫ familyUnit T' :=
  closedPointsLift_map (s := familyLabel T ⦋1⦌) (v₀ := familyEnd T 0 0) (v₁ := familyEnd T 0 1)
    (s' := familyLabel T' ⦋1⦌) (v₀' := familyEnd T' 0 0) (v₁' := familyEnd T' 0 1)
    (k₀ := (T.map _).naturality _) (k₁ := (T.map _).naturality _)
    (k₀' := (T'.map _).naturality _) (k₁' := (T'.map _).naturality _) _ _ _ _ _ _ _
    ((φ.app (op ⦋1⦌)).naturality _)
    (NatTrans.congr_app (φ.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) _)
    (NatTrans.congr_app (φ.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) _)

/-- **A horizontal step of closed edges starting at a unit.** -/
abbrev familyStart (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)) :
    SSet.{0} :=
  hoPullback ((familyEdges T).map (rowStep 0)) ((familyUnit T).app (op (pairIndex ⦋0⦌ ⦋0⦌)))

/-- The end of a horizontal step. -/
abbrev familyStartEdge (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)) :
    familyStart T ⟶ (familyEdges T).obj (op (pairIndex ⦋0⦌ ⦋0⦌)) :=
  hoPullback.fst _ _ ≫ (familyEdges T).map (rowStep 1)

/-- A vertical step of closed edges ending at a unit. -/
abbrev familyFinish (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)) :
    SSet.{0} :=
  hoPullback ((familyEdges T).map (gridStep ⦋0⦌ 1)) ((familyUnit T).app (op (pairIndex ⦋0⦌ ⦋0⦌)))

/-- The start of a vertical step. -/
abbrev familyFinishEdge (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)) :
    familyFinish T ⟶ (familyEdges T).obj (op (pairIndex ⦋0⦌ ⦋0⦌)) :=
  hoPullback.fst _ _ ≫ (familyEdges T).map (gridStep ⦋0⦌ 0)

/-- **A horizontal step followed by a vertical step.** -/
abbrev familySteps (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)) :
    SSet.{0} :=
  hoPullback (familyFinishEdge T) (familyStartEdge T)

/-- Maps of closed edges commute with the steps. -/
theorem familyEdgesMap_step (φ : T ⟶ T') {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} (u : q ⟶ q') :
    (familyEdges T).map u ≫ (familyEdgesMap φ).app q' =
      (familyEdgesMap φ).app q ≫ (familyEdges T').map u :=
  (familyEdgesMap φ).naturality u

/-- A map of families on the horizontal steps. -/
abbrev familyStartMap (φ : T ⟶ T') : familyStart T ⟶ familyStart T' :=
  hoPullback.map ((familyEdgesMap φ).app _) (((φ.app (op ⦋1⦌)).app _).app _)
    ((familyEdgesMap φ).app _) (familyEdgesMap_step φ _)
    (NatTrans.congr_app (familyUnit_map φ) _)

/-- A map of families on the vertical steps. -/
abbrev familyFinishMap (φ : T ⟶ T') : familyFinish T ⟶ familyFinish T' :=
  hoPullback.map ((familyEdgesMap φ).app _) (((φ.app (op ⦋1⦌)).app _).app _)
    ((familyEdgesMap φ).app _) (familyEdgesMap_step φ _)
    (NatTrans.congr_app (familyUnit_map φ) _)

/-- The ends of the horizontal steps move along. -/
theorem familyStartMap_edge (φ : T ⟶ T') :
    familyStartEdge T ≫ (familyEdgesMap φ).app _ = familyStartMap φ ≫ familyStartEdge T' :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (familyEdgesMap_step φ _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hoPullback.map_fst _ _ _ _ _).symm).trans
      (Category.assoc _ _ _))))

/-- The starts of the vertical steps move along. -/
theorem familyFinishMap_edge (φ : T ⟶ T') :
    familyFinishEdge T ≫ (familyEdgesMap φ).app _ = familyFinishMap φ ≫ familyFinishEdge T' :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (familyEdgesMap_step φ _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hoPullback.map_fst _ _ _ _ _).symm).trans
      (Category.assoc _ _ _))))

/-- **A map of families on the pairs of steps.** -/
abbrev familyStepsMap (φ : T ⟶ T') : familySteps T ⟶ familySteps T' :=
  hoPullback.map (familyFinishMap φ) (familyStartMap φ) ((familyEdgesMap φ).app _)
    (familyFinishMap_edge φ) (familyStartMap_edge φ)

/-- The replacements of a family, as a family. -/
abbrev modelFamily (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)) :
    SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :=
  T ⋙ modelFunctor ⋙ Functor.curry

/-- A map of families on the replacements. -/
abbrev modelFamilyMap (φ : T ⟶ T') : modelFamily T ⟶ modelFamily T' :=
  Functor.whiskerRight φ (modelFunctor ⋙ Functor.curry)

end FusionFieldTheory.CosliceTwo
