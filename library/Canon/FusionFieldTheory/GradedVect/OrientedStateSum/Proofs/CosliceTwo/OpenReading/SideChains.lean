/-
Sides of values moved to sides of rows, as 1-morphisms and cells.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SideTransport
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.PinnedMoves

/-!
# Chains of sides

A pinned side with one vertex is a 1-morphism from that vertex to itself.  Values joined by paths
which are constant at the vertices, and rectangles joined within one vertex, give homotopies of
the sides, so cells between these 1-morphisms, natural along paths of parameters.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.sideLoop`: a side with one vertex as a 1-morphism.
* `FusionFieldTheory.CosliceTwo.incl_pathSide`: the side of paths of values joins their sides.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (pairIndex IsBelow)

noncomputable section

namespace HigherCat.Bridge

/-- The mark of a vertex of a pinned edge is the mark there. -/
theorem markOf_levelMap_pinnedMark {X : SimplicialObject (SimplicialObject SSet.{0})}
    (θ : ⦋0⦌ ⟶ ⦋1⦌) (e : levelPoint (pinned X) 1) :
    markOf (pinnedMark X) (levelMap θ e) =
      ((((marksLeg X).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) e) (θ.toOrderHom 0) :=
  congrFun (congrArg (fun t ↦ ((t.app (op ⦋0⦌)).app (op ⦋0⦌)) e)
    ((marksLeg X).naturality θ.op)) (0 : Fin 1)

end HigherCat.Bridge

namespace FusionFieldTheory.CosliceTwo

variable {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {W : SSet.{0}}
  {H : HigherCat.decalage (firstLine.op ⋙ Y) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    firstLine.op ⋙ Y} (hH : IsHead H) {μ : levelPoint (stepSpace Y) 0}

/-- The marks of a side with one vertex. -/
theorem markOf_levelMap_pinnedSide {R : RectangleMaps Y W ⦋1⦌} (hR : R.HasVertices fun _ ↦ μ)
    (θ : ⦋0⦌ ⟶ ⦋1⦌) (c : W _⦋0⦌) :
    markOf (pinnedMark (stepSpace Y)) (levelMap θ ((pinnedSide hH hR).app (op ⦋0⦌) c)) = μ := by
  refine (markOf_levelMap_pinnedMark θ _).trans ((congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌) c)
    (pinnedSide_marks hH hR)) (θ.toOrderHom 0)).trans ?_)
  rfl

variable {hW : IsMarked (pinnedMark (stepSpace Y))} {a : MarkedBicat hW}

/-- **A side with one vertex as a 1-morphism.** -/
def sideLoop {R : RectangleMaps Y W ⦋1⦌} (hR : R.HasVertices fun _ ↦ μ) (ha : μ = a.mark)
    (c : W _⦋0⦌) : a ⟶ a where
  edge := (pinnedSide hH hR).app (op ⦋0⦌) c
  start_eq := (markOf_levelMap_pinnedSide hH hR _ c).trans ha
  end_eq := (markOf_levelMap_pinnedSide hH hR _ c).trans ha

/-- The sides at the ends of values over an interval. -/
theorem incl_pinnedSide {L : RectangleMaps Y (Δ[1] ⊗ W) ⦋1⦌} (hL : L.HasVertices fun _ ↦ μ)
    {R : RectangleMaps Y W ⦋1⦌} (hR : R.HasVertices fun _ ↦ μ) (e : Fin 2)
    (he : ∀ {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌) (h : IsBelow f g),
      pathSpace.incl W e ≫ L.map f g h = R.map f g h) :
    pathSpace.incl W e ≫ pinnedSide hH hL = pinnedSide hH hR :=
  (comp_pinnedSide hH hL _).trans (pinnedSide_congr hH _ _ he)

/-- **The side of paths of values joins their sides.** -/
theorem incl_pathSide {F : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (T : RectangleMaps F W ⦋1⦌) (q : F ⟶ Canon.pathDiagram Y)
    (hq : (pathValues T q).HasVertices fun _ ↦ μ) (e : Fin 2) {Φ : F ⟶ Y}
    (hΦ : q ≫ Canon.pathDiagram.eval Y e = Φ) (hR : (T.postcomp Φ).HasVertices fun _ ↦ μ) :
    pathSpace.incl W e ≫ pinnedSide hH hq = pinnedSide hH hR :=
  incl_pinnedSide hH hq hR e fun f g h ↦ pathValues_end T q e hΦ f g h

end FusionFieldTheory.CosliceTwo
