import Canon.Bridge.Proofs.Export.Higher.InvertiblePathStart
import Canon.Bridge.Proofs.Export.Higher.QuasicategoryEdges
import Canon.Export.Higher.RlpPathStart.Statements

/-!
# Proof that start points of invertible paths form a trivial fibration
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace Export

/-- The edge named by a vertex of the simplicial set of paths is the edge it traces. -/
theorem edgeOfArrowVertex_eq_pathEdge {Y : SSet.{u}}
    (v : ((ihom (Δ[1] : SSet.{u})).obj Y) _⦋0⦌) : SSet.edgeOfArrowVertex v = pathEdge v := by
  rw [SSet.edgeOfArrowVertex, uncurry_eq, ← Category.assoc, lift_whiskerLeft,
    SSet.yonedaEquiv_comp, pathEdge, SSet.cylinderEdge]
  refine congrArg (((ihom.ev _).app Y).app _) (Prod.ext rfl ?_)
  show (SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm v).app _ _ = _
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
  exact congrArg (fun k : ⦋1⦌ ⟶ ⦋0⦌ ↦ ((ihom (Δ[1] : SSet.{u})).obj Y).map k.op v)
    (Subsingleton.elim _ _)

/-- Membership in the invertible paths, by the edges traced at vertices. -/
theorem mem_invertiblePaths_iff {Y : SSet.{u}} (m : SimplexCategoryᵒᵖ)
    (s : ((ihom (Δ[1] : SSet.{u})).obj Y).obj m) :
    s ∈ (invertiblePaths Y).obj m ↔ ∀ v : ⦋0⦌ ⟶ m.unop,
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (pathEdge
        (((ihom (Δ[1] : SSet.{u})).obj Y).map v.op s))) := by
  refine forall_congr' fun v ↦ ?_
  rw [← edgeOfArrowVertex_eq_pathEdge]
  exact Iff.rfl

/-- The start point projection of the mapping path object of a map into a quasicategory is a
trivial fibration.

Route: `SSet.rlp_pathStart`, proved in `Export.rlp_of_isPullback_invertiblePaths` over
the simplicial set of paths from the lemmas (`SSet.exists_cylinder_extension`,
`SSet.hasEquivalenceHornFillers`); boundary inclusions by Mathlib's `SSet.rlp_monomorphisms`. -/
theorem rlp_pathStart_proved {X Y : SSet.{u}} [SSet.Quasicategory Y] (f : X ⟶ Y) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (mappingPathSpace.start f) ∧
      SSet.modelCategoryQuillen.I.{u}.rlp (mappingPathSpace.start f) := by
  have h : (MorphismProperty.monomorphisms SSet.{u}).rlp (mappingPathSpace.start f) :=
    rlp_of_isPullback_invertiblePaths (T := Y) mem_invertiblePaths_iff
      (IsPullback.of_hasPullback f ((invertiblePaths Y).ι ≫ SSet.evalArrow Y 0))
  exact ⟨h, SSet.rlp_monomorphisms.{u} ▸ h⟩

end Export
