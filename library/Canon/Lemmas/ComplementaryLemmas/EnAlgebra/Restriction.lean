import Canon.Lemmas.ComplementaryLemmas.LittleCubesTower.Inclusions
import Canon.Lemmas.FurtherTheory.RightSelfTensored.InertLifts

/-!
# Restriction of algebras over the little cubes

In every universe the inert edges of the ∞-operad of little cubes are all edges over inert maps.  So
the inclusion of the little `k`-cubes in the little `l`-cubes is a map of ∞-operads, and algebras
over the latter can be restricted along it.

## Main results

* `ComplementaryLemmas.EnAlgebra.isInertEdgeOver_liftProj_iff`: the inert edges.
* `ComplementaryLemmas.EnAlgebra.isOperadMap_incl`: the inclusion is a map of ∞-operads.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat FurtherTheory.InertLifts

noncomputable section

namespace ComplementaryLemmas.EnAlgebra

variable {k : ℕ}

/-- The vertex of `⟨m⟩` lies over `⟨m⟩`. -/
theorem liftProj_vertex (m : ℕ) :
    (LittleCubesOperad.liftProj.{u} k).app _ (LittleCubesTower.vertex k m) = NFin.pt m :=
  (congrArg (fun y => (y ⋙ LittleCubesOperad.liftFinPtd : ComposableArrows FinPtd.{u} _))
    (FoundationalLemmas.LittleCubes.proj_vertex m)).trans (ComposableArrows.ext₀ rfl)

/-- In the ∞-operad of little cubes the inert edges are the edges over inert maps. -/
theorem isInertEdgeOver_liftProj_iff (e : (LittleCubesOperad.lift.{u} k) _⦋1⦌) :
    IsInertEdgeOver (LittleCubesOperad.liftProj k) e ↔
      NFin.IsInertEdge ((LittleCubesOperad.liftProj k).app _ e) := by
  refine ⟨And.left, fun h => ⟨h, (isCocartesianEdge_iff _ _).1 ?_⟩⟩
  have h₁ := ((FurtherNotions.SingleCube.isInertEdgeOver_liftProj_iff (n := k) ⟨e.down⟩).2 h).2
  exact (UniverseLift.isCocartesianEdge_iff (p := LittleCubesOperad.proj k) NFin.liftIso.{u}
    e.down).2 ((UniverseLift.isCocartesianEdge_iff (p := LittleCubesOperad.proj k) NFin.liftIso.{1}
      e.down).1 ((isCocartesianEdge_iff _ _).2 h₁))

/-- The inclusion of the little `k`-cubes in the little `l`-cubes keeps the maps of pointed sets. -/
theorem incl_comp_liftProj {l : ℕ} (h : k ≤ l) :
    LittleCubesTower.incl h ≫ LittleCubesOperad.liftProj.{u} l = LittleCubesOperad.liftProj k := by
  rw [← cancel_mono nfinIso.hom]
  exact LittleCubesTower.incl_comp_proj h

/-- The inclusion of the little `k`-cubes in the little `l`-cubes is a map of ∞-operads. -/
theorem isOperadMap_incl {l : ℕ} (h : k ≤ l) : IsOperadMap (LittleCubesOperad.liftProj.{u} k)
    (LittleCubesOperad.liftProj l) (LittleCubesTower.incl h) := by
  refine ⟨incl_comp_liftProj h, fun e he => (isInertEdgeOver_liftProj_iff _).2 ?_⟩
  rw [← NatTrans.comp_app_apply, incl_comp_liftProj]
  exact he.1

end ComplementaryLemmas.EnAlgebra

end
