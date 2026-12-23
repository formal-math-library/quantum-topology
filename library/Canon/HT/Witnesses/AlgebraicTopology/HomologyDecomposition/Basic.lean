import Canon.AlgebraicTopology.HomologyDecomposition.Basic
import Canon.AlgebraicTopology.HomologyDecomposition.Basic.Sanity

open Topology

namespace HT.Witnesses.AlgebraicTopology.HomologyDecomposition.Basic

/-- Degenerate: Hatcher's tower for `Gₙ = 0`, the ray `[0, ∞)`. -/
noncomputable def rayTowerZeroGroups :
    HomologyDecompositionTower fun _ => AddCommGrpCat.of PUnit.{1} :=
  HomologyDecompositionSanity.rayTower_trivial

/-- Degenerate: the ray `[0, ∞)` as a homology decomposition of the point. -/
noncomputable def pointHomologyDecomposition : HomologyDecomposition PUnit.{1} :=
  HomologyDecompositionSanity.homologyDecomposition_punit

end HT.Witnesses.AlgebraicTopology.HomologyDecomposition.Basic
