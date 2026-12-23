/-
A surgery along a Y-graph which changes the cube.
-/
import Canon.FiniteTypeFoundations.FiniteType.YSurgery
import Canon.Lemmas.FiniteTypeFoundations.CobordismClasses
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.TwistedSurgery
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgeryExists

/-!
# A surgery along a Y-graph which changes the cube

The open box is an interior piece of the cube by inclusion; surgery along the twisted Y-graph in
it gives a Lagrangian cobordism which is not simply connected.

## Main results

* `FiniteTypeFoundations.exists_isYGraphSurgery_not_equivalent_cube`.
-/

open AlgebraicTopology Set Topology TopManifold
open scoped Manifold

noncomputable section

namespace FiniteTypeFoundations

open LocalDegree

/-- The open box is an interior piece of the cube by inclusion. -/
theorem isOrientedPiece_cubeRetraction : IsOrientedPiece boxOrientation cubeCobordism.orientation
    fun w : openBox => cubeRetraction (w : Space) :=
  openBox_oriented_cubeRetraction

/-- **A Y-graph surgery which changes the cube**: some result of surgery on the cube along a
Y-graph is Lagrangian and not equivalent to the cube. -/
theorem exists_isYGraphSurgery_not_equivalent_cube :
    ∃ N : Cobordism 0 0, cubeCobordism.IsYGraphSurgery N ∧ N.IsLagrangian ∧
      ¬ cubeCobordism.Equivalent N := by
  let P : cubeCobordism.InteriorPiece :=
    ⟨⟨openBox, boxOrientation⟩, _, isOrientedPiece_cubeRetraction⟩
  obtain ⟨G, hG, U, κ, hY, hκ, hval⟩ := exists_twisted_yGraph_openBox
  obtain ⟨N, hN⟩ := cubeCobordism.exists_isSurgeryAlong P hκ.isFramedTubes
  refine ⟨N, ⟨P, G, hY, U, κ, hκ, hN⟩, ?_⟩
  obtain ⟨-, -, φ, ν, hreg, -⟩ := IsSurgeryRelBoundary.reindex (X := modelSurface 0 0)
    (Equiv.prodCongr (finCongr hG.symm) (Equiv.refl Bool)) hN
  have := N.compactSpace
  have hin : ∀ (y : Fin 3 × Bool) (q : ℝ × ℂ),
      ((cubeRetraction (κ (Fin.cast hG.symm y.1, y.2) q : Space) : standardCube) : Space) =
        boxScale (twistedYTube y q) := fun y q => by
    have h := hval (Fin.cast hG.symm y.1, y.2) q
    refine (cubeClamp_of_mem ?_).trans ?_
    · exact interior_subset (h ▸ boxScale_twistedYTube_mem _ q)
    · simpa using h
  obtain ⟨hsc, hH⟩ := not_simplyConnectedSpace_twistedSurgery N.isTopologicalManifold hin hreg
  refine ⟨⟨Subsingleton.elim _ _, fun x _ => by rw [Subsingleton.elim x 0]; exact zero_mem _⟩,
    fun h => hsc ?_⟩
  obtain ⟨F, -, -⟩ := h
  have : ContractibleSpace cubeCobordism.carrier := convex_standardCube.contractibleSpace
    (nonempty_interior_standardCube.mono interior_subset)
  have := SimplyConnectedSpace.ofContractible cubeCobordism.carrier
  exact F.symm.toHomotopyEquiv.simplyConnectedSpace

end FiniteTypeFoundations
