/-
A surgery along a clasper with two nodes which changes the cube.
-/
import Canon.FiniteTypeFoundations.FiniteType.YSurgery
import Canon.Lemmas.Clasper.TwistedHTree
import Canon.Lemmas.FiniteTypeFoundations.CobordismClasses
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.TwistedExample
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.TwistedSurgery
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgeryExists

/-!
# A `Y_2`-surgery which changes the cube

The open box of the cube holds the H-tree with twisted leaves, dilated.  Its framed link has ten
components, the middle pair between the two nodes.  Surgery along it gives a Lagrangian cobordism
which is not simply connected.

## Main results

* `FiniteTypeFoundations.exists_isYkSurgery_two_not_equivalent_cube`.
-/

open AlgebraicTopology Set Topology Clasper
open scoped Manifold

noncomputable section

namespace FiniteTypeFoundations

/-- The solid tori of the H-tree with twisted leaves, dilated, lie in the open cube. -/
theorem boxScale_twistedHTube_mem (y : Fin 5 × Bool) (p : ℝ × ℂ) :
    boxScale (twistedHTube y p) ∈ interior standardCube :=
  have hb := abs_twistedHChart_le _ (slotRot_stdTube_discMap_mem isDiscCompression_discCompress
    (hEnds.symm y) p)
  boxScale_mem_interior_standardCube hb.1 hb.2

/-- **A `Y_2`-surgery which changes the cube**: some result of surgery on the cube along a
connected clasper with two nodes is Lagrangian and not equivalent to the cube. -/
theorem exists_isYkSurgery_two_not_equivalent_cube :
    ∃ N : Cobordism 0 0, cubeCobordism.IsYkSurgery 2 N ∧ N.IsLagrangian ∧
      ¬ cubeCobordism.Equivalent N := by
  let P : cubeCobordism.InteriorPiece :=
    ⟨⟨openBox, boxOrientation⟩, _, isOrientedPiece_cubeRetraction⟩
  obtain ⟨G, hG, U, κ, hl, hd, hn, hc, hκ, hval⟩ := exists_clasper_openBox twistedHTree
    isConnected_twistedHTree_carrier isSurgeryTube_twistedHTree
    (fun p hp => by
      obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
      exact abs_twistedHChart_le c hq)
    fun y q => mem_iUnion.2 ⟨endConstituent (hEnds.symm (y : Fin 5 × Bool)), _,
      slotRot_stdTube_discMap_mem isDiscCompression_discCompress _ q, rfl⟩
  obtain ⟨N, hN⟩ := cubeCobordism.exists_isSurgeryAlong P hκ.isFramedTubes
  have hn2 : G.numNodes = 2 := hn
  refine ⟨N, ⟨P, G, hc, (GraphClasper.isAllowable_iff_of_isConnected hc).2 ⟨hd, by omega⟩,
    hn2, U, κ, hκ, hN⟩, ?_⟩
  obtain ⟨-, -, φ, ν, hreg, -⟩ := IsSurgeryRelBoundary.reindex (X := modelSurface 0 0)
    (Equiv.prodCongr (finCongr hG.symm) (Equiv.refl Bool)) hN
  have := N.compactSpace
  have hin : ∀ (y : Fin 5 × Bool) (q : ℝ × ℂ),
      ((cubeRetraction (κ (Fin.cast hG.symm y.1, y.2) q : Space) : standardCube) : Space) =
        boxScale (twistedHTube y q) := fun y q => by
    have h := hval (Fin.cast hG.symm y.1, y.2) q
    refine (cubeClamp_of_mem ?_).trans ?_
    · exact interior_subset (h ▸ boxScale_twistedHTube_mem _ q)
    · exact h.trans (congrArg (fun z => boxScale (twistedHTube z q)) (Prod.ext (Fin.ext rfl) rfl))
  obtain ⟨M, c, e, L, T, hT, hs, hr, hnsc⟩ := exists_isSurgeryResult_sphereHTree
  obtain ⟨f, ν', hf, hMc, hab⟩ := exists_isFramedSurgery_sphere isConnected_sphereHTree_carrier
    isAllowable_sphereHTree hr (tube := twistedHTube) e hT hs
  obtain ⟨hsc, hH⟩ := not_simplyConnectedSpace_cubeSurgery boxScale_twistedHTube_mem hf hMc hnsc
    hab N.isTopologicalManifold hin hreg
  refine ⟨⟨Subsingleton.elim _ _, fun x _ => by rw [Subsingleton.elim x 0]; exact zero_mem _⟩,
    fun h => hsc ?_⟩
  obtain ⟨F, -, -⟩ := h
  have : ContractibleSpace cubeCobordism.carrier := convex_standardCube.contractibleSpace
    (nonempty_interior_standardCube.mono interior_subset)
  have := SimplyConnectedSpace.ofContractible cubeCobordism.carrier
  exact F.symm.toHomotopyEquiv.simplyConnectedSpace

end FiniteTypeFoundations

end
