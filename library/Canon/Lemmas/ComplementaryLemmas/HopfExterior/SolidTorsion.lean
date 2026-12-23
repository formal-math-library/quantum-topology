/-
The maximal abelian torsion of the solid torus.
-/
import Canon.Lemmas.ComplementaryLemmas.HopfExterior.CyclicTorsion
import Canon.Lemmas.ComplementaryLemmas.HopfExterior.SolidCanonical
import Canon.Lemmas.Covering.FlatTorusMaximalAbelian
import Canon.Lemmas.Covering.ProdMap
import Canon.Lemmas.EulerStructure.CellPath
import Canon.Lemmas.EulerStructure.IntegralityCore
import Canon.Lemmas.FundamentalGroup.GreatCircle

/-!
# The torsion of the solid torus

The solid torus has the homotopy type of the circle.  So its first homology group is infinite cyclic
and its maximal abelian covering is contractible, and the maximal abelian torsion of every Euler
structure is `± t ^ k / (t - 1)` for a generator `t` of the first homology group.

* `ComplementaryLemmas.HopfExterior.nonempty_homology_addEquiv`: the first homology group.
* `ComplementaryLemmas.HopfExterior.contractibleSpace_maximalAbelian`: the maximal abelian covering.
* `ComplementaryLemmas.HopfExterior.exists_isMaximalAbelianTorsion_solid`: the torsion.
-/

open AlgebraicTopology CategoryTheory Metric Topology.CWComplex Manifold.FlatTorus

namespace ComplementaryLemmas.HopfExterior

/-- The disc is contractible. -/
theorem contractibleSpace_disc : ContractibleSpace Disc :=
  (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩

/-- The solid torus has the homotopy type of the circle. -/
theorem nonempty_homotopyEquiv_circle :
    Nonempty (ContinuousMap.HomotopyEquiv SolidTorus (Manifold.FlatTorus 1)) := by
  have := contractibleSpace_disc
  obtain ⟨h⟩ := ContractibleSpace.hequiv_unit Disc
  exact ⟨(ContinuousMap.HomotopyEquiv.prodCongr (.refl _) h).trans
    (Homeomorph.prodPUnit _).toHomotopyEquiv⟩

/-- The first homology group of the solid torus is infinite cyclic. -/
theorem nonempty_homology_addEquiv :
    Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of SolidTorus) ≃+ ℤ) := by
  obtain ⟨h⟩ := nonempty_homotopyEquiv_circle
  exact ⟨((singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) 1
    (h.trans (Homeomorph.funUnique (Fin 1) UnitAddCircle).toHomotopyEquiv)).trans
      UnitAddCircle.homologyOneEquiv).toAddEquiv⟩

/-- The maximal abelian covering of the solid torus is contractible. -/
theorem contractibleSpace_maximalAbelian {E : Type} [TopologicalSpace E]
    [AddAction (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of SolidTorus)) E]
    {p : C(E, SolidTorus)} (hp : IsMaximalAbelianCovering p) : ContractibleSpace E := by
  have := contractibleSpace_disc
  have : LocallyPathConnectedSpace Disc := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  obtain ⟨h⟩ := nonempty_homotopyEquiv_circle
  obtain ⟨e⟩ := hp.nonempty_homeomorph_of_commute
    ((⟨proj, continuous_proj⟩ : C(EuclideanSpace ℝ (Fin 1), Manifold.FlatTorus 1)).prodMap
      (.id Disc)) (isCoveringMap_proj.prodMap .id) fun x a b =>
        (FundamentalGroup.mulEquivOfHomotopyEquiv h x).injective (by
          rw [map_mul, map_mul, fundamentalGroup_mul_comm])
  exact e.symm.contractibleSpace

/-- **The torsion of the solid torus.**  For every finite complex on the solid torus, every Euler
structure and every homology orientation, the maximal abelian torsion `q` exists, it is not zero,
and `q (t - 1) = ± t ^ k`, where `t` is a generator of the first homology group. -/
theorem exists_isMaximalAbelianTorsion_solid [Topology.CWComplex (Set.univ : Set SolidTorus)]
    [Topology.CWComplex.Finite (Set.univ : Set SolidTorus)] (e : EulerStructure SolidTorus)
    (ω : HomologyOrientation SolidTorus)
    (g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of SolidTorus) ≃+ ℤ) :
    ∃ q, IsMaximalAbelianTorsion e ω q ∧ q ≠ 0 ∧ ∃ (s : ℤˣ) (k : ℤ),
      q * algebraMap _ _ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (g.symm 1)) - 1) =
        algebraMap _ _ ((s : ℤ) • MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (g.symm k))) := by
  have hcircle : ConnectedSpace (Manifold.FlatTorus 1) :=
    proj_surjective.connectedSpace continuous_proj
  have hdisc : PathConnectedSpace Disc := isPathConnected_iff_pathConnectedSpace.1
    ((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩)
  obtain ⟨q, hq⟩ := (IsMaximalAbelianTorsion.existsUnique_of_connectedSpace e ω).exists
  exact ⟨q, hq, ne_zero_and_exists_mul_sub_one_eq g
    (fun _ _ _ _ => contractibleSpace_maximalAbelian) hq⟩

end ComplementaryLemmas.HopfExterior
