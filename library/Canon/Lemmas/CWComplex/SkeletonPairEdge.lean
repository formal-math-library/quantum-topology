/-
The cellular boundary of an edge in the complex of the pairs of consecutive skeleta.
-/
import Canon.Lemmas.CWComplex.CellularChain
import Canon.Lemmas.CWComplex.SkeletonPairComparison
import Canon.Lemmas.Topology.SimplexToClosedBall

/-!
# The cellular boundary of an edge

For a (relative) CW complex `C` the complex `Topology.RelCWComplex.cellularChainComplex R C` of
the pairs of consecutive skeleta has, in degrees `1` and `0`, bases indexed by the cells in which
the differential sends an edge to its end point minus its starting point
(`Topology.RelCWComplex.exists_bases_cellularChainComplex_d_one`). The bases are the images of the
bases of cell classes of `cellularChainComplexB R id C` under the isomorphism
`cellularChainComplexBIso` of the two forms of the cellular chain complex.
-/

open CategoryTheory Limits AlgebraicTopology Metric

universe u

noncomputable section

namespace Topology.RelCWComplex

variable (R : Type u) [CommRing R] {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X)
  {D : Set X} [RelCWComplex C D]

/-- **The cellular boundary of an edge.**  The modules of cellular `1`-chains and `0`-chains of
`cellularChainComplex R C` have bases indexed by the `1`-cells and the `0`-cells in which the
differential sends an edge to its end point minus its starting point: if the characteristic map
of the `1`-cell `e` sends the end points `1` and `-1` of the interval `[-1, 1]` to the `0`-cells
`v` and `w`, then `d e = v - w`. -/
theorem exists_bases_cellularChainComplex_d_one :
    ∃ (b₁ : Module.Basis (cell C 1) R ((cellularChainComplex R C).X 1))
      (b₀ : Module.Basis (cell C 0) R ((cellularChainComplex R C).X 0)),
      ∀ (e : cell C 1) (v w : cell C 0),
        map 1 e (fun _ => 1) = map 0 v ![] → map 1 e (fun _ => -1) = map 0 w ![] →
          ((cellularChainComplex R C).d 1 0).hom (b₁ e) = b₀ v - b₀ w := by
  obtain ⟨bB₁, h₁⟩ := exists_basis_cellularChainComplex_id R C 1
  obtain ⟨bB₀, h₀⟩ := exists_basis_cellularChainComplex_id R C 0
  refine ⟨bB₁.map ((HomologicalComplex.eval _ _ 1).mapIso
      (cellularChainComplexBIso R C)).toLinearEquiv,
    bB₀.map ((HomologicalComplex.eval _ _ 0).mapIso
      (cellularChainComplexBIso R C)).toLinearEquiv, fun e v w hv hw => ?_⟩
  let χe : C(closedBall (0 : Fin 1 → ℝ) 1, X) :=
    ⟨fun x => map 1 e x, (continuousOn 1 e).domRestrict⟩
  have hpt : ∀ (c : cell C 0) (x : closedBall (0 : Fin 0 → ℝ) 1),
      map 0 c (x : Fin 0 → ℝ) = map 0 c ![] := fun c x =>
    congrArg (map 0 c) (Subsingleton.elim _ _)
  have e1 : bB₁ e = cellClass R (id : X → X) C 1 χe := h₁ e χe fun x => rfl
  have ev : bB₀ v = cellClass R (id : X → X) C 0 (ContinuousMap.const _ (map 0 v ![])) :=
    h₀ v _ fun x => (hpt v x).symm
  have ew : bB₀ w = cellClass R (id : X → X) C 0 (ContinuousMap.const _ (map 0 w ![])) :=
    h₀ w _ fun x => (hpt w x).symm
  have hmem1 : ∀ x : closedBall (0 : Fin 1 → ℝ) 1, χe x ∈ liftedSkeletonLT (id : X → X) C 2 :=
    fun x => closedCell_subset_skeletonLT 1 e ⟨x, x.2, rfl⟩
  have hmem0 : ∀ c : cell C 0, map 0 c ![] ∈ liftedSkeletonLT (id : X → X) C 1 :=
    fun c => closedCell_subset_skeletonLT 0 c ⟨![], by simp, rfl⟩
  have hend1 : χe (stdSimplex.toClosedBall 1 (stdSimplex.vertex 1)) = map 0 v ![] := by
    show map 1 e (stdSimplex.toClosedBall 1 (stdSimplex.vertex 1) : Fin 1 → ℝ) = _
    rw [stdSimplex.coe_toClosedBall_one_vertex_one]
    exact hv
  have hend0 : χe (stdSimplex.toClosedBall 1 (stdSimplex.vertex 0)) = map 0 w ![] := by
    show map 1 e (stdSimplex.toClosedBall 1 (stdSimplex.vertex 0) : Fin 1 → ℝ) = _
    rw [stdSimplex.coe_toClosedBall_one_vertex_zero]
    exact hw
  have hd := cellularChainComplex_d_cellClass_one R (id : X → X) C χe hmem1
    (hend0 ▸ hmem0 w) (hend1 ▸ hmem0 v)
  rw [hend1, hend0, ← e1, ← ev, ← ew] at hd
  have hcomm := congrArg (fun φ => φ.hom (bB₁ e)) ((cellularChainComplexBIso R C).hom.comm 1 0)
  show ((cellularChainComplex R C).d 1 0).hom
      (((cellularChainComplexBIso R C).hom.f 1).hom (bB₁ e)) =
    ((cellularChainComplexBIso R C).hom.f 0).hom (bB₀ v) -
      ((cellularChainComplexBIso R C).hom.f 0).hom (bB₀ w)
  rw [← map_sub, ← hd]
  exact hcomm

end Topology.RelCWComplex
