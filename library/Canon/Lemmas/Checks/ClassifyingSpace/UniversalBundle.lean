import Canon.Lemmas.CWComplex.LocallyPathConnected
import Canon.Lemmas.Covering.Existence
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.HomotopyGroup.Basic
import Canon.Lemmas.Topology.CWComplex.WellPointed
import Canon.Topology.EilenbergMacLane

/-!
# The universal covering of an Eilenberg–MacLane complex

A CW complex has a universal covering.  If the complex is an Eilenberg–MacLane space of type
`K(G, 1)`, then this covering is a universal bundle for the discrete group `G`.

## Main results

* `Checks.ClassifyingSpace.exists_universalBundle`: the universal covering as a universal bundle.
-/

open Set Topology unitInterval

namespace Checks.ClassifyingSpace

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

/-- A Hausdorff CW complex is semilocally simply connected: a neighbourhood of a point contracts to
it in the complex. -/
theorem semilocallySimplyConnected : SemilocallySimplyConnected X := by
  have := CWComplex.locallyPathConnectedSpace X
  refine .of_loops fun x => ?_
  obtain ⟨V, h, hV, hx, h0, hfix, -, h1⟩ := CWComplex.exists_deformation_to_point x
  refine ⟨V, hV.mem_nhds hx, fun γ hγ => ⟨⟨⟨⟨fun p => h (p.1, γ p.2), by fun_prop⟩,
    fun t => h0 _, fun t => h1 _ (hγ t)⟩, ?_⟩⟩⟩
  rintro t s (rfl | rfl)
  · exact (congrArg (fun y => h (t, y)) γ.source).trans ((hfix t).trans γ.source.symm)
  · exact (congrArg (fun y => h (t, y)) γ.target).trans ((hfix t).trans γ.target.symm)

variable {G : Type} [Group G]

/-- The universal covering of a `K(G, 1)` is a principal bundle for the discrete group `G` with
weakly contractible total space. -/
theorem exists_universalBundle (h : IsEilenbergMacLaneOneB G X) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : MulAction G P) (π : P → X),
      IsQuotientCoveringMap π G ∧ SimplyConnectedSpace P ∧
        ∀ (k : ℕ) (p : P), Subsingleton (π_ k P p) := by
  have := CWComplex.locallyPathConnectedSpace X
  have := h.1
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨e⟩ := (h.2 x₀).1
  obtain ⟨P, _, _, π, hπ, p₀, hp⟩ := exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq
    (e.trans (MulEquiv.inv' G)).toMonoidHom (semilocallySimplyConnected (X := X))
  have hP : SimplyConnectedSpace P := hπ.simplyConnectedSpace_of_bijective p₀
    (hp ▸ (e.trans (MulEquiv.inv' G)).bijective)
  refine ⟨P, inferInstance, inferInstance, π, hπ, hP, fun k p => ?_⟩
  match k with
  | 0 =>
    have := (pathConnectedSpace_iff_zerothHomotopy.1 (inferInstance : PathConnectedSpace P)).2
    exact HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
  | 1 => exact HomotopyGroup.pi1EquivFundamentalGroup.subsingleton
  | k + 2 =>
    exact hπ.isCoveringMap.subsingleton_homotopyGroup_of_base p
      ((h.2 (π p)).2 (k + 2) (by omega))

end Checks.ClassifyingSpace
