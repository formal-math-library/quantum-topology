/-
The sides of a separating torus of a drilled level have non-commuting groups.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.ChartFibre
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SplitLevels
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.Peripheral

/-!
# The sides of a split do not commute

A level with commutative group and two tori is carried by each of them.  So a side of a
separating torus with such a group would carry the torus into the group of the other torus of the
side, a torus of the boundary, and the torus would be parallel to the boundary.

## Main results

* `LowDimensionalTopology.Tower.IsCablingSplit.exists_not_commute`.
-/

open Set Topology
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath)
open NormalSurfaces.TorusUniqueness (IsToralPiece)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **A side of a separating torus that reaches the boundary does not commute.** -/
theorem IsCablingSplit.exists_not_commute {B u w : ℕ}
    {X T V C S A : Set (EuclideanSpace ℝ (Fin 3))} {τ : SolidTori 1}
    {hY : ∀ y : ↥(X \ τ.openSet), FundamentalGroup ↥(X \ τ.openSet) y}
    {hS : ∀ x : S, FundamentalGroup S x} (hs : IsCablingSplit B X τ T V C)
    (hYT : IsToralPiece ↥(X \ τ.openSet)) (hYl : IsSeifertLevel u (X \ τ.openSet) hY)
    (hSl : IsSeifertLevel w S hS) (hSY : S ⊆ X \ τ.openSet) (hfr : frontier S = A ∪ T)
    (hA : IsConnected A) (hAY : A ⊆ frontier (X \ τ.openSet)) (hdis : Disjoint A T) (x : S) :
    ∃ a b : FundamentalGroup S x, ¬ Commute a b := by
  by_contra hno
  push Not at hno
  set Y := X \ τ.openSet
  have hScl : IsClosed S := hSl.polyhedron.isCompact.isClosed
  have hsubS : frontier S ⊆ S := hScl.frontier_subset
  have hTcl : IsClosed T := hs.inter ▸ hs.polyhedronV.isClosed.inter hs.polyhedronC.isClosed
  have hAcl : IsClosed A := isClosed_of_closure_subset fun z hz => by
    have hzY := closure_minimal hAY isClosed_frontier hz
    have hzS := closure_minimal (subset_union_left.trans hfr.superset) isClosed_frontier hz
    exact (hfr.subset hzS).resolve_right fun hT => hzY.2 (hs.subset_interior hT)
  obtain ⟨⟨c, hc, -, hcF⟩, -⟩ := id hs.isInnerTorus
  have htF : c ((1, 1), 0) ∈ (Subtype.val ⁻¹' T : Set Y) :=
    hcF.subset (mem_range_self (1, 1))
  set t : Y := c ((1, 1), 0)
  have htS : (t : EuclideanSpace ℝ (Fin 3)) ∈ frontier S := hfr.superset (Or.inr htF)
  obtain ⟨a, ha⟩ := hA.nonempty
  have haS : a ∈ frontier S := hfr.superset (Or.inl ha)
  have hcomp : connectedComponentIn (frontier S) a = A := by
    rw [hfr]
    exact connectedComponentIn_union_eq hAcl hTcl hdis hA.isPreconnected ha
  have hnc : ¬ IsConnected (frontier S) := fun hcn => disjoint_left.1 hdis
    (hcomp.subset ((hcn.isPreconnected.connectedComponentIn haS).superset htS)) htF
  obtain ⟨φ, hφ, hφa⟩ := hSl.exists_frontierChart (x := ⟨a, hsubS haS⟩) haS
  obtain ⟨-, -, hsurj⟩ := hSl.annulus_of_commute hnc hno
  have hφA : ∀ v, (φ v : EuclideanSpace ℝ (Fin 3)) ∈ A := fun v =>
    hcomp.subset ((congrArg (connectedComponentIn (frontier S)) (congrArg Subtype.val hφa)).subset
      (hφ.range_eq.subset (mem_image_of_mem _ (mem_range_self v))))
  -- loops of the torus move into the boundary along a path of the side
  let incl : C(S, Y) := ⟨Set.inclusion hSY, continuous_inclusion hSY⟩
  let k : C((Subtype.val ⁻¹' T : Set Y), S) :=
    ⟨fun z => ⟨z, hsubS (hfr.superset (Or.inr z.2))⟩, by fun_prop⟩
  let b : C(Circle × Circle, Canon.manifoldBoundary 3 Y) :=
    ⟨fun v => ⟨incl (φ v), hYl.manifoldBoundary_eq.superset (hAY (hφA v))⟩, by fun_prop⟩
  have : ConnectedSpace S := isConnected_iff_connectedSpace.1 hSl.isConnected
  have := hSl.isManifold.pathConnectedSpace
  let p : Path (k ⟨t, htF⟩) (φ (1, 1)) := PathConnectedSpace.somePath _ _
  have hper : IsPeripheral (t : Y) (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C((Subtype.val ⁻¹' T : Set Y), Y))
        ⟨t, htF⟩).range := by
    refine ⟨b (1, 1), p.map incl.continuous, ?_⟩
    rintro _ ⟨g, rfl⟩
    refine ⟨1, one_ne_zero, ?_⟩
    obtain ⟨v, hv⟩ := hsurj φ hφ
      (fundamentalGroupMulEquivOfPath p (FundamentalGroup.map k ⟨t, htF⟩ g))
    refine ⟨FundamentalGroup.map b (1, 1) v, ?_⟩
    rw [pow_one]
    refine ((FundamentalGroup.map_comp_apply _ b (1, 1) v).symm.trans
      (FundamentalGroup.map_comp_apply incl φ (1, 1) v)).trans ?_
    rw [hv, FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
    exact congrArg _ (FundamentalGroup.map_comp_apply incl k _ g).symm
  obtain ⟨a', ha', W, hW⟩ :=
    IsPeripheral.exists_isParallelBy hYT hs.isInnerTorus (x := ⟨t, htF⟩) hper
  exact hs.not_parallel a' ha' W hW

end LowDimensionalTopology.Tower

end
