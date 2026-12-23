/-
The number of sheets of a covering and the index of the subgroup of the loops that lift.
-/
import Canon.Lemmas.Covering.TwoSheets
import Mathlib.GroupTheory.Index

/-!
# Sheets of a covering and the index of the loops that lift

For a covering map `p : E → X` with path-connected total space, the fundamental group of `X` at
`x` acts transitively on the fibre over `x` by monodromy, and the stabiliser of a point `e` of
the fibre is the image of the fundamental group of `E` at `e`.  So the number of sheets is the
index of that image.

## Main results

* `IsCoveringMap.exists_monodromy_apply_eq`: the monodromy action on a fibre is transitive.
* `IsCoveringMap.natCard_fiber_eq_index_range_mapOfEq`,
  `IsCoveringMap.natCard_fiber_eq_index_range_map`: the cardinality of a fibre is the index of
  the subgroup of the loops that lift to loops.
* `IsCoveringMapOn.ncard_preimage_eq_index_range_map`: the same for a map that is a covering
  over an open subset of a locally path-connected space, with connected preimage.
-/

open Topology

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

set_option backward.isDefEq.respectTransparency.types false in
/-- The fundamental group of the base acts transitively on a fibre of a covering with
path-connected total space: any two points of the fibre are joined by the lift of a loop. -/
theorem exists_monodromy_apply_eq [PathConnectedSpace E] (hp : IsCoveringMap p) {x : X}
    (a b : p ⁻¹' {x}) : ∃ γ : FundamentalGroup X x, hp.monodromy γ a = b := by
  let Γ : Path.Homotopic.Quotient a.1 b.1 :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a.1 b.1)
  refine ⟨FundamentalGroup.fromPath ((Γ.map ⟨p, hp.continuous⟩).cast a.2.symm b.2.symm), ?_⟩
  refine hp.monodromy_eq_of_map_eq (ex := a) (ey := b) Γ ?_
  rw [Path.Homotopic.Quotient.cast_cast]
  exact (Path.Homotopic.Quotient.cast_rfl_rfl _).symm

/-- A covering with path-connected total space has as many sheets as the index of the subgroup
of the loops of the base that lift to loops. -/
theorem natCard_fiber_eq_index_range_mapOfEq [PathConnectedSpace E] (hp : IsCoveringMap p)
    {x : X} (e : p ⁻¹' {x}) :
    Nat.card (p ⁻¹' {x}) = (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.2).range.index := by
  let _ := hp.fundamentalGroupMulAction x
  have htrans : MulAction.IsPretransitive (FundamentalGroup X x) (p ⁻¹' {x}) :=
    ⟨fun a b => hp.exists_monodromy_apply_eq a b⟩
  have hstab : MulAction.stabilizer (FundamentalGroup X x) e =
      (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.2).range := by
    ext γ
    rw [MulAction.mem_stabilizer_iff]
    exact (hp.mem_range_mapOfEq_iff e γ).symm
  rw [← hstab, MulAction.index_stabilizer_of_transitive]

/-- A covering with path-connected total space has as many sheets as the index of the image of
the fundamental group of the total space. -/
theorem natCard_fiber_eq_index_range_map [PathConnectedSpace E] (hp : IsCoveringMap p) (e : E) :
    Nat.card (p ⁻¹' {p e}) = (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range.index := by
  have h := hp.natCard_fiber_eq_index_range_mapOfEq (x := p e) ⟨e, rfl⟩
  have h2 : FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ (rfl : p e = p e) =
      FundamentalGroup.map ⟨p, hp.continuous⟩ e := by
    ext γ
    rw [FundamentalGroup.mapOfEq_apply]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  rw [← h2]
  exact h

end IsCoveringMap

/-- For a continuous map that is a covering over an open subset `U` of a locally
path-connected space, with connected preimage of `U`, the number of points over a point of `U`
is the index of the subgroup of the loops in `U` that lift to loops. -/
theorem IsCoveringMapOn.ncard_preimage_eq_index_range_map {M S : Type*} [TopologicalSpace M]
    [TopologicalSpace S] [LocallyPathConnectedSpace S] {p : M → S} {U : Set S}
    (hcov : IsCoveringMapOn p U) (hU : IsOpen U) (hp : Continuous p)
    (hconn : IsConnected (p ⁻¹' U)) (x : ↥(p ⁻¹' U)) :
    (p ⁻¹' {p x.1}).ncard =
      (FundamentalGroup.map ⟨U.restrictPreimage p, hp.restrictPreimage⟩ x).range.index := by
  have hq : IsCoveringMap (U.restrictPreimage p) := hcov.isCoveringMap_restrictPreimage
  have : LocallyPathConnectedSpace ↥U := hU.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace ↥(p ⁻¹' U) := hq.locallyPathConnectedSpace
  have : ConnectedSpace ↥(p ⁻¹' U) := isConnected_iff_connectedSpace.1 hconn
  have : PathConnectedSpace ↥(p ⁻¹' U) := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  rw [← hq.natCard_fiber_eq_index_range_map x, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun w => ⟨⟨w.1, (show p w.1 ∈ U from
        (show p w.1 = p x.1 from w.2).symm ▸ (show p x.1 ∈ U from x.2))⟩, Subtype.ext w.2⟩
      invFun := fun z => ⟨z.1.1, congrArg Subtype.val z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

