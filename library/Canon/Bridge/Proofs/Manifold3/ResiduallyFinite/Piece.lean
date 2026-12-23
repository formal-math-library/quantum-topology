import Canon.Lemmas.GroupTheory.CongruenceGluing.PrimePairs
import Canon.Other.Proofs.CharacterVariety.AssociatedSurface
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.FundamentalGroup.Peripheral

/-!
# Quotients of a piece that see its boundary groups

The piece of a cut 3-manifold contributes finite quotients of its group that meet the groups of
its boundary tori, at the base point by all paths, exactly in the `q * p`-th powers.

## Main results

* `Manifold3.boundaryGroup_eq_peripheralSubgroupB`: boundary groups are peripheral subgroups.
* `Manifold3.hasBoundaryQuotients_of_path`: the base point does not matter.
-/

open Set Topology FundamentalGroup
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace Manifold3

variable {X : Type*} [TopologicalSpace X]

/-- The ways of reaching the boundary from a point. -/
abbrev BoundaryPath (x : X) : Type _ := Σ b : ↥(Canon.manifoldBoundary 3 X), Path x (b : X)

/-- The group of a boundary component at a point, along a path to it. -/
def boundaryGroup {x : X} (j : BoundaryPath x) : Subgroup (FundamentalGroup X x) :=
  Canon.CharacterVariety.pi1Image (Canon.manifoldBoundary 3 X) j.1 j.2

/-- The group at `x` has quotients that meet all boundary groups exactly in the powers by
products of two primes, and separate. -/
def HasBoundaryQuotients (x : X) : Prop :=
  Group.HasPairPowerQuotients fun j : BoundaryPath x => boundaryGroup j

/-- Moving the base point along a path moves the boundary groups to boundary groups. -/
theorem boundaryGroup_trans {x y : X} (γ : Path x y) (j : BoundaryPath y) :
    boundaryGroup (x := x) ⟨j.1, γ.trans j.2⟩ =
      (boundaryGroup j).map (fundamentalGroupMulEquivOfPath γ).symm.toMonoidHom := by
  rw [boundaryGroup, boundaryGroup, Canon.CharacterVariety.pi1Image,
    Canon.CharacterVariety.pi1Image,
    MonoidHom.map_range]
  congr 1
  ext g
  simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom]
  refine (fundamentalGroupMulEquivOfPath (γ.trans j.2)).injective ?_
  rw [MulEquiv.apply_symm_apply, fundamentalGroupMulEquivOfPath_trans, MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply]

/-- The group of a boundary component along a path to it is the peripheral subgroup along the
reversed path. -/
theorem boundaryGroup_eq_peripheralSubgroupB {x : X} (j : BoundaryPath x) :
    boundaryGroup j = peripheralSubgroupB (Canon.manifoldBoundary 3 X) j.1 j.2.symm := by
  have key : ∀ g, (fundamentalGroupMulEquivOfPath j.2).symm g =
      fundamentalGroupMulEquivOfPath j.2.symm g := fun g => by
    refine (fundamentalGroupMulEquivOfPath j.2).injective ?_
    have h := FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply j.2.symm g
    rw [Path.symm_symm] at h
    rw [MulEquiv.apply_symm_apply, h]
  ext g
  simp only [boundaryGroup, Canon.CharacterVariety.pi1Image, peripheralSubgroupB,
    Subgroup.mem_map, MonoidHom.mem_range, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, key]
  exact ⟨fun ⟨l, hl⟩ => ⟨_, ⟨l, rfl⟩, hl⟩, fun ⟨_, ⟨l, hl⟩, hg⟩ => ⟨l, hl ▸ hg⟩⟩

/-- The quotients at one point give them at every point joined to it. -/
theorem hasBoundaryQuotients_of_path {x y : X} (γ : Path x y) (h : HasBoundaryQuotients x) :
    HasBoundaryQuotients y := by
  have h' := (h.comp fun j : BoundaryPath y => (⟨j.1, γ.trans j.2⟩ : BoundaryPath x)).map
    (fundamentalGroupMulEquivOfPath γ)
  refine Eq.mp (congrArg Group.HasPairPowerQuotients (funext fun j => ?_)) h'
  simp only [Function.comp_apply, boundaryGroup_trans, Subgroup.map_map]
  rw [show ((fundamentalGroupMulEquivOfPath γ).toMonoidHom.comp
    (fundamentalGroupMulEquivOfPath γ).symm.toMonoidHom) = MonoidHom.id _ from
      MonoidHom.ext fun g => by simp, Subgroup.map_id]

end Manifold3

end
