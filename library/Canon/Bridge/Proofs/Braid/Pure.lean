import Canon.Braid.Pure
import Canon.Bridge.Proofs.Braid.Closure
import Canon.Bridge.Proofs.Braid.Group
import Mathlib.GroupTheory.Nilpotent

/-!
# Pure braids in the two presentations

The isomorphism between the two presentations of the braid group reads a word as the same word and
keeps the permutation of the strands. So it carries the pure braid group onto the pure braid group
and each term of the lower central series onto the corresponding term.

## Main results

* `Braid.groupEquiv_mk`: a word spells corresponding braids.
* `Braid.toPerm_groupEquiv`: the permutation of a braid is the same in both presentations.
* `Braid.mem_lowerCentralSeries_pure_iff`: the lower central series of the pure braids
  correspond.
-/

namespace Braid

variable {n : ℕ}

/-- A word spells corresponding braids in the two presentations. -/
theorem groupEquiv_mk (w : List (Fin (n - 1) × Bool)) :
    Bridge.Braid.groupEquiv n (BraidGroup.mk n (FreeGroup.mk w)) =
      Canon.BraidGroup.ofWord w := by
  have h : (Bridge.Braid.groupEquiv n).toMonoidHom.comp (BraidGroup.mk n) =
      PresentedGroup.mk (Canon.braidRels n) :=
    FreeGroup.ext_hom _ _ fun i => Bridge.Braid.groupEquiv_σ i
  exact (DFunLike.congr_fun h (FreeGroup.mk w)).trans (ofWord_eq_presentedGroup_mk w).symm

/-- The permutation of a braid is the same in both presentations. -/
theorem toPerm_groupEquiv (β : BraidGroup n) :
    Canon.BraidGroup.toPerm (Bridge.Braid.groupEquiv n β) = BraidGroup.toPerm n β :=
  DFunLike.congr_fun (BraidGroup.hom_ext
    (φ := Canon.BraidGroup.toPerm.comp (Bridge.Braid.groupEquiv n).toMonoidHom)
    (ψ := BraidGroup.toPerm n) fun i => by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Bridge.Braid.groupEquiv_σ,
        Canon.BraidGroup.toPerm_σ]
      exact ((adjSwap_eq_swap i).symm.trans (BraidGroup.lift_σ _ _ _ i).symm)) β

/-- The isomorphism of the presentations carries pure braids onto pure braids. -/
theorem map_groupEquiv_pureBraidGroup (n : ℕ) :
    (PureBraidGroup n).map (Bridge.Braid.groupEquiv n).toMonoidHom =
      Canon.BraidGroup.pureBraidGroup n := by
  ext x
  rw [Subgroup.mem_map_equiv, PureBraidGroup, Canon.BraidGroup.pureBraidGroup, MonoidHom.mem_ker,
    MonoidHom.mem_ker, ← toPerm_groupEquiv, MulEquiv.apply_symm_apply]

/-- The isomorphism of the presentations carries the lower central series of the pure braids onto
that of the other presentation. -/
theorem mem_lowerCentralSeries_pure_iff {β : BraidGroup n} {k : ℕ} :
    β ∈ (PureBraidGroup n).lowerCentralSeries k ↔
      Bridge.Braid.groupEquiv n β ∈ (Canon.BraidGroup.pureBraidGroup n).lowerCentralSeries k := by
  rw [← map_groupEquiv_pureBraidGroup, ← Subgroup.map_lowerCentralSeries, Subgroup.mem_map_equiv,
    MulEquiv.symm_apply_apply]

end Braid
