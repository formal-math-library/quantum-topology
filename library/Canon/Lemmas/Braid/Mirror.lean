/-
The mirror automorphism of the braid groups on words, permutations, pure braids and the lower
central series of the pure braid group.
-/
import Canon.Braid.Pure
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Braid.Dehornoy.SigmaWord
import Canon.Lemmas.Braid.MirrorHom
import Mathlib.GroupTheory.Nilpotent

/-!
# The mirror automorphism of a braid group

Reflecting a braid in the plane of its picture exchanges every crossing with its inverse.  On
the braid group this is the automorphism `Braid.BraidGroup.mirror n`, which sends each Artin
generator to its inverse.  It does not change the permutation of a braid, and so it preserves
the pure braid group and every term of its lower central series.

## Main results

* `Braid.BraidGroup.mirror_mk_mk`: on words it replaces every letter by its inverse.
* `Braid.BraidGroup.toPerm_mirror`: a braid and its mirror image have the same permutation.
* `Braid.BraidGroup.mirror_mem_lowerCentralSeries`: it preserves the terms of the lower central
  series of the pure braid group.
-/

namespace Braid

namespace BraidGroup

variable {n : ℕ}

/-- On the braid of a word the mirror automorphism replaces every letter by its inverse. -/
theorem mirror_mk_mk (w : List (Fin (n - 1) × Bool)) :
    mirror n (mk n (FreeGroup.mk w)) = mk n (FreeGroup.mk (w.map fun a => (a.1, !a.2))) := by
  rw [mk_mk_eq_prod, mk_mk_eq_prod, map_list_prod, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left ?_
  rintro ⟨i, b⟩ -
  cases b <;> simp

/-- A braid and its mirror image have the same permutation. -/
@[simp]
theorem toPerm_mirror (b : BraidGroup n) : toPerm n (mirror n b) = toPerm n b := by
  have h : (toPerm n).comp (mirror n) = toPerm n :=
    hom_ext fun i => by
      rw [MonoidHom.comp_apply, mirror_σ, toPerm_σ_inv, toPerm_σ]
  exact DFunLike.congr_fun h b

/-- The mirror image of a pure braid is pure. -/
theorem mirror_mem_pureBraidGroup {b : BraidGroup n} (hb : b ∈ PureBraidGroup n) :
    mirror n b ∈ PureBraidGroup n := by
  have h : toPerm n b = 1 := hb
  show toPerm n (mirror n b) = 1
  rw [toPerm_mirror, h]

/-- The mirror automorphism maps every term of the lower central series of the pure braid group
into itself. -/
theorem map_mirror_lowerCentralSeries_le (j : ℕ) :
    ((PureBraidGroup n).lowerCentralSeries j).map (mirror n) ≤
      (PureBraidGroup n).lowerCentralSeries j := by
  induction j with
  | zero =>
    rintro _ ⟨b, hb, rfl⟩
    exact mirror_mem_pureBraidGroup hb
  | succ j ih =>
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.map_commutator]
    refine Subgroup.commutator_mono ih ?_
    rintro _ ⟨b, hb, rfl⟩
    exact mirror_mem_pureBraidGroup hb

/-- The mirror image of a braid in a term of the lower central series of the pure braid group
lies in the same term. -/
theorem mirror_mem_lowerCentralSeries {b : BraidGroup n} {j : ℕ}
    (hb : b ∈ (PureBraidGroup n).lowerCentralSeries j) :
    mirror n b ∈ (PureBraidGroup n).lowerCentralSeries j :=
  map_mirror_lowerCentralSeries_le j (Subgroup.mem_map_of_mem _ hb)

end BraidGroup

end Braid
