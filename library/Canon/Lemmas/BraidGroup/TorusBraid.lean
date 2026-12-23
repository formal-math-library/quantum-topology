import Canon.Lemmas.Braid.Torus
import Canon.Lemmas.BraidGroup.BandGenerator
import Canon.Topology.Knot.Braid.TorusBraid

/-!
# Torus braids in the braid group of the Coxeter matrix of type `A`

The torus braid `BraidGroup.torusBraid m n` of the braid group `BraidGroup m` corresponds to the
torus braid `Braid.torusBraid m n` of the braid group of Artin's presentation under the
isomorphism `BraidGroup.artinEquiv`. The facts proved for the latter are carried over: the
permutation of a torus braid, and the torus braids that are central.
-/

namespace BraidGroup

/-- The isomorphism between the two braid groups carries the torus braid to the torus braid. -/
theorem artinEquiv_torusBraid (m : ℕ) (n : ℤ) :
    artinEquiv m (torusBraid m n) = Braid.torusBraid m n := by
  have h : (List.finRange (m - 1)).map (⇑(artinEquiv m) ∘ sigma) =
      (List.finRange (m - 1)).map Braid.BraidGroup.σ :=
    List.map_congr_left fun i _ => artinEquiv_sigma i
  rw [torusBraid, Braid.torusBraid, map_zpow, map_list_prod, List.map_map, h]

/-- The permutation of the torus braid with `n` twists is the `n`-th power of the cyclic
rotation `x ↦ x + 1`. -/
theorem toPerm_torusBraid_eq (m : ℕ) (n : ℤ) : toPerm m (torusBraid m n) = finRotate m ^ n := by
  rw [← toPerm_artinEquiv, artinEquiv_torusBraid, Braid.toPerm_torusBraid]

/-- A torus braid whose number of twists is a multiple of the number of strands is central. -/
theorem torusBraid_mul_mem_center (m : ℕ) (k : ℤ) :
    torusBraid m (m * k) ∈ Subgroup.center (BraidGroup m) := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply (artinEquiv m).injective
  rw [map_mul, map_mul, artinEquiv_torusBraid]
  exact Subgroup.mem_center_iff.1 (Braid.torusBraid_mul_mem_center m k) _

end BraidGroup
