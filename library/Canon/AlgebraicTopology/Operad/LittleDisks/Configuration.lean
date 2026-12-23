/-
Configurations of little disks.
-/
import Canon.AlgebraicTopology.Operad.LittleDisks.Disk
import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Configurations of little disks

For a real inner product space `E` (in the source a finite-dimensional subrepresentation `V` of a
`G`-universe `U`) and `j ≥ 0`, the space `D_V(U)_j` consists of the `j`-tuples of little disks in
the unit disk of `E` whose images have pairwise disjoint interiors.

## Main definitions

* `Operad.LittleDiskConfig E j`: the space of `j`-tuples of pairwise nonoverlapping little disks,
  with the topology of the parameters.
* `Operad.LittleDiskConfig.map f`: the image of a configuration under a linear isometry `f`,
  taking the disk `v ↦ a v + b` to `w ↦ a w + f b`.
-/

noncomputable section

namespace Operad

universe u

open Function

variable (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The space `D_V(U)_j` of the source, for `E = V`: its points are the `j`-tuples
`(f_1, …, f_j)` of little disks in the unit disk of `E` whose images have pairwise disjoint
interiors.  It is a subspace of the product of `j` copies of the space of little disks, so that
it is topologised by the parameters `(a_i, b_i)` of the disks.

Convention: `E` is any real inner product space in place of `V`; `G` acts in `GOperad.littleDisksOfUniverse`. A little disk is the map of `D(E)`, stored by `(a, b)`; for `E = 0` there is one map, so one point at `j = 1` and none for `j ≥ 2`. The topology is the subspace one of the parameters.

See more: blumberg-hill-operadic-norms p.8
See more: blumberg-hill-operadic-norms p.9; blumberg-hill-operadic-norms p.9 -/
abbrev LittleDiskConfig (j : ℕ) : Type u :=
  {c : Fin j → LittleDisk E // Pairwise fun r s ↦ (c r).Apart (c s)}

variable {E} {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The image of a configuration of little disks under a linear isometry `f : E → F`: each disk
`v ↦ a v + b` is taken to the disk `w ↦ a w + f b`. -/
def LittleDiskConfig.map (f : E →ₗᵢ[ℝ] F) {j : ℕ} (c : LittleDiskConfig E j) :
    LittleDiskConfig F j :=
  ⟨fun r ↦ ⟨(c.1 r).radius, f (c.1 r).centre, (c.1 r).radius_pos, by
    rw [f.norm_map]; exact (c.1 r).radius_add_norm_le,
    fun h ↦ (c.1 r).radius_eq_one (f.injective.subsingleton)⟩, fun r s h ↦ by
    simpa only [LittleDisk.apart_iff, ← map_sub, f.norm_map] using c.2 h⟩

end Operad
