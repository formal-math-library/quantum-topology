/-
Little disks in the unit disk of a real inner product space.
-/
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Little disks

Let `E` be a real inner product space: in the source, a finite-dimensional subrepresentation `V`
of a `G`-universe.  Write `D(E)` for its closed unit disk.  A *little disk* in `D(E)` is a map
`D(E) → D(E)` of the form `v ↦ a v + b` with `a > 0` and `b ∈ E`; it is recorded by its radius `a`
and its centre `b`, the image of `D(E)` being the closed disk of radius `a` about `b`.  For `E = 0`
the disk `D(E)` is a point with a single map to itself, recorded with `a = 1`.

## Main definitions

* `Operad.LittleDisk E`: the little disks in `D(E)`, with the topology of the parameters `(a, b)`.
* `Operad.LittleDisk.Apart`: two little disks whose images have disjoint interiors.
* `Operad.LittleDisk.comp`: the composite of two little disks.
-/

noncomputable section

namespace Operad

universe u

open Function Topology Metric

/-- A little disk in the closed unit disk `D(E)` of a real inner product space `E`: the map
`v ↦ a v + b` of `D(E)` into itself, with `a > 0` real and `b ∈ E`, given by its radius `a` and
its centre `b`.  No equivariance is asked of it.

This is one disk, the building block of the little disks operad: the spaces `D_V(U)_n` of `n`
little disks with pairwise disjoint interiors are `Operad.LittleDiskConfig`, the operadic
composition is `Operad.LittleDiskConfig.comp`, and the operad `D(U)` of a universe, with its
group action, is `GOperad.littleDisksOfUniverse`.

Convention: `E` is any real inner product space, in the source a subrepresentation `V`, whose action plays no part in one disk. A disk is the map, stored by its `a` and `b`; these are unique for `E ≠ 0`, and for `E = 0` the one map of the point `D(E)` is stored with `a = 1`.

See more: blumberg-hill-operadic-norms p.8
See more: blumberg-hill-operadic-norms p.9; blumberg-hill-operadic-norms p.9 -/
@[ext]
structure LittleDisk (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- The radius `a` of the image of the unit disk: the scaling factor of the map. -/
  radius : ℝ
  /-- The centre `b` of the image of the unit disk: the image of the origin. -/
  centre : E
  radius_pos : 0 < radius
  radius_add_norm_le : radius + ‖centre‖ ≤ 1
  /-- When `E = 0` the disk has radius `1`: the point `D(E)` has only one map to itself. -/
  radius_eq_one : Subsingleton E → radius = 1

/-- The little disks are topologised by their parameters `(a, b)`. -/
instance (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : TopologicalSpace (LittleDisk E) :=
  .induced (fun d ↦ (d.radius, d.centre)) inferInstance

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two little disks are *apart*, or do not overlap, when their images have disjoint interiors.
The image of `v ↦ a v + b` is the closed disk of radius `a` about `b`, so its interior is the
open disk of that radius and centre.  It is the condition on each pair of entries of a point of
the spaces `D_V(U)_n`, which are `Operad.LittleDiskConfig`.

See more: blumberg-hill-operadic-norms p.8
See more: blumberg-hill-operadic-norms p.9; blumberg-hill-operadic-norms p.9 -/
def LittleDisk.Apart (d e : LittleDisk E) : Prop :=
  Disjoint (ball d.centre d.radius) (ball e.centre e.radius)

/-- Two little disks are apart when the distance of their centres is at least the sum of their
radii. -/
theorem LittleDisk.apart_iff (d e : LittleDisk E) :
    d.Apart e ↔ d.radius + e.radius ≤ ‖d.centre - e.centre‖ := by
  rw [LittleDisk.Apart, disjoint_ball_ball_iff d.radius_pos e.radius_pos, dist_eq_norm]

/-- The composite `d ∘ e` of two little disks, `v ↦ a (a' v + b') + b`.  It is the composition
of maps of the unit disk; the operadic composition `(f; g₁, …, g_k) ↦ (fᵢ ∘ gᵢⱼ)` of tuples of
little disks, which applies it entrywise, is `Operad.LittleDiskConfig.comp`.

See more: blumberg-hill-operadic-norms p.8
See more: blumberg-hill-operadic-norms p.9; blumberg-hill-operadic-norms p.9 -/
def LittleDisk.comp (d e : LittleDisk E) : LittleDisk E where
  radius := d.radius * e.radius
  centre := d.radius • e.centre + d.centre
  radius_pos := mul_pos d.radius_pos e.radius_pos
  radius_add_norm_le := by
    have h := norm_add_le (d.radius • e.centre) d.centre
    rw [norm_smul, Real.norm_of_nonneg d.radius_pos.le] at h
    nlinarith [mul_le_mul_of_nonneg_left e.radius_add_norm_le d.radius_pos.le,
      d.radius_add_norm_le]
  radius_eq_one h := by rw [d.radius_eq_one h, e.radius_eq_one h, one_mul]

end Operad
