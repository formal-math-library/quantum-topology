/-
Little disks as rectilinear embeddings of the cube.
-/
import Canon.Lemmas.Checks.FactorizationHomology.CubesAndDisks.Deformation
import Canon.Lemmas.Checks.FactorizationHomology.CubesAndDisks.DiskCategory
import Canon.Lemmas.FurtherNotions.LittleCubes.CubeCategory

/-!
# Little disks as rectilinear embeddings of the cube

The map `x ↦ a x + b` of a little disk of `ℝⁿ` also moves the cube inside itself.  If the images of
the cube under two little disks are disjoint, then the little disks do not overlap.

## Main definitions and results

* `Checks.CubesAndDisks.toCubes n`: the little disks as rectilinear embeddings, with
  `Checks.CubesAndDisks.isEmbedding_toCubes_map`.
* `Checks.CubesAndDisks.disjoint_image_iff`: two boxes are disjoint exactly if a coordinate
  separates them.
-/

open CategoryTheory InfinityCat Operad Topology ChainFactorization FurtherNotions

noncomputable section

namespace Checks.CubesAndDisks

variable {n : ℕ}

/-- Two little cubes are disjoint exactly if a coordinate separates them. -/
theorem disjoint_image_iff {c c' : RectEmb n} : Disjoint c.image c'.image ↔
    ∃ i, c.scale i + c'.scale i ≤ |c.shift i - c'.shift i| := by
  rw [RectEmb.image_eq, RectEmb.image_eq, Set.disjoint_univ_pi]
  refine exists_congr fun i => ?_
  have h := c.scale_pos i
  have h' := c'.scale_pos i
  rw [Set.Ioo_disjoint_Ioo, min_le_iff, le_max_iff, le_max_iff, le_abs]
  constructor
  · rintro ((h₁ | h₁) | (h₁ | h₁))
    · linarith
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
    · linarith
  · rintro (h₁ | h₁)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inl (Or.inr (by linarith))

/-- The rectilinear embedding of the cube by the map `x ↦ a x + b` of a little disk. -/
def toRect (d : LittleDisk (EuclideanSpace ℝ (Fin n))) : RectEmb n :=
  RectEmb.ofCoeff (fun _ => d.radius) d.centre.ofLp (fun _ => d.radius_pos) fun i => by
    have h := abs_le.1 ((PiLp.norm_apply_le d.centre i).trans
      (le_sub_iff_add_le'.2 d.radius_add_norm_le))
    constructor <;> linarith [h.1, h.2]

/-- The little disks as rectilinear embeddings of the cube. -/
def toCubes (n : ℕ) : SingleDisk (EuclideanSpace ℝ (Fin n)) ⥤ SingleCube n where
  obj _ := PUnit.unit
  map d := toRect d
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The points of the cube, which a little disk moves. -/
abbrev cubePoints (n : ℕ) : SingleDisk (EuclideanSpace ℝ (Fin n)) ⥤ Type :=
  toCubes n ⋙ SingleCube.points n

/-- Little disks keep disjoint images as rectilinear embeddings. -/
theorem keepsDisjoint_toCubes (n : ℕ) :
    KeepsDisjoint (cubePoints n) (SingleCube.points n) (toCubes n) :=
  ⟨fun _ h => h, fun _ _ h => h⟩

/-- The images of the cube under two little disks are disjoint exactly if the greatest coordinate of
the difference of the centres is at least the sum of the radii. -/
theorem disjoint_image_toRect_iff {d d' : LittleDisk (EuclideanSpace ℝ (Fin n))} :
    Disjoint (toRect d).image (toRect d').image ↔
      d.radius + d'.radius ≤ ‖d.centre.ofLp - d'.centre.ofLp‖ := by
  rw [disjoint_image_iff, ← not_lt, pi_norm_lt_iff (add_pos d.radius_pos d'.radius_pos)]
  push Not
  rfl

/-- Little disks with disjoint images of the cube do not overlap. -/
theorem keepsDisjoint_id (n : ℕ) : KeepsDisjoint (cubePoints n)
    (SingleDisk.points (EuclideanSpace ℝ (Fin n))) (𝟭 (SingleDisk (EuclideanSpace ℝ (Fin n)))) := by
  refine ⟨fun f _ => SingleDisk.injective_map f, fun f g h => ?_⟩
  refine (SingleDisk.disjoint_range_iff f g).2 ((LittleDisk.apart_iff _ _).2 ?_)
  obtain ⟨i, hi⟩ := disjoint_image_iff.1 ((SingleCube.disjoint_range_iff _ _).1 h)
  exact hi.trans (PiLp.norm_apply_le (LittleDisk.centre f - LittleDisk.centre g) i)

/-- Half the side of the greatest cube with the same centre in the image of a rectilinear
embedding. -/
def core (c : RectEmb n) : ℝ :=
  1 - ‖1 - c.scale‖

/-- A rectilinear embedding of the cube in itself does not stretch it. -/
theorem scale_le_one (c : RectEmb n) (i : Fin n) : c.scale i ≤ 1 := by
  linarith [(c.shift_bounds i).1, (c.shift_bounds i).2]

/-- The greatest cube has a positive side. -/
theorem core_pos (c : RectEmb n) : 0 < core c := by
  refine sub_pos.2 ((pi_norm_lt_iff one_pos).2 fun i => ?_)
  rw [Pi.sub_apply, Pi.one_apply, Real.norm_of_nonneg (sub_nonneg.2 (scale_le_one c i))]
  exact sub_lt_self 1 (c.scale_pos i)

/-- The greatest cube is not longer than the image in any direction. -/
theorem core_le_scale (c : RectEmb n) (i : Fin n) : core c ≤ c.scale i := by
  have h := norm_le_pi_norm (1 - c.scale) i
  rw [Pi.sub_apply, Pi.one_apply, Real.norm_of_nonneg (sub_nonneg.2 (scale_le_one c i))] at h
  exact sub_le_comm.1 h

/-- The greatest cube depends continuously on the rectilinear embedding. -/
theorem continuous_core : Continuous (core : RectEmb n → ℝ) :=
  continuous_const.sub (continuous_const.sub RectEmb.continuous_scale).norm

/-- Of the image of the cube under a little disk it is the radius. -/
theorem core_toRect (d : LittleDisk (EuclideanSpace ℝ (Fin n))) : core (toRect d) = d.radius := by
  rcases isEmpty_or_nonempty (Fin n) with h | h
  · rw [d.radius_eq_one inferInstance, core, Subsingleton.elim (1 - (toRect d).scale) 0, norm_zero,
      sub_zero]
  · have h₁ : 1 - (toRect d).scale = fun _ => 1 - d.radius := rfl
    have h₂ : d.radius ≤ 1 := by linarith [d.radius_add_norm_le, norm_nonneg d.centre]
    rw [core, h₁, pi_norm_const, Real.norm_of_nonneg (sub_nonneg.2 h₂), sub_sub_cancel]

/-- The little disks form a subspace of the rectilinear embeddings. -/
theorem isEmbedding_toCubes_map (a b : SingleDisk (EuclideanSpace ℝ (Fin n))) :
    IsEmbedding fun d : a ⟶ b => (toCubes n).map d := by
  have hc : Continuous (toRect : LittleDisk (EuclideanSpace ℝ (Fin n)) → RectEmb n) :=
    Continuous.subtype_mk (Continuous.prodMk
      (continuous_pi fun _ => LittleDisk.continuous_radius)
      ((PiLp.continuous_ofLp 2 _).comp LittleDisk.continuous_centre)) _
  refine IsEmbedding.of_comp hc (g := fun c : RectEmb n => (core c, WithLp.toLp 2 c.shift))
    (continuous_core.prodMk ((PiLp.continuous_toLp 2 _).comp RectEmb.continuous_shift)) ?_
  have h : (fun c : RectEmb n => (core c, WithLp.toLp 2 c.shift)) ∘ toRect =
      fun d : LittleDisk (EuclideanSpace ℝ (Fin n)) => (d.radius, d.centre) :=
    funext fun d => Prod.ext (core_toRect d) rfl
  exact h ▸ ⟨LittleDisk.isInducing_params, LittleDisk.params_injective⟩

end Checks.CubesAndDisks
