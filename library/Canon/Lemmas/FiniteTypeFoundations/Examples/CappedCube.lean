/-
The cube capped with a ball is the three-sphere.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.FiniteTypeFoundations.Examples.CubeCobordism
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Manifold.Orientation.Sphere

/-!
# The cube capped with a ball

The cube lies in three-space and so, by inverse stereographic projection, in the three-sphere,
where the closure of its complement is a ball.

## Main results

* `FiniteTypeFoundations.exists_ball_compl_cube`: the closure of the complement of the cube in the
  sphere is a ball.
* `FiniteTypeFoundations.hasSimplexClass_cubePatch`: a patch of the cube is positive.
-/

open AlgebraicTopology Set Topology Metric TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

open LocalDegree

/-- The unit sphere of four-space with its standard orientation. -/
def roundThreeSphere : BordismB.ClosedOrientedManifold 3 where
  carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  orientation := Manifold.sphereOrientation 3

/-- The last coordinate of `stereoInv x` has the sign of `‖x‖ - 1`. -/
theorem stereoInv_three_nonpos_iff (x : Space) :
    (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0 ↔ ‖x‖ ≤ 1 := by
  rw [Knot.stereoInv_apply]
  simp only [Matrix.cons_val]
  rw [div_le_iff₀ (by positivity), zero_mul, sub_nonpos, sq_le_one_iff₀ (norm_nonneg x)]

/-- The last coordinate of `stereoInv x` vanishes exactly on the unit sphere. -/
theorem stereoInv_three_eq_zero_iff (x : Space) :
    (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) 3 = 0 ↔ ‖x‖ = 1 := by
  rw [Knot.stereoInv_apply]
  simp only [Matrix.cons_val]
  rw [div_eq_zero_iff, or_iff_left (by positivity), sub_eq_zero,
    sq_eq_one_iff, or_iff_left (by linarith [norm_nonneg x])]

/-- A point of the sphere in the lower half is the image of a point of the unit ball. -/
theorem exists_stereoInv_eq_of_three_nonpos {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : (p : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0) :
    ∃ x ∈ closedBall (0 : Space) 1, Knot.stereoInv x = p := by
  have h : p ∈ range Knot.stereoInv := by
    rw [Knot.range_stereoInv]
    exact fun e => by linarith
  obtain ⟨x, rfl⟩ := h
  exact ⟨x, mem_closedBall_zero_iff.2 ((stereoInv_three_nonpos_iff x).1 hp), rfl⟩

/-- The cube in the sphere. -/
def cubeInclusion : C(standardCube, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨fun q => Knot.stereoInv q, Knot.continuous_stereoInv.comp continuous_subtype_val⟩

/-- The closure of the complement of the cube in the sphere is a ball. -/
theorem exists_ball_compl_cube :
    ∃ j : C(closedBall (0 : Space) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsEmbedding cubeInclusion ∧ IsEmbedding j ∧ range cubeInclusion ∪ range j = univ ∧
      range cubeInclusion ∩ range j = cubeInclusion '' range cubeParam ∧
      range cubeInclusion ∩ range j = j '' {x | ‖(x : Space)‖ = 1} := by
  obtain ⟨h, -, hball, hsph⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    convex_standardCube nonempty_interior_standardCube isBounded_standardCube
  rw [isClosed_standardCube.closure_eq] at hball
  have hcube : ∀ x : Space, h.symm x ∈ standardCube ↔ ‖x‖ ≤ 1 := fun x => by
    rw [← mem_closedBall_zero_iff, ← hball, h.image_eq_preimage_symm, mem_preimage]
  have hfr : ∀ x : Space, h.symm x ∈ frontier standardCube ↔ ‖x‖ = 1 := fun x => by
    rw [← mem_sphere_zero_iff_norm, ← hsph, h.image_eq_preimage_symm, mem_preimage]
  obtain ⟨H, hH, -⟩ := Knot.exists_homeomorph_sphere_stereoInv h.symm
  let i : C(standardCube, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := cubeInclusion
  let j : C(closedBall (0 : Space) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨fun y => H (-Knot.stereoInv y),
      H.continuous.comp (Knot.continuous_stereoInv.comp continuous_subtype_val).neg⟩
  have hi : IsEmbedding i := Knot.isEmbedding_stereoInv.comp IsEmbedding.subtypeVal
  have hj : IsEmbedding j := H.isEmbedding.comp ((Homeomorph.neg _).isEmbedding.comp
    (Knot.isEmbedding_stereoInv.comp IsEmbedding.subtypeVal))
  have hil : ∀ p, H p ∈ range i ↔ (p : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0 := by
    intro p
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨x, hx⟩ : ∃ x, h.symm x = (q : Space) := ⟨h _, h.symm_apply_apply _⟩
      have e : p = Knot.stereoInv x := H.injective (by rw [hH, hx]; exact hq.symm)
      rw [e, stereoInv_three_nonpos_iff, ← hcube, hx]
      exact q.2
    · intro hp
      obtain ⟨x, hx, rfl⟩ := exists_stereoInv_eq_of_three_nonpos hp
      exact ⟨(⟨h.symm x, (hcube x).2 (mem_closedBall_zero_iff.1 hx)⟩ : standardCube), (hH x).symm⟩
  have hjl : ∀ p, H p ∈ range j ↔ 0 ≤ (p : EuclideanSpace ℝ (Fin 4)) 3 := by
    intro p
    constructor
    · rintro ⟨y, hy⟩
      have e : p = -Knot.stereoInv (y : Space) := H.injective hy.symm
      rw [e]
      simpa using (stereoInv_three_nonpos_iff _).2 (mem_closedBall_zero_iff.1 y.2)
    · intro hp
      obtain ⟨x, hx, e⟩ := exists_stereoInv_eq_of_three_nonpos (p := -p) (by simpa using hp)
      exact ⟨⟨x, hx⟩, congrArg H (by rw [e, neg_neg])⟩
  have hb : ∀ p, H p ∈ i '' range cubeParam ↔
      (p : EuclideanSpace ℝ (Fin 4)) 3 = 0 := by
    intro p
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, hq⟩
      obtain ⟨x, hx⟩ : ∃ x, h.symm x = (q : Space) := ⟨h _, h.symm_apply_apply _⟩
      have e : p = Knot.stereoInv x := H.injective (by rw [hH, hx]; exact hq.symm)
      rw [e, stereoInv_three_eq_zero_iff, ← hfr, hx, isClosed_standardCube.frontier_eq,
        interior_standardCube]
      exact mem_modelSurface_zero.1 q.2
    · intro hp
      obtain ⟨x, -, rfl⟩ := exists_stereoInv_eq_of_three_nonpos hp.le
      have hx := (hfr x).2 ((stereoInv_three_eq_zero_iff x).1 hp)
      rw [isClosed_standardCube.frontier_eq, interior_standardCube] at hx
      exact ⟨_, ⟨⟨h.symm x, mem_modelSurface_zero.2 hx⟩, rfl⟩, (hH x).symm⟩
  have hsplit : range i ∩ range j = i '' range cubeParam := by
    ext u
    obtain ⟨p, rfl⟩ := H.surjective u
    exact ⟨fun hu => (hb p).2 (le_antisymm ((hil p).1 hu.1) ((hjl p).1 hu.2)),
      fun hu => ⟨(hil p).2 ((hb p).1 hu).le, (hjl p).2 ((hb p).1 hu).ge⟩⟩
  refine ⟨j, hi, hj, eq_univ_of_forall fun u => ?_, hsplit, ?_⟩
  · obtain ⟨p, rfl⟩ := H.surjective u
    rcases le_total ((p : EuclideanSpace ℝ (Fin 4)) 3) 0 with hp | hp
    exacts [Or.inl ((hil p).2 hp), Or.inr ((hjl p).2 hp)]
  · rw [hsplit]
    ext u
    obtain ⟨p, rfl⟩ := H.surjective u
    rw [hb]
    constructor
    · intro hp
      obtain ⟨x, hx, e⟩ := exists_stereoInv_eq_of_three_nonpos (p := -p) (by simp [hp])
      exact ⟨⟨x, hx⟩, (stereoInv_three_eq_zero_iff x).1 (by simp [e, hp]),
        congrArg H (by rw [e, neg_neg])⟩
    · rintro ⟨y, hy, hyp⟩
      have e : p = -Knot.stereoInv (y : Space) := H.injective hyp.symm
      simp [e, (stereoInv_three_eq_zero_iff _).2 hy]

/-- The patch box lies in the cube. -/
theorem patchBox_subset_standardCube : patchBox ⊆ standardCube := fun q hq =>
  ⟨abs_le.2 ⟨hq.1.1.le, hq.1.2.le⟩, abs_le.2 ⟨by linarith [hq.2.1.1], hq.2.1.2.le⟩,
    abs_le.2 ⟨by linarith [hq.2.2.1], hq.2.2.2⟩⟩

open Classical in
/-- The inclusion of the patch box in the cube, extended by the centre. -/
def cubePatch (q : Space) : standardCube :=
  if hq : q ∈ standardCube then ⟨q, hq⟩ else ⟨0, by simp [standardCube]⟩

/-- On the patch box it is the inclusion. -/
theorem cubePatch_of_mem {q : Space} (hq : q ∈ patchBox) :
    cubePatch q = ⟨q, patchBox_subset_standardCube hq⟩ :=
  dif_pos _

/-- It is a patch of the cube. -/
theorem isPatch_cubePatch : IsPatch cubeParam cubePatch := by
  have e : patchBox.domRestrict cubePatch = inclusion patchBox_subset_standardCube :=
    funext fun q => cubePatch_of_mem q.2
  refine ⟨?_, ?_, fun p q _ hpq => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict, e]
    exact continuous_inclusion _
  · rw [e]
    refine ⟨IsEmbedding.inclusion _, ?_⟩
    have hr : range (inclusion patchBox_subset_standardCube) = Subtype.val ⁻¹'
        {q : Space | q 0 ∈ Ioo (-1) 1 ∧ q 1 ∈ Ioo (1 / 2) 1 ∧ 0 < q 2} := by
      rw [range_inclusion]
      ext q
      exact ⟨fun hq => ⟨hq.1, hq.2.1, hq.2.2.1⟩,
        fun hq => ⟨hq.1, hq.2.1, hq.2.2, (abs_le.1 q.2.2.2).2⟩⟩
    rw [hr]
    exact (((isOpen_Ioo.preimage (continuous_coord 0)).inter
      ((isOpen_Ioo.preimage (continuous_coord 1)).inter
        (isOpen_lt continuous_const (continuous_coord 2)))).preimage continuous_subtype_val)
  · rw [cubePatch_of_mem q.2]
    exact Subtype.ext hpq

/-- Near a point of the open box the cube in the sphere is inverse stereographic projection. -/
theorem cubeInclusion_comp_cubePatch {q : Space} (hq : q ∈ patchInterior) :
    cubeInclusion ∘ cubePatch =ᶠ[𝓝 q] Knot.stereoInv := by
  refine Filter.eventuallyEq_of_mem (isOpen_patchInterior.mem_nhds hq) fun x hx => ?_
  rw [Function.comp_apply, cubePatch_of_mem (patchInterior_subset hx)]
  rfl

/-- The patch carries the standard classes to those of the orientation of the cube. -/
theorem hasSimplexClass_cubePatch {o : TopManifold.Orientation 3 standardCube}
    (ho : PreservesBoundaryOrientation o cubeParam) {q : Space} (hq : q ∈ patchInterior) :
    ∃ h : cubePatch q ∈ manifoldInterior 3 standardCube,
      HasSimplexClass (X := standardCube) (isPatch_cubePatch.continuousOn.mono patchInterior_subset)
        (cubePatch q) spaceOrientation
        ((homologyAlong.map ℤ (Subtype.val : manifoldInterior 3 standardCube → standardCube)
          continuous_subtype_val Subtype.val_injective ⟨cubePatch q, h⟩ 3).hom
            (o.toFun ⟨cubePatch q, h⟩).val) := by
  have hM := isTopologicalManifold_standardCube
  obtain ⟨ψ', hψ', hc'⟩ :=
    preservesBoundaryOrientation_iff.1 ho
  have := hM.t2Space
  have hc := isPatch_cubePatch.carries_of_carries hψ' hM
    (isFamilyOn_localClass o hM) hc' hq
  refine ⟨isPatch_cubePatch.mapsTo_interior hq, ?_⟩
  rw [localClass_eq o ⟨cubePatch q, isPatch_cubePatch.mapsTo_interior hq⟩]
  exact (hasSimplexClass_iff_carries (isPatch_cubePatch.continuousOn.mono patchInterior_subset)
    (isPatch_cubePatch.injOn.mono patchInterior_subset) isOpen_patchInterior Subset.rfl hq _).2 hc

end FiniteTypeFoundations

end
