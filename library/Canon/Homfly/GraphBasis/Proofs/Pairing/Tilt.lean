/-
The tilted positive affine coordinates of the drawing of the pairing.
-/
import Canon.Homfly.GraphBasis.Proofs.Pairing.Curves
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# The tilt of the picture

The picture of the pairing is seen along the normal, its height is the ordinate plus a multiple
of the normal, and it is scaled into the cube.  The change of coordinates is affine and keeps the
orientation of space.

## Main definitions

* `SkeinStructure.GraphBasis.Pairing.tiltScale`, `tiltCube`, `tiltSpace`: the scale, the map
  into the cube and its inverse.
* `SkeinStructure.GraphBasis.Pairing.tiltLinear`: the linear part of the map into the cube.

## Main results

* `SkeinStructure.GraphBasis.Pairing.det3_tiltLinear_pos`, `preservesAt_tiltSpace`.
* `SkeinStructure.GraphBasis.Pairing.tiltCube_mem_openCube`.
-/

open scoped ContDiff Topology Manifold
open RibbonGraphB Set

noncomputable section

namespace SkeinStructure.GraphBasis.Pairing

/-- Half the side of the box of space that fills the cube. -/
def tiltScale (G : ℕ) : ℝ := 8 * ((G : ℝ) + 2)

variable (G : ℕ) (c : ℝ)

/-- The box has positive size. -/
theorem tiltScale_pos : 0 < tiltScale G := by unfold tiltScale; positivity

/-- The point of the cube at a point of space, the height being the tilted ordinate. -/
def tiltCube (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((p.2.2 / tiltScale G + 1) / 2, (p.1 / tiltScale G + 1) / 2,
    ((p.2.1 + c * p.2.2) / tiltScale G + 1) / 2)

/-- The point of space at a point of the cube. -/
def tiltSpace (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (tiltScale G * (2 * q.2.1 - 1),
    tiltScale G * (2 * q.2.2 - 1) - c * (tiltScale G * (2 * q.1 - 1)),
    tiltScale G * (2 * q.1 - 1))

/-- Back from the cube a point of space is itself. -/
theorem tiltSpace_tiltCube (p : ℝ × ℝ × ℝ) : tiltSpace G c (tiltCube G c p) = p := by
  have h := (tiltScale_pos G).ne'
  obtain ⟨x, y, z⟩ := p
  simp only [tiltSpace, tiltCube, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- A point of the cube taken to space and back is itself. -/
theorem tiltCube_tiltSpace (q : ℝ × ℝ × ℝ) : tiltCube G c (tiltSpace G c q) = q := by
  have h := (tiltScale_pos G).ne'
  obtain ⟨x, y, z⟩ := q
  simp only [tiltSpace, tiltCube, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- The map into the cube is injective. -/
theorem injective_tiltCube : Function.Injective (tiltCube G c) :=
  Function.LeftInverse.injective (tiltSpace_tiltCube G c)

/-- The map back to space is injective. -/
theorem injective_tiltSpace : Function.Injective (tiltSpace G c) :=
  Function.LeftInverse.injective (tiltCube_tiltSpace G c)

/-- The map into the cube is smooth. -/
theorem contDiff_tiltCube : ContDiff ℝ ∞ (tiltCube G c) := by
  unfold tiltCube
  fun_prop

/-- The map back to space is smooth. -/
theorem contDiff_tiltSpace : ContDiff ℝ ∞ (tiltSpace G c) := by
  unfold tiltSpace
  fun_prop

/-- The linear part of `tiltCube`. -/
def tiltLinear : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (1 / (2 * tiltScale G)) •
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
          c • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

/-- The linear part in coordinates. -/
theorem tiltLinear_apply (v : ℝ × ℝ × ℝ) :
    tiltLinear G c v = (v.2.2 / (2 * tiltScale G), v.1 / (2 * tiltScale G),
      (v.2.1 + c * v.2.2) / (2 * tiltScale G)) := by
  simp [tiltLinear]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The map into the cube is affine with this linear part. -/
theorem hasFDerivAt_tiltCube (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (tiltCube G c) (tiltLinear G c) p := by
  refine ((tiltLinear G c).hasFDerivAt.add_const ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ))
    ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  show tiltCube G c q = tiltLinear G c q + _
  rw [tiltLinear_apply]
  simp only [tiltCube, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Its derivative is the linear part. -/
theorem fderiv_tiltCube (p : ℝ × ℝ × ℝ) : fderiv ℝ (tiltCube G c) p = tiltLinear G c :=
  (hasFDerivAt_tiltCube G c p).fderiv

/-- The map into the cube keeps the orientation. -/
theorem det3_tiltLinear_pos :
    0 < det3 (tiltLinear G c (1, 0, 0)) (tiltLinear G c (0, 1, 0)) (tiltLinear G c (0, 0, 1)) := by
  have := tiltScale_pos G
  simp [tiltLinear_apply, det3]
  positivity

/-- The linear part is injective. -/
theorem injective_tiltLinear : Function.Injective (tiltLinear G c) :=
  injective_of_det3_pos _ (det3_tiltLinear_pos G c)

/-- The map back to space keeps the orientation. -/
theorem preservesAt_tiltSpace (q : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (tiltSpace G c) q := by
  refine preservesAt_space_of_det3_pos ?_
  have hd := ((contDiff_tiltSpace G c).differentiable (by simp) q).hasFDerivAt
  have h := ((hasFDerivAt_tiltCube G c (tiltSpace G c q)).comp q hd).congr_of_eventuallyEq
    (f₁ := id) (Filter.Eventually.of_forall fun x => (tiltCube_tiltSpace G c x).symm)
  have he := h.unique (hasFDerivAt_id q)
  have key : ∀ v, tiltLinear G c (fderiv ℝ (tiltSpace G c) q v) = v := fun v =>
    DFunLike.congr_fun he v
  have hm := det3_map (tiltLinear G c) (fderiv ℝ (tiltSpace G c) q (1, 0, 0))
    (fderiv ℝ (tiltSpace G c) q (0, 1, 0)) (fderiv ℝ (tiltSpace G c) q (0, 0, 1))
  rw [key, key, key, show det3 (1, 0, 0) (0, 1, 0) (0, 0, 1) = 1 by simp [det3]] at hm
  by_contra hn
  linarith [mul_nonpos_of_nonneg_of_nonpos (det3_tiltLinear_pos G c).le (not_lt.1 hn)]

/-- A point of the box goes into the open cube. -/
theorem tiltCube_mem_openCube {p : ℝ × ℝ × ℝ} (hx : |p.1| < tiltScale G)
    (hz : |p.2.2| < tiltScale G) (hy : |p.2.1 + c * p.2.2| < tiltScale G) :
    tiltCube G c p ∈ openCube := by
  have key : ∀ t : ℝ, |t| < tiltScale G → (t / tiltScale G + 1) / 2 ∈ Ioo (0 : ℝ) 1 := by
    intro t ht
    obtain ⟨h1, h2⟩ := abs_lt.1 ht
    have hK := tiltScale_pos G
    have e1 : -1 < t / tiltScale G := by rw [lt_div_iff₀ hK]; linarith
    have e2 : t / tiltScale G < 1 := by rw [div_lt_one hK]; exact h2
    constructor <;> linarith
  exact ⟨⟨key _ hz, key _ hx⟩, key _ hy⟩

end SkeinStructure.GraphBasis.Pairing

end
