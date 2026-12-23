/-
Extending maps of the unit cube to space.
-/
import Canon.Lemmas.DefectTQFT.Gray.PiecewiseAffine

/-!
# Extending maps of the unit cube

A map of the unit cube into itself that keeps every face extends to the whole space by moving each
point as its nearest point in the cube is moved. The extension commutes with the projection to the
nearest point, respects composition exactly.

## Main definitions and results

* `DefectTQFT.cubeClamp`, `DefectTQFT.IsCubeMap`, `DefectTQFT.cubeExtend`.
* `DefectTQFT.cubeClamp_cubeExtend`, `DefectTQFT.cubeExtend_cubeExtend`.
-/

open Set

namespace DefectTQFT

variable {ι : Type*}

/-- The nearest point of the unit cube, coordinate by coordinate. -/
def cubeClamp (q : ι → ℝ) : ι → ℝ := fun i => max 0 (min 1 (q i))

theorem cubeClamp_nonneg (q : ι → ℝ) (i : ι) : 0 ≤ cubeClamp q i := le_max_left _ _

theorem cubeClamp_le_one (q : ι → ℝ) (i : ι) : cubeClamp q i ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem cubeClamp_mem (q : ι → ℝ) : cubeClamp q ∈ Icc (0 : ι → ℝ) 1 :=
  ⟨cubeClamp_nonneg q, cubeClamp_le_one q⟩

theorem cubeClamp_apply_of_le_zero {q : ι → ℝ} {i : ι} (h : q i ≤ 0) : cubeClamp q i = 0 := by
  simp [cubeClamp, h]

theorem cubeClamp_apply_of_one_le {q : ι → ℝ} {i : ι} (h : 1 ≤ q i) : cubeClamp q i = 1 := by
  simp [cubeClamp, h]

theorem cubeClamp_apply_of_mem {q : ι → ℝ} {i : ι} (h : 0 ≤ q i) (h' : q i ≤ 1) :
    cubeClamp q i = q i := by
  simp [cubeClamp, h, h']

/-- Points of the cube are their own nearest points. -/
theorem cubeClamp_of_mem {q : ι → ℝ} (h : q ∈ Icc (0 : ι → ℝ) 1) : cubeClamp q = q :=
  funext fun i => cubeClamp_apply_of_mem (h.1 i) (h.2 i)

/-- A map keeps the cube and each of its faces. -/
structure IsCubeMap (t : (ι → ℝ) → ι → ℝ) : Prop where
  mapsTo : MapsTo t (Icc 0 1) (Icc 0 1)
  face_zero : ∀ q ∈ Icc (0 : ι → ℝ) 1, ∀ i, q i = 0 → t q i = 0
  face_one : ∀ q ∈ Icc (0 : ι → ℝ) 1, ∀ i, q i = 1 → t q i = 1

/-- Each point moves as its nearest point of the cube does. -/
def cubeExtend (t : (ι → ℝ) → ι → ℝ) (q : ι → ℝ) : ι → ℝ :=
  q + (t (cubeClamp q) - cubeClamp q)

/-- On the cube the extension is the map. -/
theorem cubeExtend_of_mem (t : (ι → ℝ) → ι → ℝ) {q : ι → ℝ} (h : q ∈ Icc (0 : ι → ℝ) 1) :
    cubeExtend t q = t q := by
  simp [cubeExtend, cubeClamp_of_mem h]

variable {t t' : (ι → ℝ) → ι → ℝ}

/-- A coordinate outside `(0,1)` is not moved. -/
theorem cubeExtend_apply_of_outside (ht : IsCubeMap t) {q : ι → ℝ} {i : ι}
    (h : q i ≤ 0 ∨ 1 ≤ q i) : cubeExtend t q i = q i := by
  rcases h with h | h
  · simp [cubeExtend, cubeClamp_apply_of_le_zero h,
      ht.face_zero _ (cubeClamp_mem q) i (cubeClamp_apply_of_le_zero h)]
  · simp [cubeExtend, cubeClamp_apply_of_one_le h,
      ht.face_one _ (cubeClamp_mem q) i (cubeClamp_apply_of_one_le h)]

/-- A coordinate in `[0,1]` becomes that of the image of the nearest point. -/
theorem cubeExtend_apply_of_mem {q : ι → ℝ} {i : ι} (h : 0 ≤ q i) (h' : q i ≤ 1) :
    cubeExtend t q i = t (cubeClamp q) i := by
  simp [cubeExtend, cubeClamp_apply_of_mem h h']

/-- The extension commutes with taking nearest points. -/
theorem cubeClamp_cubeExtend (ht : IsCubeMap t) (q : ι → ℝ) :
    cubeClamp (cubeExtend t q) = t (cubeClamp q) := by
  have hm := ht.mapsTo (cubeClamp_mem q)
  funext i
  rcases le_total (q i) 0 with h | h
  · rw [cubeClamp_apply_of_le_zero (by rwa [cubeExtend_apply_of_outside ht (.inl h)]),
      ht.face_zero _ (cubeClamp_mem q) i (cubeClamp_apply_of_le_zero h)]
  rcases le_total 1 (q i) with h' | h'
  · rw [cubeClamp_apply_of_one_le (by rwa [cubeExtend_apply_of_outside ht (.inr h')]),
      ht.face_one _ (cubeClamp_mem q) i (cubeClamp_apply_of_one_le h')]
  · have e := cubeExtend_apply_of_mem (t := t) h h'
    rw [cubeClamp_apply_of_mem (by rw [e]; exact hm.1 i) (by rw [e]; exact hm.2 i), e]

/-- Extensions compose as the maps do. -/
theorem cubeExtend_cubeExtend (ht' : IsCubeMap t') (q : ι → ℝ) :
    cubeExtend t (cubeExtend t' q) = cubeExtend (fun p => t (t' p)) q := by
  have h := cubeClamp_cubeExtend ht' q
  rw [cubeExtend, h]
  simp only [cubeExtend]
  abel

/-- The extension of a piecewise affine map is piecewise affine. -/
theorem IsPiecewiseAffine.cubeExtend [Fintype ι] (ht : IsPiecewiseAffine t) :
    IsPiecewiseAffine (cubeExtend t) := by
  have hc : IsPiecewiseAffine (cubeClamp : (ι → ℝ) → ι → ℝ) :=
    IsPiecewiseAffine.pi fun i =>
      (IsPiecewiseAffine.const (0 : ℝ)).max
        ((IsPiecewiseAffine.const (1 : ℝ)).min (IsPiecewiseAffine.id.apply i))
  exact IsPiecewiseAffine.id.add ((ht.comp hc).sub hc)

end DefectTQFT
