import Canon.Lemmas.ComplementaryLemmas.Scanning.Continuity

/-!
# Scanning and the little cubes

Shrinking a submanifold into a little cube and multiplying the sides of its windows by the widths of
the cube does not change what is seen through the windows. For several disjoint little cubes this
needs the windows to stay in the unit cube, so that a window in one little cube does not see the
submanifolds in the others.

## Main results

* `ComplementaryLemmas.Scanning.scanChart_littleCube`: the scanning charts of the shrunk windows.
* `ComplementaryLemmas.Scanning.preimage_iUnion_littleCube`: what is seen from a point of a little cube.
-/

noncomputable section

namespace ComplementaryLemmas.Scanning

open Set Manifold Operad
open scoped Manifold

variable {p m : ℕ}

/-- The point of the unit cube that a little cube sends to `x`. -/
def cubeBack (c : LittleCube p) (x : Fin p → ℝ) : Fin p → ℝ :=
  fun l => (x l - c.lo l) / (c.hi l - c.lo l)

/-- A little cube acting on `ℝᵖ × ℝᵐ` through the first factor. -/
def cubeMap (c : LittleCube p) (y : EuclideanSpace ℝ (Fin (p + m))) :
    EuclideanSpace ℝ (Fin (p + m)) :=
  WithLp.toLp 2 (Fin.append (c.toFun (cubeProj p m y)) fun j => y (Fin.natAdd p j))

/-- The widths of a little cube are positive. -/
theorem width_pos (c : LittleCube p) (l : Fin p) : 0 < c.hi l - c.lo l := sub_pos.2 (c.lo_lt_hi l)

/-- A point is in the open box of a little cube if it comes from the open unit cube. -/
theorem cubeBack_mem_iff (c : LittleCube p) (x : Fin p → ℝ) :
    (cubeBack c x ∈ univ.pi fun _ => Ioo (0 : ℝ) 1) ↔ x ∈ c.openBox := by
  simp only [mem_pi, mem_univ, true_implies, cubeBack, LittleCube.openBox, mem_Ioo]
  refine forall_congr' fun l => ?_
  rw [lt_div_iff₀ (width_pos c l), div_lt_iff₀ (width_pos c l)]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The first coordinates of the image of a point under a little cube. -/
theorem cubeBack_cubeProj_cubeMap (c : LittleCube p) (y : EuclideanSpace ℝ (Fin (p + m))) :
    cubeBack c (cubeProj p m (cubeMap c y)) = cubeProj p m y := by
  funext l
  simp only [cubeBack, cubeProj, cubeMap, Fin.append_left, LittleCube.toFun, add_sub_cancel_right]
  exact mul_div_cancel_left₀ _ (width_pos c l).ne'

/-- A little cube acts injectively. -/
theorem cubeMap_injective (c : LittleCube p) : Function.Injective (cubeMap (m := m) c) := by
  intro y y' h
  refine (WithLp.ext_iff _).2 (funext fun k => Fin.addCases (fun i => ?_) (fun j => ?_) k)
  · have h1 := congrArg (fun v => cubeBack c (cubeProj p m v) i) h
    simp only [cubeBack_cubeProj_cubeMap] at h1
    exact h1
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (p + m)) => v (Fin.natAdd p j)) h
    simpa only [cubeMap, Fin.append_right] using h1

/-- The scanning chart of a window shrunk by a little cube is the scanning chart of the window
followed by the little cube. -/
theorem scanChart_littleCube (c : LittleCube p) (x e : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin (p + m))) :
    scanChart x (fun l => (c.hi l - c.lo l) * e l) y =
      cubeMap c (scanChart (cubeBack c x) e y) := by
  refine (WithLp.ext_iff _).2 (funext fun k => Fin.addCases (fun i => ?_) (fun j => ?_) k)
  · simp only [scanChart, cubeMap, cubeProj, cubeBack, Fin.append_left, LittleCube.toFun]
    rw [mul_add, mul_div_cancel₀ _ (width_pos c i).ne']
    ring
  · simp only [scanChart, cubeMap, Fin.append_right]

/-- What is seen of a submanifold shrunk by a little cube through the shrunk windows is what was
seen before. -/
theorem preimage_littleCube (c : LittleCube p) (x e : Fin p → ℝ)
    (W : Set (EuclideanSpace ℝ (Fin (p + m)))) :
    scanChart x (fun l => (c.hi l - c.lo l) * e l) ⁻¹' (cubeMap c '' W) =
      scanChart (cubeBack c x) e ⁻¹' W := by
  ext y
  rw [mem_preimage, scanChart_littleCube, (cubeMap_injective c).mem_set_image, mem_preimage]

/-- The sides of the windows for a family of submanifolds placed in little cubes: in each cube they
are the old sides, shrunk like the submanifold. -/
def sidesLittleCubes {k : ℕ} (c : Fin k → LittleCube p) (ε : Fin k → ScanningFunction p)
    (x : Fin p → ℝ) (i : Fin p) : ℝ :=
  ∑ j, ((c j).hi i - (c j).lo i) * (ε j).toFun i (cubeBack (c j) x)

/-- In one of the little cubes only the windows of this cube matter. -/
theorem sidesLittleCubes_of_mem {k : ℕ} (c : (littleCubes p).ops k)
    (ε : Fin k → ScanningFunction p) {x : Fin p → ℝ} {j : Fin k} (hx : x ∈ (c.1 j).openBox) :
    sidesLittleCubes c.1 ε x =
      fun i => ((c.1 j).hi i - (c.1 j).lo i) * (ε j).toFun i (cubeBack (c.1 j) x) := by
  funext i
  refine Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun j' _ hj' => ?_
  rw [toFun_eq_zero_of_notMem, mul_zero]
  rw [cubeBack_mem_iff]
  exact fun h => (c.2 hj').notMem_of_mem_left h hx

/-- Outside the little cubes all sides are zero. -/
theorem sidesLittleCubes_of_notMem {k : ℕ} (c : Fin k → LittleCube p)
    (ε : Fin k → ScanningFunction p) {x : Fin p → ℝ} (hx : ∀ j, x ∉ (c j).openBox) :
    sidesLittleCubes c ε x = 0 := by
  funext i
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [toFun_eq_zero_of_notMem, mul_zero]
  rw [cubeBack_mem_iff]
  exact hx j

/-- A window around a point of the open unit cube that lies in the closed cube lies in the open
one. -/
theorem scanChart_mem_openCube {z e : Fin p → ℝ}
    (h : ∀ y : EuclideanSpace ℝ (Fin (p + m)), cubeProj p m (scanChart z e y) ∈ Icc 0 1)
    (he : ∀ i, 0 ≤ e i) (hz : z ∈ univ.pi fun _ => Ioo (0 : ℝ) 1)
    (y : EuclideanSpace ℝ (Fin (p + m))) :
    cubeProj p m (scanChart z e y) ∈ univ.pi fun _ => Ioo (0 : ℝ) 1 := by
  intro i _
  have hcoord : ∀ y : EuclideanSpace ℝ (Fin (p + m)), cubeProj p m (scanChart z e y) i =
      z i + e i * Real.arctan (y (Fin.castAdd m i)) := fun y => by
    simp only [cubeProj, scanChart, Fin.append_left]
  rw [hcoord]
  rcases (he i).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, add_zero]
    exact hz i (mem_univ i)
  have h1 := (h (y - WithLp.toLp 2 fun _ => 1)).1 i
  have h2 := (h (y + WithLp.toLp 2 fun _ => 1)).2 i
  rw [hcoord] at h1 h2
  constructor
  · exact lt_of_le_of_lt h1 (by gcongr; exact sub_one_lt _)
  · exact lt_of_lt_of_le (by gcongr; exact lt_add_one _) h2

/-- If the windows of each submanifold stay in the unit cube, then from a point of one of the little
cubes one sees what was seen before of the submanifold in this cube, and nothing of the others. -/
theorem preimage_iUnion_littleCube {k : ℕ} (c : (littleCubes p).ops k)
    (ε : Fin k → ScanningFunction p) (W : Fin k → Set (EuclideanSpace ℝ (Fin (p + m))))
    (hW : ∀ j, ∀ w ∈ W j, cubeProj p m w ∈ univ.pi fun _ => Ioo (0 : ℝ) 1)
    (hε : ∀ j, ∀ z ∈ Icc (0 : Fin p → ℝ) 1, ∀ y : EuclideanSpace ℝ (Fin (p + m)),
      cubeProj p m (scanChart z (fun i => (ε j).toFun i z) y) ∈ Icc (0 : Fin p → ℝ) 1)
    {x : Fin p → ℝ} {j : Fin k} (hx : x ∈ (c.1 j).openBox) :
    scanChart x (sidesLittleCubes c.1 ε x) ⁻¹' (⋃ j, cubeMap (c.1 j) '' W j) =
      scanChart (cubeBack (c.1 j) x) (fun i => (ε j).toFun i (cubeBack (c.1 j) x)) ⁻¹' W j := by
  rw [sidesLittleCubes_of_mem c ε hx, preimage_iUnion, ← preimage_littleCube]
  refine subset_antisymm (iUnion_subset fun j' y hy => ?_) (subset_iUnion (fun j' => scanChart x
    (fun i => ((c.1 j).hi i - (c.1 j).lo i) * (ε j).toFun i (cubeBack (c.1 j) x)) ⁻¹'
      (cubeMap (c.1 j') '' W j')) j)
  by_cases hj : j' = j
  · exact hj ▸ hy
  exfalso
  obtain ⟨w, hw, hwy⟩ := hy
  have h1 : cubeProj p m (cubeMap (c.1 j') w) ∈ (c.1 j').openBox := by
    rw [← cubeBack_mem_iff, cubeBack_cubeProj_cubeMap]
    exact hW j' w hw
  have h2 : cubeProj p m (cubeMap (c.1 j') w) ∈ (c.1 j).openBox := by
    rw [hwy, scanChart_littleCube, ← cubeBack_mem_iff, cubeBack_cubeProj_cubeMap]
    have hb := (cubeBack_mem_iff _ _).2 hx
    exact scanChart_mem_openCube (hε j _ ⟨fun i => (hb i (mem_univ i)).1.le,
      fun i => (hb i (mem_univ i)).2.le⟩) (fun i => (ε j).nonneg i _) hb y
  exact (c.2 hj).notMem_of_mem_left h1 h2

end ComplementaryLemmas.Scanning
