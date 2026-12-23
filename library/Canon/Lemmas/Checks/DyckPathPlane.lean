/-
Rational Dyck paths in the plane.
-/
import Canon.Lemmas.TorusLinkHomology.DyckPathCalculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Rational Dyck paths in the plane

Mellit (pages 7 and 8 of his paper) draws an `(m, n)`-Dyck path in the plane, with the diagonal
`y = n / m * x`, the lines parallel to it and the distance from it.  In `RationalDyck` all this is
expressed by the integers `m * y - n * x`.

* `Checks.DyckPathPlane.mem_dyckPaths_iff`: the steps of a Dyck path stay weakly above the diagonal.
* `Checks.DyckPathPlane.exists_vStar_eq_erase`: the only outer vertex that `vStar` leaves out is the
  one farthest from the diagonal.
* `Checks.DyckPathPlane.hPlus_eq_ncard`: `hPlus` counts the pairs of a horizontal step and a
  vertical one to the right of it that are met by a common line parallel to the diagonal.
-/

open RationalDyck Set

namespace Checks.DyckPathPlane

/-- A lattice point as a point of the plane. -/
noncomputable def point (p : ℕ × ℕ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(p.1 : ℝ), (p.2 : ℝ)]

/-- The first coordinate of a lattice point. -/
@[simp]
theorem point_apply_zero (p : ℕ × ℕ) : point p 0 = p.1 := rfl

/-- The second coordinate of a lattice point. -/
@[simp]
theorem point_apply_one (p : ℕ × ℕ) : point p 1 = p.2 := rfl

/-- The line through `(0, 0)` and `(m, n)`. -/
noncomputable def diagonal (m n : ℕ) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  line[ℝ, point (0, 0), point (m, n)]

/-- The `i`-th step of a path, as a segment. -/
noncomputable def step (π : List (ℕ × ℕ)) (i : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  segment ℝ (point (vertex π i)) (point (vertex π (i + 1)))

/-- The linear form that is constant on the lines parallel to the diagonal. -/
private noncomputable def height (m n : ℕ) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
  ((m : ℝ) • EuclideanSpace.proj (1 : Fin 2) - (n : ℝ) • EuclideanSpace.proj (0 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)

private theorem height_apply (m n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    height m n x = m * x 1 - n * x 0 := by
  simp [height]

private theorem height_point (m n : ℕ) (p : ℕ × ℕ) :
    height m n (point p) = level m n p := by
  simp [height_apply, level]

private theorem image_step (m n : ℕ) (π : List (ℕ × ℕ)) (i : ℕ) :
    height m n '' step π i =
      uIcc (level m n (vertex π i) : ℝ) (level m n (vertex π (i + 1)) : ℝ) := by
  have h := image_segment ℝ (height m n).toAffineMap (point (vertex π i))
    (point (vertex π (i + 1)))
  rw [LinearMap.coe_toAffineMap, height_point, height_point, segment_eq_uIcc] at h
  exact h

/-- The Dyck paths are the lattice paths from `(0, 0)` to `(m, n)` with steps `(1, 0)` and `(0, 1)`
all of whose points lie weakly above the line `y = n / m * x`. -/
theorem mem_dyckPaths_iff {m : ℕ} (hm : 0 < m) (n : ℕ) (π : List (ℕ × ℕ)) :
    π ∈ dyckPaths m n ↔ (∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) ∧ π.sum = (m, n) ∧
      ∀ i < π.length, ∀ x ∈ step π i, (n : ℝ) / m * x 0 ≤ x 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have key (x : EuclideanSpace ℝ (Fin 2)) : (n : ℝ) / m * x 0 ≤ x 1 ↔ 0 ≤ height m n x := by
    rw [height_apply, div_mul_eq_mul_div, div_le_iff₀ hm', sub_nonneg, mul_comm (x 1)]
  rw [Path.mem_dyckPaths_iff]
  refine and_congr_right fun hs => and_congr_right fun hsum => ?_
  simp only [key]
  constructor
  · intro h i _ x hx
    have h1 : height m n x ∈ height m n '' step π i := mem_image_of_mem _ hx
    rw [image_step, mem_uIcc] at h1
    have h2 : (0 : ℝ) ≤ level m n (vertex π i) := by exact_mod_cast h i
    have h3 : (0 : ℝ) ≤ level m n (vertex π (i + 1)) := by exact_mod_cast h (i + 1)
    rcases h1 with h1 | h1 <;> linarith
  · intro h i
    rcases lt_or_ge i π.length with hi | hi
    · have := h i hi _ (left_mem_segment ℝ _ _)
      rw [height_point] at this
      exact_mod_cast this
    · rw [Path.vertex_of_length_le π hi, hsum]
      simp [level, mul_comm]

private theorem point_zero : point (0, 0) = 0 := by
  ext i
  fin_cases i <;> simp

private theorem mem_direction_iff {m : ℕ} (hm : 0 < m) (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ (diagonal m n).direction ↔ height m n x = 0 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [diagonal, direction_affineSpan, vectorSpan_pair_rev, point_zero, vsub_eq_sub, sub_zero,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    rw [map_smul, height_point]
    simp [level, mul_comm]
  · intro h
    rw [height_apply, sub_eq_zero] at h
    refine ⟨x 0 / m, ?_⟩
    ext i
    fin_cases i
    · simp [hm']
    · have h1 : x 0 / m * n = x 1 := by rw [div_mul_eq_mul_div, div_eq_iff hm']; linarith
      simpa using h1

private theorem mem_diagonal_iff {m : ℕ} (hm : 0 < m) (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ diagonal m n ↔ height m n x = 0 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ diagonal m n := by
    rw [← point_zero]
    exact left_mem_affineSpan_pair ℝ _ _
  rw [← mem_direction_iff hm, ← AffineSubspace.vsub_right_mem_direction_iff_mem h0, vsub_eq_sub,
    sub_zero]

/-- The distance of a point from the diagonal. -/
private theorem infDist_diagonal {m : ℕ} (hm : 0 < m) (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist x (diagonal m n) = |height m n x| / √((m : ℝ) ^ 2 + n ^ 2) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hN : (0 : ℝ) < (m : ℝ) ^ 2 + n ^ 2 := by positivity
  have hdist (y : EuclideanSpace ℝ (Fin 2)) :
      dist x y = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
    simp [EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]
  apply le_antisymm
  · set t : ℝ := (m * x 0 + n * x 1) / ((m : ℝ) ^ 2 + n ^ 2) with ht
    have hy : t • point (m, n) ∈ diagonal m n := by
      rw [mem_diagonal_iff hm, map_smul, height_point]
      simp [level, mul_comm]
    refine (Metric.infDist_le_dist_of_mem hy).trans_eq ?_
    rw [hdist, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_div (sq_nonneg _), height_apply]
    congr 1
    simp only [PiLp.smul_apply, smul_eq_mul, point_apply_zero, point_apply_one, ht]
    field_simp
    ring
  · refine (Metric.le_infDist ⟨0, by simp [mem_diagonal_iff hm]⟩).2 fun y hy => ?_
    have h0 := (mem_diagonal_iff hm n y).1 hy
    rw [div_le_iff₀ (Real.sqrt_pos.2 hN), hdist, ← Real.sqrt_mul (by positivity)]
    apply Real.abs_le_sqrt
    have h1 : height m n x = m * (x 1 - y 1) - n * (x 0 - y 0) := by
      rw [height_apply] at h0 ⊢
      linarith
    rw [h1]
    nlinarith [sq_nonneg (m * (x 0 - y 0) + n * (x 1 - y 1))]

/-- For coprime `m` and `n` exactly one outer vertex of a Dyck path is the most distant one from
the diagonal, and `vStar` is the set of all the others. -/
theorem exists_vStar_eq_erase {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n)
    {π : List (ℕ × ℕ)} (hπ : π ∈ dyckPaths m n) :
    ∃ w ∈ outerVertices π, (∀ v ∈ outerVertices π, v ≠ w →
        Metric.infDist (point v) (diagonal m n) < Metric.infDist (point w) (diagonal m n)) ∧
      vStar m n π = (outerVertices π).erase w := by
  obtain ⟨w, hw, hmax⟩ :=
    Finset.exists_max_image (outerVertices π) (level m n) (Path.outerVertices_nonempty hm hn hπ)
  have hlt : ∀ v ∈ outerVertices π, v ≠ w → level m n v < level m n w := fun v hv hvw =>
    lt_of_le_of_ne (hmax v hv) fun h => hvw (Path.level_injOn_outerVertices hmn hπ hv hw h)
  have hpos : ∀ v ∈ outerVertices π, 0 ≤ level m n v := by
    intro v hv
    obtain ⟨i, -, -, rfl⟩ := (Path.mem_outerVertices_iff π v).1 hv
    exact ((Path.mem_dyckPaths_iff m n π).1 hπ).2.2 _
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨w, hw, fun v hv hvw => ?_, ?_⟩
  · rw [infDist_diagonal hm, infDist_diagonal hm, height_point, height_point]
    apply div_lt_div_of_pos_right _ (by positivity)
    have h1 : (0 : ℝ) ≤ level m n v := by exact_mod_cast hpos v hv
    have h2 : (level m n v : ℝ) < level m n w := by exact_mod_cast hlt v hv hvw
    rwa [abs_of_nonneg h1, abs_of_pos (h1.trans_lt h2)]
  · ext v
    rw [vStar, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hv, u, hu, hvu⟩
      exact ⟨fun h => (hmax u hu).not_gt (h ▸ hvu), hv⟩
    · rintro ⟨hvw, hv⟩
      exact ⟨hv, w, hw, hlt v hv hvw⟩

/-- Two sets in the plane are met by a common line parallel to the diagonal exactly when the form
`height` takes a common value on them. -/
private theorem exists_parallel_iff {m : ℕ} (hm : 0 < m) (n : ℕ)
    (S T : Set (EuclideanSpace ℝ (Fin 2))) :
    (∃ l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), l.Parallel (diagonal m n) ∧
      ((l : Set (EuclideanSpace ℝ (Fin 2))) ∩ S).Nonempty ∧
      ((l : Set (EuclideanSpace ℝ (Fin 2))) ∩ T).Nonempty) ↔
      (height m n '' S ∩ height m n '' T).Nonempty := by
  constructor
  · rintro ⟨l, hl, ⟨p, hpl, hp⟩, ⟨q, hql, hq⟩⟩
    refine ⟨height m n p, mem_image_of_mem _ hp, q, hq, ?_⟩
    have h := AffineSubspace.vsub_mem_direction hql hpl
    rw [hl.direction_eq, mem_direction_iff hm, vsub_eq_sub, map_sub] at h
    linarith
  · rintro ⟨_, ⟨p, hp, rfl⟩, ⟨q, hq, h⟩⟩
    refine ⟨AffineSubspace.mk' p (diagonal m n).direction, ?_,
      ⟨p, AffineSubspace.self_mem_mk' _ _, hp⟩, ⟨q, ?_, hq⟩⟩
    · rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
      exact ⟨AffineSubspace.direction_mk' _ _, iff_of_false
        ((AffineSubspace.nonempty_iff_ne_bot _).1 (AffineSubspace.mk'_nonempty _ _))
        ((AffineSubspace.nonempty_iff_ne_bot _).1 ⟨0, by simp [mem_diagonal_iff hm]⟩)⟩
    · rw [SetLike.mem_coe, AffineSubspace.mem_mk', mem_direction_iff hm, vsub_eq_sub, map_sub, h,
        sub_self]

/-- Along a step the first coordinate runs between those of the two vertices. -/
private theorem fst_mem_Icc {π : List (ℕ × ℕ)} {i : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ step π i) : x 0 ∈ Icc ((vertex π i).1 : ℝ) (vertex π (i + 1)).1 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  have h : ((vertex π i).1 : ℝ) ≤ (vertex π (i + 1)).1 := by
    exact_mod_cast (Path.vertex_mono π i.le_succ).1
  have h0 : (a • point (vertex π i) + b • point (vertex π (i + 1))) 0 =
      a * (vertex π i).1 + b * (vertex π (i + 1)).1 := by
    simp
  rw [h0]
  obtain rfl : a = 1 - b := by linarith
  constructor <;> nlinarith

/-- For every list of steps, the number `hPlus` counts the pairs of a horizontal step and a vertical
step to the right of it for which some line parallel to the diagonal meets both of them. -/
theorem hPlus_eq_ncard {m : ℕ} (hm : 0 < m) (n : ℕ) (π : List (ℕ × ℕ)) :
    hPlus m n π = {s : ℕ × ℕ | π[s.1]? = some (1, 0) ∧ π[s.2]? = some (0, 1) ∧
      (∀ x ∈ step π s.1, ∀ y ∈ step π s.2, x 0 ≤ y 0) ∧
      ∃ l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), l.Parallel (diagonal m n) ∧
        ((l : Set (EuclideanSpace ℝ (Fin 2))) ∩ step π s.1).Nonempty ∧
        ((l : Set (EuclideanSpace ℝ (Fin 2))) ∩ step π s.2).Nonempty}.ncard := by
  rw [hPlus, ← Set.ncard_coe_finset]
  congr 1
  ext ⟨i, j⟩
  simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, mem_ofPred_eq,
    exists_parallel_iff hm, image_step]
  suffices h : π[i]? = some (1, 0) → π[j]? = some (0, 1) →
      ((i < j ↔ ∀ x ∈ step π i, ∀ y ∈ step π j, x 0 ≤ y 0) ∧
      ((level m n (vertex π j) ≤ level m n (vertex π i) ∧
        level m n (vertex π (i + 1)) ≤ level m n (vertex π (j + 1))) ↔
        (uIcc (level m n (vertex π i) : ℝ) (level m n (vertex π (i + 1))) ∩
          uIcc (level m n (vertex π j) : ℝ) (level m n (vertex π (j + 1)))).Nonempty)) by
    constructor
    · rintro ⟨-, hij, hi, hj, hl⟩
      exact ⟨hi, hj, (h hi hj).1.1 hij, (h hi hj).2.1 hl⟩
    · rintro ⟨hi, hj, hij, hl⟩
      exact ⟨⟨(List.getElem?_eq_some_iff.1 hi).1, (List.getElem?_eq_some_iff.1 hj).1⟩,
        (h hi hj).1.2 hij, hi, hj, (h hi hj).2.2 hl⟩
  intro hi hj
  refine ⟨⟨fun hij x hx y hy => ?_, fun h => ?_⟩, ?_⟩
  · have h1 : ((vertex π (i + 1)).1 : ℝ) ≤ (vertex π j).1 := by
      exact_mod_cast (Path.vertex_mono π hij).1
    exact (fst_mem_Icc hx).2.trans (h1.trans (fst_mem_Icc hy).1)
  · by_contra! hij
    have h1 : (((vertex π i).1 + 1 : ℕ) : ℝ) ≤ (vertex π j).1 := by
      simpa [Path.vertex_succ_of_right hi] using
        h _ (right_mem_segment ℝ _ _) _ (left_mem_segment ℝ _ _)
    have h2 := (Path.vertex_mono π hij).1
    rw [Nat.cast_le] at h1
    omega
  · have h1 : (level m n (vertex π (i + 1)) : ℝ) ≤ level m n (vertex π i) := by
      rw [Path.level_vertex_succ_of_right m n hi]
      simp
    have h2 : (level m n (vertex π j) : ℝ) ≤ level m n (vertex π (j + 1)) := by
      rw [Path.level_vertex_succ_of_up m n hj]
      simp
    rw [uIcc_of_ge h1, uIcc_of_le h2, Icc_inter_Icc, nonempty_Icc, sup_le_iff, le_inf_iff,
      le_inf_iff]
    norm_cast
    norm_cast at h1 h2
    tauto

end Checks.DyckPathPlane
