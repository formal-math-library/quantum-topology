import Canon.Bordism.OpenClosed.StandardOneManifold
import Canon.Lemmas.Geometry.PlaneCircle
import Canon.Geometry.Manifold.Bordism.OpenClosed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tests for the standard oriented 1-manifold of a 0-1 sequence

The subset: a circle and an interval in coordinates, the empty sequence, the components of a
sequence, the disjoint union of two sequences (the set of the concatenated sequence is the union
of the first set and the second one moved to the right by the length of the first, and the two
are disjoint), translation, compactness, and points of the sequence `(0, 1)`.  The orientation:
the counterclockwise unit tangent along the parametrised circle, `(1, 0)` on an interval, the
field of a sequence on each of its components, unit length, tangency to the circles, and values
for the sequence `(0, 1)`.  Both parts agree with `stdOneManifold` and `stdTangent`.
-/

noncomputable section

namespace StdOrientedOneManifoldSanity

open Set

/-- The set of a sequence in coordinates. -/
theorem mem_fst_iff (a : ℕ) {k : ℕ} (n : Fin k → Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ (stdOrientedOneManifold a n).1 ↔ ∃ j : Fin k,
      (n j = 0 ∧ (p 0 - (a + (j : ℕ) + 1)) ^ 2 + p 1 ^ 2 = 1 / 16) ∨
        (n j = 1 ∧ p 1 = 0 ∧ |p 0 - (a + (j : ℕ) + 1)| ≤ 1 / 4) := by
  simp only [stdOrientedOneManifold, mem_iUnion]
  refine exists_congr fun j => ?_
  have h01 : n j = 0 ∨ n j = 1 := by omega
  rcases h01 with h | h
  · rw [if_pos h, EuclideanSpace.mem_sphere_fin_two (by norm_num)]
    simp only [h, true_and, Fin.isValue, zero_ne_one, false_and, or_false]
    norm_num
  · rw [if_neg (by rw [h]; exact one_ne_zero)]
    simp only [h, Fin.isValue, one_ne_zero, false_and, true_and, false_or, mem_ofPred_eq, mem_Icc,
      abs_le]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by linarith, by linarith⟩

/-- A single circle: `C_(0)`, moved by `a`, is the circle of radius `1/4` about `(a + 1, 0)`. -/
theorem mem_circle (a : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ (stdOrientedOneManifold a ![0]).1 ↔ (p 0 - (a + 1)) ^ 2 + p 1 ^ 2 = 1 / 16 := by
  rw [mem_fst_iff]
  simp

/-- A single interval: `C_(1)`, moved by `a`, is `[a + 1 - 1/4, a + 1 + 1/4] × {0}`. -/
theorem mem_interval (a : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ (stdOrientedOneManifold a ![1]).1 ↔ p 1 = 0 ∧ |p 0 - (a + 1)| ≤ 1 / 4 := by
  rw [mem_fst_iff]
  simp

/-- The empty sequence gives the empty set. -/
theorem fst_eq_empty (a : ℕ) (n : Fin 0 → Fin 2) : (stdOrientedOneManifold a n).1 = ∅ := by
  ext p
  rw [mem_fst_iff]
  simp

/-- The set of a sequence is the union of its components: the `j`-th one is the circle or the
interval of the one-term sequence `(n_j)`, moved by `a + j`. -/
theorem mem_fst_iff_exists_component (a : ℕ) {k : ℕ} (n : Fin k → Fin 2)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ (stdOrientedOneManifold a n).1 ↔
      ∃ j : Fin k, p ∈ (stdOrientedOneManifold (a + j) ![n j]).1 := by
  rw [mem_fst_iff]
  refine exists_congr fun j => ?_
  rw [mem_fst_iff]
  simp

/-- The disjoint union of the source: the set of the concatenated sequence is the union of the
set of the first sequence and the set of the second one moved to the right by the length of the
first. -/
theorem fst_append (a : ℕ) {k l : ℕ} (n : Fin k → Fin 2) (m : Fin l → Fin 2) :
    (stdOrientedOneManifold a (Fin.append n m)).1 =
      (stdOrientedOneManifold a n).1 ∪ (stdOrientedOneManifold (a + k) m).1 := by
  ext p
  simp only [mem_union, mem_fst_iff]
  constructor
  · rintro ⟨j, hj⟩
    induction j using Fin.addCases with
    | left i =>
      left
      refine ⟨i, ?_⟩
      simpa [Fin.append_left] using hj
    | right i =>
      right
      refine ⟨i, ?_⟩
      simpa [Fin.append_right, add_assoc] using hj
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · refine ⟨Fin.castAdd l i, ?_⟩
      simpa [Fin.append_left] using hi
    · refine ⟨Fin.natAdd k i, ?_⟩
      simpa [Fin.append_right, add_assoc] using hi

/-- Every point of the set of `n`, moved by `a`, has first coordinate in
`[a + 3/4, a + k + 1/4]`. -/
theorem fst_coord_mem_Icc (a : ℕ) {k : ℕ} (n : Fin k → Fin 2) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ (stdOrientedOneManifold a n).1) : p 0 ∈ Icc ((a : ℝ) + 3 / 4) (a + k + 1 / 4) := by
  obtain ⟨j, hj⟩ := (mem_fst_iff a n p).1 hp
  have hjk : ((j : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast j.2
  have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
  have habs : |p 0 - (a + (j : ℕ) + 1)| ≤ 1 / 4 := by
    rcases hj with ⟨-, h⟩ | ⟨-, -, h⟩
    · rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (p 1)]
    · exact h
  rw [abs_le] at habs
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

/-- The two parts of the disjoint union are disjoint. -/
theorem disjoint_fst (a : ℕ) {k l : ℕ} (n : Fin k → Fin 2) (m : Fin l → Fin 2) :
    Disjoint (stdOrientedOneManifold a n).1 (stdOrientedOneManifold (a + k) m).1 := by
  rw [Set.disjoint_left]
  intro p hp hq
  have h1 := (fst_coord_mem_Icc a n hp).2
  have h2 := (fst_coord_mem_Icc (a + k) m hq).1
  push_cast at h2
  linarith

/-- Moving by `a` is the translation by `(a, 0)`. -/
theorem fst_eq_image_add (a : ℕ) {k : ℕ} (n : Fin k → Fin 2) :
    (stdOrientedOneManifold a n).1 =
      (fun p : EuclideanSpace ℝ (Fin 2) => p + !₂[(a : ℝ), 0]) ''
        (stdOrientedOneManifold 0 n).1 := by
  ext p
  constructor
  · intro hp
    refine ⟨p - !₂[(a : ℝ), 0], ?_, by simp⟩
    obtain ⟨j, hj⟩ := (mem_fst_iff a n p).1 hp
    refine (mem_fst_iff 0 n _).2 ⟨j, ?_⟩
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, zero_add,
      sub_zero]
    convert hj using 4 <;> ring_nf
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨j, hj⟩ := (mem_fst_iff 0 n q).1 hq
    refine (mem_fst_iff a n _).2 ⟨j, ?_⟩
    simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, zero_add,
      add_zero] at hj ⊢
    convert hj using 4 <;> ring_nf

/-- The standard 1-manifold is compact. -/
theorem isCompact_fst (a : ℕ) {k : ℕ} (n : Fin k → Fin 2) :
    IsCompact (stdOrientedOneManifold a n).1 := by
  refine isCompact_iUnion fun j => ?_
  split_ifs
  · exact isCompact_sphere _ _
  · exact EuclideanSpace.isCompact_horizontalInterval _ _

/-- The sequence `(0, 1)`, a circle about `(1, 0)` and an interval about `(2, 0)`: the rightmost
point `(5/4, 0)` of the circle, the midpoint `(2, 0)` and the endpoint `(9/4, 0)` of the interval
belong to it. -/
theorem mem_fst_zero_one :
    !₂[(5 / 4 : ℝ), 0] ∈ (stdOrientedOneManifold 0 ![0, 1]).1 ∧
      !₂[(2 : ℝ), 0] ∈ (stdOrientedOneManifold 0 ![0, 1]).1 ∧
        !₂[(9 / 4 : ℝ), 0] ∈ (stdOrientedOneManifold 0 ![0, 1]).1 := by
  refine ⟨(mem_fst_iff _ _ _).2 ⟨0, Or.inl ⟨rfl, ?_⟩⟩, (mem_fst_iff _ _ _).2 ⟨1, Or.inr ⟨rfl, ?_⟩⟩,
    (mem_fst_iff _ _ _).2 ⟨1, Or.inr ⟨rfl, ?_⟩⟩⟩
  · norm_num
  · norm_num
  · norm_num [abs_le]

/-- The sequence `(0, 1)`: the centre `(1, 0)` of the circle, the point `(2, 1/4)` above the
interval and the point `(5/2, 0)` beyond its end do not belong to it. -/
theorem notMem_fst_zero_one :
    !₂[(1 : ℝ), 0] ∉ (stdOrientedOneManifold 0 ![0, 1]).1 ∧
      !₂[(2 : ℝ), 1 / 4] ∉ (stdOrientedOneManifold 0 ![0, 1]).1 ∧
        !₂[(5 / 2 : ℝ), 0] ∉ (stdOrientedOneManifold 0 ![0, 1]).1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [mem_fst_iff] <;> rintro ⟨j, hj⟩ <;> fin_cases j <;>
    norm_num [abs_le] at hj

/-- At a point of the `j`-th circle of the sequence the field is the counterclockwise
unit tangent of that circle. -/
theorem snd_eq_of_mem_circle (a : ℕ) {k : ℕ} (n : Fin k → Fin 2) {p : EuclideanSpace ℝ (Fin 2)}
    {j : Fin k} (hj : n j = 0) (hp : (p 0 - (a + (j : ℕ) + 1)) ^ 2 + p 1 ^ 2 = 1 / 16) :
    (stdOrientedOneManifold a n).2 p = !₂[-(4 * p 1), 4 * (p 0 - (a + (j : ℕ) + 1))] := by
  have hmem : p ∈ Metric.sphere !₂[(a + (j : ℕ) + 1 : ℝ), 0] (1 / 4) := by
    rw [EuclideanSpace.mem_sphere_fin_two (by norm_num)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    rw [hp]
    norm_num
  have habs : |p 0 - ((a + (j : ℕ) + 1 : ℕ) : ℤ)| < 1 / 2 := by
    push_cast
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (p 1)]
  have hround : round (p 0) = ((a + (j : ℕ) + 1 : ℕ) : ℤ) := round_eq_of_abs_sub_lt_half habs
  simp only [stdOrientedOneManifold]
  rw [if_pos ⟨j, hj, hmem⟩, hround]
  push_cast
  rfl

/-- At a point on no circle of the sequence the field is `(1, 0)`. -/
theorem snd_eq_of_forall_ne (a : ℕ) {k : ℕ} (n : Fin k → Fin 2) {p : EuclideanSpace ℝ (Fin 2)}
    (h : ∀ j : Fin k, n j = 0 → (p 0 - (a + (j : ℕ) + 1)) ^ 2 + p 1 ^ 2 ≠ 1 / 16) :
    (stdOrientedOneManifold a n).2 p = !₂[1, 0] := by
  simp only [stdOrientedOneManifold]
  rw [if_neg]
  rintro ⟨j, hj, hmem⟩
  rw [EuclideanSpace.mem_sphere_fin_two (by norm_num)] at hmem
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at hmem
  exact h j hj (hmem.trans (by norm_num))

/-- On the circle about `(a + 1, 0)` the orientation is the counterclockwise unit tangent
`4 · (-p₁, p₀ - (a + 1))`. -/
theorem snd_of_mem_circle (a : ℕ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ (stdOrientedOneManifold a ![0]).1) :
    (stdOrientedOneManifold a ![0]).2 p = !₂[-(4 * p 1), 4 * (p 0 - (a + 1))] := by
  have h := snd_eq_of_mem_circle a ![0] (p := p) (j := 0) rfl
    (by simpa using (mem_circle a p).1 hp)
  simpa using h

/-- Along the counterclockwise parametrisation `t ↦ (a + 1 + cos t / 4, sin t / 4)` of the circle
the field is the unit velocity `(-sin t, cos t)`. -/
theorem snd_circle_param (a : ℕ) (t : ℝ) :
    (stdOrientedOneManifold a ![0]).2 !₂[(a : ℝ) + 1 + Real.cos t / 4, Real.sin t / 4] =
      !₂[-Real.sin t, Real.cos t] := by
  have hp : !₂[(a : ℝ) + 1 + Real.cos t / 4, Real.sin t / 4] ∈
      (stdOrientedOneManifold a ![0]).1 := by
    rw [mem_circle]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [snd_of_mem_circle a hp]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  ext i
  fin_cases i
  · show -(4 * (Real.sin t / 4)) = -Real.sin t
    ring
  · show 4 * ((a : ℝ) + 1 + Real.cos t / 4 - (a + 1)) = Real.cos t
    ring

/-- On an interval the orientation is `(1, 0)`, the direction of the first axis. -/
theorem snd_interval (a : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    (stdOrientedOneManifold a ![1]).2 p = !₂[1, 0] :=
  snd_eq_of_forall_ne a ![1] fun j hj => absurd hj (by fin_cases j; exact one_ne_zero)

/-- The field of a sequence restricts on its `j`-th component to the field of that component. -/
theorem snd_eq_snd_component (a : ℕ) {k : ℕ} (n : Fin k → Fin 2) (j : Fin k)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ (stdOrientedOneManifold (a + j) ![n j]).1) :
    (stdOrientedOneManifold a n).2 p = (stdOrientedOneManifold (a + j) ![n j]).2 p := by
  obtain ⟨i, hi⟩ := (mem_fst_iff (a + j) ![n j] p).1 hp
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp only [Matrix.cons_val_fin_one, Fin.val_zero, Nat.cast_zero, add_zero, Nat.cast_add] at hi
  rcases hi with ⟨h0, hc⟩ | ⟨h1, hy, hx⟩
  · rw [snd_eq_of_mem_circle a n h0 hc, snd_eq_of_mem_circle (a + j) ![n j] (j := 0) h0
      (by simpa using hc)]
    simp
  · rw [snd_eq_of_forall_ne a n, snd_eq_of_forall_ne (a + j) ![n j]]
    · intro i hi0
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [Matrix.cons_val_fin_one, h1] at hi0
      exact absurd hi0 one_ne_zero
    · intro i hi0 hc
      have hij : (i : ℕ) ≠ (j : ℕ) := by
        intro h
        rw [Fin.ext h, h1] at hi0
        exact absurd hi0 one_ne_zero
      rw [hy] at hc
      rw [abs_le] at hx
      rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
      · have h' : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hlt
        nlinarith
      · have h' : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hgt
        nlinarith

/-- The field has unit length at every point of the set. -/
theorem norm_snd (a : ℕ) {k : ℕ} (n : Fin k → Fin 2) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ (stdOrientedOneManifold a n).1) : ‖(stdOrientedOneManifold a n).2 p‖ = 1 := by
  obtain ⟨j, hj⟩ := (mem_fst_iff_exists_component a n p).1 hp
  rw [snd_eq_snd_component a n j hj]
  have h01 : n j = 0 ∨ n j = 1 := by omega
  rcases h01 with h | h
  · rw [h] at hj ⊢
    rw [snd_of_mem_circle _ hj, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hc := (mem_circle _ p).1 hj
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    rw [show (-(4 * p 1)) ^ 2 + (4 * (p 0 - (((a + (j : ℕ) : ℕ) : ℝ) + 1))) ^ 2 = 1 by nlinarith,
      Real.sqrt_one]
  · rw [h, snd_interval, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp

/-- On a circle the field is tangent: it is orthogonal to the radius `p - (a + 1, 0)`. -/
theorem snd_orthogonal_radius (a : ℕ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ (stdOrientedOneManifold a ![0]).1) :
    (stdOrientedOneManifold a ![0]).2 p 0 * (p 0 - (a + 1)) +
      (stdOrientedOneManifold a ![0]).2 p 1 * p 1 = 0 := by
  rw [snd_of_mem_circle a hp]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The sequence `(0, 1)`: the orientation is `(0, 1)` at the rightmost point `(5/4, 0)` of the
circle, `(-1, 0)` at its top `(1, 1/4)`, and `(1, 0)` at the midpoint `(2, 0)` of the
interval. -/
theorem snd_zero_one :
    (stdOrientedOneManifold 0 ![0, 1]).2 !₂[(5 / 4 : ℝ), 0] = !₂[0, 1] ∧
      (stdOrientedOneManifold 0 ![0, 1]).2 !₂[(1 : ℝ), 1 / 4] = !₂[-1, 0] ∧
        (stdOrientedOneManifold 0 ![0, 1]).2 !₂[(2 : ℝ), 0] = !₂[1, 0] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [snd_eq_of_mem_circle 0 ![0, 1] (j := 0) rfl (by norm_num)]
    congr 1
    ext i
    fin_cases i <;> norm_num
  · rw [snd_eq_of_mem_circle 0 ![0, 1] (j := 0) rfl (by norm_num)]
    congr 1
    ext i
    fin_cases i <;> norm_num
  · refine snd_eq_of_forall_ne 0 ![0, 1] fun j hj => ?_
    fin_cases j
    · norm_num
    · exact absurd hj (by decide)

/-- The subset is `stdOneManifold`. -/
theorem fst_eq_stdOneManifold (a : ℕ) {k : ℕ} (n : Fin k → Fin 2) :
    (stdOrientedOneManifold a n).1 = stdOneManifold a n := by
  refine iUnion_congr fun j => ?_
  split_ifs
  · ext p
    rw [EuclideanSpace.mem_sphere_fin_two (by norm_num)]
    simp
  · rfl

/-- The vector field is `stdTangent`. -/
theorem snd_eq_stdTangent (a : ℕ) {k : ℕ} (n : Fin k → Fin 2) :
    (stdOrientedOneManifold a n).2 = stdTangent a n := by
  funext p
  have hiff : (∃ j : Fin k, n j = 0 ∧ p ∈ Metric.sphere !₂[(a + (j : ℕ) + 1 : ℝ), 0] (1 / 4)) ↔
      ∃ j, n j = 0 ∧ (p 0 - (a + (j : ℕ) + 1 : ℝ)) ^ 2 + p 1 ^ 2 = (1 / 4) ^ 2 := by
    refine exists_congr fun j => and_congr_right fun _ => ?_
    rw [EuclideanSpace.mem_sphere_fin_two (by norm_num)]
    simp
  simp only [stdOrientedOneManifold, stdTangent]
  by_cases h : ∃ j : Fin k, n j = 0 ∧ p ∈ Metric.sphere !₂[(a + (j : ℕ) + 1 : ℝ), 0] (1 / 4)
  · rw [if_pos h, if_pos (hiff.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]

end StdOrientedOneManifoldSanity

end
