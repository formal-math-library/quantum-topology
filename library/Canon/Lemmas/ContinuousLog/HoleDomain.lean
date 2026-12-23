/-
The closed unit disc with finitely many round holes centred on the real axis, as the set where
an explicit polynomial is nonnegative: sign analysis of the factors.
-/
import Canon.Lemmas.ContinuousLog.Holes
import Mathlib.Analysis.Complex.Norm

/-!
# The unit disc with holes as a polynomial sign set

For real centres `c i` and radii `r i` the function
`heightSq c r p = (1 - |p|²) ∏ i, (|p - c i|² - (r i)²)` on `ℂ` is, under the conditions
`IsHoleData c r` (positive radii, closed discs inside the open unit disc, projections to the
real axis disjoint and ordered), nonnegative exactly on the closed unit disc minus the open
discs, and zero exactly on the boundary circles.  The function
`holeHeight c r j = E_j - (1 - |p|²) ∏_{i ≠ j} E_i`, with `E_i = |p - c i|² - (r i)²`, is negative
on the `j`-th circle and positive on all other boundary circles.
-/

open Set Complex Metric

namespace ContinuousLog

variable {g : ℕ}

/-- The factor `|p - c i|² - (r i)²` of the `i`-th hole. -/
def holeFactor (c r : Fin g → ℝ) (i : Fin g) (p : ℂ) : ℝ :=
  (p.re - c i) ^ 2 + p.im ^ 2 - r i ^ 2

/-- The factor `1 - |p|²` of the outer circle. -/
def outerFactor (p : ℂ) : ℝ := 1 - p.re ^ 2 - p.im ^ 2

/-- The product of the factor of the outer circle and the factors of all holes. -/
def heightSq (c r : Fin g → ℝ) (p : ℂ) : ℝ := outerFactor p * ∏ i, holeFactor c r i p

/-- The factor of the `j`-th hole minus the product of all other factors. -/
def holeHeight (c r : Fin g → ℝ) (j : Fin g) (p : ℂ) : ℝ :=
  holeFactor c r j p - outerFactor p * ∏ i ∈ Finset.univ.erase j, holeFactor c r i p

/-- The closed unit disc minus the open discs of radii `r i` about the real points `c i`. -/
def holeDomain (c r : Fin g → ℝ) : Set ℂ := closedBall 0 1 \ ⋃ i, ball (c i : ℂ) (r i)

/-- Conditions on the holes: positive radii, closed discs inside the open unit disc, and
projections to the real axis that are pairwise disjoint and ordered by the index. -/
def IsHoleData (c r : Fin g → ℝ) : Prop :=
  (∀ i, 0 < r i) ∧ (∀ i, |c i| + r i < 1) ∧ ∀ i j, i < j → c i + r i < c j - r j

theorem holeFactor_eq (c r : Fin g → ℝ) (i : Fin g) (p : ℂ) :
    holeFactor c r i p = ‖p - c i‖ ^ 2 - r i ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [holeFactor, Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
  ring

theorem outerFactor_eq (p : ℂ) : outerFactor p = 1 - ‖p‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [outerFactor]
  ring

theorem continuous_holeFactor (c r : Fin g → ℝ) (i : Fin g) : Continuous (holeFactor c r i) := by
  unfold holeFactor
  fun_prop

theorem continuous_outerFactor : Continuous outerFactor := by
  unfold outerFactor
  fun_prop

theorem continuous_heightSq (c r : Fin g → ℝ) : Continuous (heightSq c r) := by
  unfold heightSq
  exact continuous_outerFactor.mul (continuous_finsetProd _ fun i _ => continuous_holeFactor c r i)

theorem continuous_holeHeight (c r : Fin g → ℝ) (j : Fin g) : Continuous (holeHeight c r j) := by
  unfold holeHeight
  exact (continuous_holeFactor c r j).sub
    (continuous_outerFactor.mul (continuous_finsetProd _ fun i _ => continuous_holeFactor c r i))

theorem holeFactor_nonneg_iff {c r : Fin g → ℝ} {i : Fin g} (hr : 0 < r i) {p : ℂ} :
    0 ≤ holeFactor c r i p ↔ p ∉ ball (c i : ℂ) (r i) := by
  rw [holeFactor_eq, sub_nonneg, sq_le_sq₀ hr.le (norm_nonneg _), mem_ball, not_lt, dist_eq_norm]

theorem holeFactor_pos_iff {c r : Fin g → ℝ} {i : Fin g} (hr : 0 < r i) {p : ℂ} :
    0 < holeFactor c r i p ↔ p ∉ closedBall (c i : ℂ) (r i) := by
  rw [holeFactor_eq, sub_pos, sq_lt_sq₀ hr.le (norm_nonneg _), mem_closedBall, not_le,
    dist_eq_norm]

theorem holeFactor_eq_zero_iff {c r : Fin g → ℝ} {i : Fin g} (hr : 0 < r i) {p : ℂ} :
    holeFactor c r i p = 0 ↔ ‖p - c i‖ = r i := by
  rw [holeFactor_eq, sub_eq_zero]
  constructor
  · intro h
    exact (sq_eq_sq₀ (norm_nonneg _) hr.le).1 h
  · intro h
    rw [h]

theorem outerFactor_nonneg_iff {p : ℂ} : 0 ≤ outerFactor p ↔ ‖p‖ ≤ 1 := by
  rw [outerFactor_eq, sub_nonneg]
  constructor
  · intro h
    have h' : ‖p‖ ^ 2 ≤ 1 ^ 2 := by rwa [one_pow]
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 h'
  · intro h
    have := (sq_le_sq₀ (norm_nonneg _) zero_le_one).2 h
    rwa [one_pow] at this

theorem outerFactor_pos_iff {p : ℂ} : 0 < outerFactor p ↔ ‖p‖ < 1 := by
  rw [outerFactor_eq, sub_pos]
  constructor
  · intro h
    have h' : ‖p‖ ^ 2 < 1 ^ 2 := by rwa [one_pow]
    exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).1 h'
  · intro h
    have := (sq_lt_sq₀ (norm_nonneg _) zero_le_one).2 h
    rwa [one_pow] at this

theorem outerFactor_eq_zero_iff {p : ℂ} : outerFactor p = 0 ↔ ‖p‖ = 1 := by
  rw [outerFactor_eq, sub_eq_zero]
  constructor
  · intro h
    have h' : ‖p‖ ^ 2 = 1 ^ 2 := by rw [← h, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h'
  · intro h
    rw [h, one_pow]

/-- The closed disc of each hole lies in the open unit disc. -/
theorem IsHoleData.norm_lt_one {c r : Fin g → ℝ} (h : IsHoleData c r) {i : Fin g} {p : ℂ}
    (hp : ‖p - c i‖ ≤ r i) : ‖p‖ < 1 := by
  have h1 : ‖p‖ ≤ ‖p - c i‖ + ‖(c i : ℂ)‖ := by
    have := norm_add_le (p - c i) (c i : ℂ)
    rwa [sub_add_cancel] at this
  rw [Complex.norm_real, Real.norm_eq_abs] at h1
  have := h.2.1 i
  linarith

/-- The closed discs of distinct holes are disjoint. -/
theorem IsHoleData.lt_norm_sub {c r : Fin g → ℝ} (h : IsHoleData c r) {i j : Fin g}
    (hij : i ≠ j) {p : ℂ} (hp : ‖p - c j‖ ≤ r j) : r i < ‖p - c i‖ := by
  have h1 := add_lt_abs_sub_of_sep h.2.2 hij
  have h2 : ‖(c i : ℂ) - c j‖ ≤ ‖p - c i‖ + ‖p - c j‖ := by
    have := norm_sub_le (p - c j) (p - c i)
    have e : p - (c j : ℂ) - (p - c i) = c i - c j := by ring
    rw [e] at this
    linarith
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h2
  linarith

/-- The closed discs of the holes lie in the closed unit disc. -/
theorem IsHoleData.closedBall_subset {c r : Fin g → ℝ} (h : IsHoleData c r) (i : Fin g) :
    closedBall (c i : ℂ) (r i) ⊆ closedBall 0 1 := by
  intro p hp
  rw [mem_closedBall, dist_eq_norm] at hp
  rw [mem_closedBall, dist_zero_right]
  exact (h.norm_lt_one hp).le

theorem mem_holeDomain_iff {c r : Fin g → ℝ} {p : ℂ} :
    p ∈ holeDomain c r ↔ ‖p‖ ≤ 1 ∧ ∀ i, r i ≤ ‖p - c i‖ := by
  simp only [holeDomain, mem_sdiff, mem_closedBall, mem_iUnion, mem_ball,
    not_exists, not_lt, dist_eq_norm, sub_zero]

/-- Under `IsHoleData`, the product of all factors is nonnegative exactly on the disc with
holes. -/
theorem heightSq_nonneg_iff {c r : Fin g → ℝ} (h : IsHoleData c r) {p : ℂ} :
    0 ≤ heightSq c r p ↔ p ∈ holeDomain c r := by
  classical
  rw [mem_holeDomain_iff]
  constructor
  · intro hnn
    by_contra hcon
    rw [not_and_or, not_le, not_forall] at hcon
    rcases hcon with hout | ⟨j, hj⟩
    · -- outside the unit disc all hole factors are positive and the outer one is negative
      have h1 : outerFactor p < 0 := by
        have := (not_iff_not.2 (outerFactor_nonneg_iff (p := p))).2 (not_le.2 hout)
        exact not_le.1 this
      have h2 : 0 < ∏ i, holeFactor c r i p := by
        refine Finset.prod_pos fun i _ => ?_
        rw [holeFactor_pos_iff (h.1 i), mem_closedBall, dist_eq_norm]
        intro hle
        have := h.norm_lt_one hle
        linarith
      have : heightSq c r p < 0 := mul_neg_of_neg_of_pos h1 h2
      linarith
    · -- inside the `j`-th hole exactly one factor is negative
      rw [not_le] at hj
      have h1 : 0 < outerFactor p := outerFactor_pos_iff.2 (h.norm_lt_one hj.le)
      have h2 : holeFactor c r j p < 0 := by
        have := (not_iff_not.2 (holeFactor_nonneg_iff (c := c) (h.1 j) (p := p))).2
          (by rw [not_not, mem_ball, dist_eq_norm]; exact hj)
        exact not_le.1 this
      have h3 : 0 < ∏ i ∈ Finset.univ.erase j, holeFactor c r i p := by
        refine Finset.prod_pos fun i hi => ?_
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        rw [holeFactor_pos_iff (h.1 i), mem_closedBall, dist_eq_norm, not_le]
        exact h.lt_norm_sub hij hj.le
      have : heightSq c r p < 0 := by
        unfold heightSq
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        exact mul_neg_of_pos_of_neg h1 (mul_neg_of_neg_of_pos h2 h3)
      linarith
  · rintro ⟨h1, h2⟩
    refine mul_nonneg (outerFactor_nonneg_iff.2 h1) (Finset.prod_nonneg fun i _ => ?_)
    rw [holeFactor_nonneg_iff (h.1 i), mem_ball, not_lt, dist_eq_norm]
    exact h2 i

/-- The product of all factors vanishes exactly on the boundary circles. -/
theorem heightSq_eq_zero_iff {c r : Fin g → ℝ} (hr : ∀ i, 0 < r i) {p : ℂ} :
    heightSq c r p = 0 ↔ ‖p‖ = 1 ∨ ∃ i, ‖p - c i‖ = r i := by
  unfold heightSq
  rw [mul_eq_zero, outerFactor_eq_zero_iff, Finset.prod_eq_zero_iff]
  constructor
  · rintro (h | ⟨i, -, hi⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, (holeFactor_eq_zero_iff (hr i)).1 hi⟩
  · rintro (h | ⟨i, hi⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, Finset.mem_univ i, (holeFactor_eq_zero_iff (hr i)).2 hi⟩

/-- On the `j`-th circle the function `holeHeight c r j` is negative. -/
theorem holeHeight_neg_of_mem_sphere {c r : Fin g → ℝ} (h : IsHoleData c r) {j : Fin g} {p : ℂ}
    (hp : ‖p - c j‖ = r j) : holeHeight c r j p < 0 := by
  classical
  have h0 : holeFactor c r j p = 0 := (holeFactor_eq_zero_iff (h.1 j)).2 hp
  have h1 : 0 < outerFactor p := outerFactor_pos_iff.2 (h.norm_lt_one hp.le)
  have h3 : 0 < ∏ i ∈ Finset.univ.erase j, holeFactor c r i p := by
    refine Finset.prod_pos fun i hi => ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    rw [holeFactor_pos_iff (h.1 i), mem_closedBall, dist_eq_norm, not_le]
    exact h.lt_norm_sub hij hp.le
  unfold holeHeight
  rw [h0, zero_sub, neg_lt_zero]
  exact mul_pos h1 h3

/-- On the circle of another hole the function `holeHeight c r j` is positive. -/
theorem holeHeight_pos_of_mem_sphere_ne {c r : Fin g → ℝ} (h : IsHoleData c r) {j k : Fin g}
    (hkj : k ≠ j) {p : ℂ} (hp : ‖p - c k‖ = r k) : 0 < holeHeight c r j p := by
  classical
  have h0 : ∏ i ∈ Finset.univ.erase j, holeFactor c r i p = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hkj, Finset.mem_univ k⟩)
      ((holeFactor_eq_zero_iff (h.1 k)).2 hp)
  have h1 : 0 < holeFactor c r j p := by
    rw [holeFactor_pos_iff (h.1 j), mem_closedBall, dist_eq_norm, not_le]
    exact h.lt_norm_sub hkj.symm hp.le
  unfold holeHeight
  rw [h0, mul_zero, sub_zero]
  exact h1

/-- On the unit circle the function `holeHeight c r j` is positive. -/
theorem holeHeight_pos_of_norm_eq_one {c r : Fin g → ℝ} (h : IsHoleData c r) (j : Fin g) {p : ℂ}
    (hp : ‖p‖ = 1) : 0 < holeHeight c r j p := by
  have h0 : outerFactor p = 0 := outerFactor_eq_zero_iff.2 hp
  have h1 : 0 < holeFactor c r j p := by
    rw [holeFactor_pos_iff (h.1 j), mem_closedBall, dist_eq_norm]
    intro hle
    have := h.norm_lt_one hle
    linarith
  unfold holeHeight
  rw [h0, zero_mul, sub_zero]
  exact h1

/-- The circles of the holes lie in the disc with holes. -/
theorem IsHoleData.sphere_subset {c r : Fin g → ℝ} (h : IsHoleData c r) (j : Fin g) :
    sphere (c j : ℂ) (r j) ⊆ holeDomain c r := by
  intro p hp
  rw [mem_sphere, dist_eq_norm] at hp
  rw [mem_holeDomain_iff]
  refine ⟨(h.norm_lt_one hp.le).le, fun i => ?_⟩
  by_cases hij : i = j
  · subst hij
    exact hp.ge
  · exact (h.lt_norm_sub hij hp.le).le

/-- The unit circle lies in the disc with holes. -/
theorem IsHoleData.unitSphere_subset {c r : Fin g → ℝ} (h : IsHoleData c r) :
    sphere (0 : ℂ) 1 ⊆ holeDomain c r := by
  intro p hp
  rw [mem_sphere, dist_zero_right] at hp
  rw [mem_holeDomain_iff]
  refine ⟨hp.le, fun i => ?_⟩
  by_contra hlt
  have := h.norm_lt_one (not_le.1 hlt).le
  linarith

end ContinuousLog
